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

public import Papers.HeineShephard.VolumePolynomial.CornerAreaIdentity
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolynomialMergeCoefficient
public import Papers.HeineShephard.VolumePolynomial.RightTriangleFormula

namespace Papers.HeineShephard

@[expose] public section MixedAreaDetermination

/-! # Mixed area determines an actual planar body up to translation

The proof uses the already computed right triangles as test bodies. It recovers
each support value from the mixed area and four coordinate support values.
Thus the triangle decomposition is an actual Minkowski identity, available
inside higher-dimensional mixed-volume expressions.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

theorem support_translateBody (P : ConvexBody Plane) (v : Plane) (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (translateBody v P : Set Plane) l =
      l v + SupportGeometry.support (P : Set Plane) l := by
  change SupportGeometry.support ((pointBody v : Set Plane) + (P : Set Plane)) l = _
  rw [SupportGeometry.support_add (pointBody v).isCompact (pointBody v).nonempty
    P.isCompact P.nonempty, support_pointBody]

theorem positive_part_sub_negative_part (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

theorem support_axis_difference (P Q : ConvexBody Plane) (v : Plane) (r d : ℝ)
    (hp : SupportGeometry.support (P : Set Plane) (normal v) -
      SupportGeometry.support (Q : Set Plane) (normal v) = d)
    (hn : SupportGeometry.support (P : Set Plane) (normal (-v)) -
      SupportGeometry.support (Q : Set Plane) (normal (-v)) = -d) :
    SupportGeometry.support (P : Set Plane) (normal (r • v)) -
      SupportGeometry.support (Q : Set Plane) (normal (r • v)) = r * d := by
  rw [support_normal_signed_smul, support_normal_signed_smul]
  calc
    _ = max r 0 *
        (SupportGeometry.support (P : Set Plane) (normal v) -
          SupportGeometry.support (Q : Set Plane) (normal v)) +
        max (-r) 0 *
        (SupportGeometry.support (P : Set Plane) (normal (-v)) -
          SupportGeometry.support (Q : Set Plane) (normal (-v))) := by ring
    _ = (max r 0 - max (-r) 0) * d := by rw [hp, hn]; ring
    _ = r * d := by rw [positive_part_sub_negative_part]

/-- Equality of all literal mixed areas gives equality up to an actual
translation; no uniqueness theorem for surface-area measures is assumed. -/
theorem eq_translate_of_mixedArea_eq (P Q : ConvexBody Plane)
    (h : ∀ A : ConvexBody Plane, mixedArea volume A P = mixedArea volume A Q) :
    ∃ v : Plane, P = translateBody v Q := by
  let dx : ℝ := SupportGeometry.support (P : Set Plane) (normal (0, 1)) -
    SupportGeometry.support (Q : Set Plane) (normal (0, 1))
  let dy : ℝ := SupportGeometry.support (P : Set Plane) (normal (1, 0)) -
    SupportGeometry.support (Q : Set Plane) (normal (1, 0))
  have hw : width P = width Q := by
    have hs := h unitY
    rw [mixedArea_symm volume unitY P, mixedArea_symm volume unitY Q] at hs
    linarith [twice_mixedArea_unitY P, twice_mixedArea_unitY Q]
  have hh : height P = height Q := by
    have hs := h unitX
    rw [mixedArea_symm volume unitX P, mixedArea_symm volume unitX Q] at hs
    linarith [twice_mixedArea_unitX P, twice_mixedArea_unitX Q]
  have hnx : SupportGeometry.support (P : Set Plane) (normal (0, -1)) -
      SupportGeometry.support (Q : Set Plane) (normal (0, -1)) = -dx := by
    dsimp only [dx]
    linarith [support_axisX_sum P, support_axisX_sum Q]
  have hny : SupportGeometry.support (P : Set Plane) (normal (-1, 0)) -
      SupportGeometry.support (Q : Set Plane) (normal (-1, 0)) = -dy := by
    dsimp only [dy]
    linarith [support_axisY_sum P, support_axisY_sum Q]
  have hx (r : ℝ) : SupportGeometry.support (P : Set Plane) (normal (0, r)) -
      SupportGeometry.support (Q : Set Plane) (normal (0, r)) = r * dx := by
    have hn : -((0, 1) : Plane) = (0, -1) := by ext <;> simp
    have he : r • ((0, 1) : Plane) = (0, r) := by ext <;> simp
    simpa only [hn, he] using support_axis_difference P Q (0, 1) r dx rfl (by rwa [hn])
  have hy (r : ℝ) : SupportGeometry.support (P : Set Plane) (normal (r, 0)) -
      SupportGeometry.support (Q : Set Plane) (normal (r, 0)) = r * dy := by
    have hn : -((1, 0) : Plane) = (-1, 0) := by ext <;> simp
    have he : r • ((1, 0) : Plane) = (r, 0) := by ext <;> simp
    simpa only [hn, he] using support_axis_difference P Q (1, 0) r dy rfl (by rwa [hn])
  have hall (e : Plane) : SupportGeometry.support (P : Set Plane) (normal e) -
      SupportGeometry.support (Q : Set Plane) (normal e) = e.2 * dx + e.1 * dy := by
    have ht := h (triangleFromEdge e)
    rw [mixedArea_symm volume (triangleFromEdge e) P,
      mixedArea_symm volume (triangleFromEdge e) Q] at ht
    have hp := triangleFromEdge_mixedArea e P
    have hq := triangleFromEdge_mixedArea e Q
    linarith [hx (-e.2), hy (-e.1)]
  refine ⟨(dx, -dy), ConvexBody.ext ?_⟩
  apply SupportGeometry.eq_of_support_eq P.isCompact P.nonempty P.convex
    (translateBody (dx, -dy) Q).isCompact (translateBody (dx, -dy) Q).nonempty
    (translateBody (dx, -dy) Q).convex
  intro l
  have he := hall (edgeOfFunctional l)
  rw [normal_edgeOfFunctional] at he
  rw [support_translateBody, ← normal_edgeOfFunctional l, normal_apply]
  rw [normal_edgeOfFunctional l]
  linarith

/-- Axis-parallel rectangle built from the horizontal and vertical widths. -/
def boundingRectangle (P : ConvexBody Plane) : ConvexBody Plane :=
  width P • unitX + height P • unitY

theorem boundingRectangle_mixedArea (P A : ConvexBody Plane) :
    2 * mixedArea volume A (boundingRectangle P) =
      width P * height A + height P * width A := by
  rw [boundingRectangle, mixedArea_add_right,
    mixedArea_smul_right volume A unitX (show 0 ≤ width P from measureReal_nonneg),
    mixedArea_smul_right volume A unitY (show 0 ≤ height P from measureReal_nonneg)]
  rw [← twice_mixedArea_unitX A, ← twice_mixedArea_unitY A]
  ring

/-- Every finite facet representation yields an actual Minkowski decomposition
into the explicit right triangles, with only a harmless translation. -/
theorem Represents.triangleSum_eq_translate {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) :
    ∃ v : Plane, triangleSum e = translateBody v (P + boundingRectangle P) := by
  apply eq_translate_of_mixedArea_eq
  intro A
  have ht := h.triangleSum_functional A
  have hr := boundingRectangle_mixedArea P A
  rw [mixedArea_add_right]
  linarith

end VolumePolynomials.PlanarEdges

end
end MixedAreaDetermination

@[expose] public section TriangleExtremeFaces

/-! # Extreme coordinate segments of the literal edge triangles -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

theorem rightTriangle_zero (a b : ℝ) : (0 : Plane) ∈ rightTriangle a b := by
  exact ⟨0, by norm_num [mem_unitTriangle], by simp⟩

theorem rightTriangle_axisX {a b x : ℝ} (hx : min 0 a ≤ x ∧ x ≤ max 0 a) :
    (x, 0) ∈ rightTriangle a b := by
  by_cases ha : a = 0
  · have hx' : 0 ≤ x ∧ x ≤ 0 := by simpa [ha] using hx
    have hx0 : x = 0 := le_antisymm hx'.2 hx'.1
    subst x
    exact rightTriangle_zero a b
  have ht : 0 ≤ x / a ∧ x / a ≤ 1 := by
    rcases lt_or_gt_of_ne ha with ha | ha
    · have hx' : a ≤ x ∧ x ≤ 0 := by simpa [min_eq_right ha.le, max_eq_left ha.le] using hx
      exact ⟨div_nonneg_of_nonpos hx'.2 ha.le, (div_le_one_of_neg ha).mpr hx'.1⟩
    · have hx' : 0 ≤ x ∧ x ≤ a := by simpa [min_eq_left ha.le, max_eq_right ha.le] using hx
      exact ⟨div_nonneg hx'.1 ha.le, (div_le_one ha).mpr hx'.2⟩
  refine ⟨(x / a, 0), (mem_unitTriangle _).mpr ⟨ht.1, le_rfl, by simpa using ht.2⟩, ?_⟩
  ext <;> simp only [diagonalLinear_apply, mul_zero]; field_simp [ha]

theorem rightTriangle_axisY {a b y : ℝ} (hy : min 0 b ≤ y ∧ y ≤ max 0 b) :
    (0, y) ∈ rightTriangle a b := by
  by_cases hb : b = 0
  · have hy' : 0 ≤ y ∧ y ≤ 0 := by simpa [hb] using hy
    have hy0 : y = 0 := le_antisymm hy'.2 hy'.1
    subst y
    exact rightTriangle_zero a b
  have ht : 0 ≤ y / b ∧ y / b ≤ 1 := by
    rcases lt_or_gt_of_ne hb with hb | hb
    · have hy' : b ≤ y ∧ y ≤ 0 := by simpa [min_eq_right hb.le, max_eq_left hb.le] using hy
      exact ⟨div_nonneg_of_nonpos hy'.2 hb.le, (div_le_one_of_neg hb).mpr hy'.1⟩
    · have hy' : 0 ≤ y ∧ y ≤ b := by simpa [min_eq_left hb.le, max_eq_right hb.le] using hy
      exact ⟨div_nonneg hy'.1 hb.le, (div_le_one hb).mpr hy'.2⟩
  refine ⟨(0, y / b), (mem_unitTriangle _).mpr ⟨le_rfl, ht.1, by simpa using ht.2⟩, ?_⟩
  ext <;> simp only [diagonalLinear_apply, mul_zero]; field_simp [hb]

theorem rightTriangle_bounds (a b : ℝ) {p : Plane} (hp : p ∈ rightTriangle a b) :
    (min 0 a ≤ p.1 ∧ p.1 ≤ max 0 a) ∧ (min 0 b ≤ p.2 ∧ p.2 ≤ max 0 b) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hq := (mem_unitTriangle q).mp hq
  have hqx : q.1 ≤ 1 := by linarith [hq.2.1, hq.2.2]
  have hqy : q.2 ≤ 1 := by linarith [hq.1, hq.2.2]
  simp only [diagonalLinear_apply]
  constructor
  · rcases le_total 0 a with ha | ha
    · rw [min_eq_left ha, max_eq_right ha]
      exact ⟨mul_nonneg ha hq.1, (mul_le_mul_of_nonneg_left hqx ha).trans_eq (mul_one a)⟩
    · rw [min_eq_right ha, max_eq_left ha]
      exact ⟨by nlinarith [mul_le_mul_of_nonpos_left hqx ha],
        mul_nonpos_of_nonpos_of_nonneg ha hq.1⟩
  · rcases le_total 0 b with hb | hb
    · rw [min_eq_left hb, max_eq_right hb]
      exact ⟨mul_nonneg hb hq.2.1, (mul_le_mul_of_nonneg_left hqy hb).trans_eq (mul_one b)⟩
    · rw [min_eq_right hb, max_eq_left hb]
      exact ⟨by nlinarith [mul_le_mul_of_nonpos_left hqy hb],
        mul_nonpos_of_nonpos_of_nonneg hb hq.2.1⟩

theorem max_sub_min_eq_abs (a : ℝ) : max 0 a - min 0 a = |a| := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha, min_eq_left ha, abs_of_nonneg ha]
    ring
  · rw [max_eq_left ha, min_eq_right ha, abs_of_nonpos ha]
    ring

theorem rightTriangle_bottom_segment (a b r : ℝ) (hr : 0 ≤ r) (hra : r ≤ |a|)
    (hrb : b < 0 → r = 0) :
    ∃ x : ℝ, (x, min 0 b) ∈ rightTriangle a b ∧ (x + r, min 0 b) ∈ rightTriangle a b := by
  by_cases hb : 0 ≤ b
  · rw [min_eq_left hb]
    refine ⟨min 0 a, rightTriangle_axisX ⟨le_rfl, min_le_max⟩, ?_⟩
    apply rightTriangle_axisX
    constructor
    · linarith
    · linarith [max_sub_min_eq_abs a]
  · have hr0 := hrb (lt_of_not_ge hb)
    simp only [hr0, add_zero]
    exact ⟨0, rightTriangle_axisY ⟨le_rfl, min_le_max⟩,
      rightTriangle_axisY ⟨le_rfl, min_le_max⟩⟩

theorem rightTriangle_top_segment (a b r : ℝ) (hr : 0 ≤ r) (hra : r ≤ |a|)
    (hrb : 0 < b → r = 0) :
    ∃ x : ℝ, (x, max 0 b) ∈ rightTriangle a b ∧ (x + r, max 0 b) ∈ rightTriangle a b := by
  by_cases hb : b ≤ 0
  · rw [max_eq_left hb]
    refine ⟨min 0 a, rightTriangle_axisX ⟨le_rfl, min_le_max⟩, ?_⟩
    apply rightTriangle_axisX
    constructor
    · linarith
    · linarith [max_sub_min_eq_abs a]
  · have hr0 := hrb (lt_of_not_ge hb)
    simp only [hr0, add_zero]
    exact ⟨0, rightTriangle_axisY ⟨min_le_max, le_rfl⟩,
      rightTriangle_axisY ⟨min_le_max, le_rfl⟩⟩

theorem rightTriangle_left_segment (a b r : ℝ) (hr : 0 ≤ r) (hrb : r ≤ |b|)
    (hra : a < 0 → r = 0) :
    ∃ y : ℝ, (min 0 a, y) ∈ rightTriangle a b ∧ (min 0 a, y + r) ∈ rightTriangle a b := by
  by_cases ha : 0 ≤ a
  · rw [min_eq_left ha]
    refine ⟨min 0 b, rightTriangle_axisY ⟨le_rfl, min_le_max⟩, ?_⟩
    apply rightTriangle_axisY
    constructor
    · linarith
    · linarith [max_sub_min_eq_abs b]
  · have hr0 := hra (lt_of_not_ge ha)
    simp only [hr0, add_zero]
    exact ⟨0, rightTriangle_axisX ⟨le_rfl, min_le_max⟩,
      rightTriangle_axisX ⟨le_rfl, min_le_max⟩⟩

theorem rightTriangle_right_segment (a b r : ℝ) (hr : 0 ≤ r) (hrb : r ≤ |b|)
    (hra : 0 < a → r = 0) :
    ∃ y : ℝ, (max 0 a, y) ∈ rightTriangle a b ∧ (max 0 a, y + r) ∈ rightTriangle a b := by
  by_cases ha : a ≤ 0
  · rw [max_eq_left ha]
    refine ⟨min 0 b, rightTriangle_axisY ⟨le_rfl, min_le_max⟩, ?_⟩
    apply rightTriangle_axisY
    constructor
    · linarith
    · linarith [max_sub_min_eq_abs b]
  · have hr0 := hra (lt_of_not_ge ha)
    simp only [hr0, add_zero]
    exact ⟨0, rightTriangle_axisX ⟨min_le_max, le_rfl⟩,
      rightTriangle_axisX ⟨min_le_max, le_rfl⟩⟩

theorem triangleFromEdge_extreme_segments (e : Plane) :
    (∃ x : ℝ, (x, min 0 (-orientation e * e.2)) ∈ triangleFromEdge e ∧
      (x + max (-e.1) 0, min 0 (-orientation e * e.2)) ∈ triangleFromEdge e) ∧
    (∃ x : ℝ, (x, max 0 (-orientation e * e.2)) ∈ triangleFromEdge e ∧
      (x + max e.1 0, max 0 (-orientation e * e.2)) ∈ triangleFromEdge e) ∧
    (∃ y : ℝ, (min 0 (orientation e * e.1), y) ∈ triangleFromEdge e ∧
      (min 0 (orientation e * e.1), y + max e.2 0) ∈ triangleFromEdge e) ∧
    (∃ y : ℝ, (max 0 (orientation e * e.1), y) ∈ triangleFromEdge e ∧
      (max 0 (orientation e * e.1), y + max (-e.2) 0) ∈ triangleFromEdge e) := by
  have ha : |orientation e * e.1| = |e.1| := by rw [abs_mul, abs_orientation, one_mul]
  have hb : |-orientation e * e.2| = |e.2| := by rw [abs_mul, abs_neg, abs_orientation, one_mul]
  have hxy : (-orientation e * e.2) * e.1 ≤ 0 := by
    have h := orientation_mul_product e
    nlinarith [abs_nonneg (e.1 * e.2)]
  have hyx : (orientation e * e.1) * e.2 ≥ 0 := by
    have h := orientation_mul_product e
    nlinarith [abs_nonneg (e.1 * e.2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply rightTriangle_bottom_segment _ _ _ (le_max_right _ _)
    · rw [ha]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    · intro hneg
      apply max_eq_right
      have hx : 0 ≤ e.1 := by nlinarith
      exact neg_nonpos.mpr hx
  · apply rightTriangle_top_segment _ _ _ (le_max_right _ _)
    · rw [ha]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · intro hpos
      apply max_eq_right
      nlinarith
  · apply rightTriangle_left_segment _ _ _ (le_max_right _ _)
    · rw [hb]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · intro hneg
      apply max_eq_right
      nlinarith
  · apply rightTriangle_right_segment _ _ _ (le_max_right _ _)
    · rw [hb]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    · intro hpos
      apply max_eq_right
      have hy : 0 ≤ e.2 := by nlinarith
      exact neg_nonpos.mpr hy

end VolumePolynomials.PlanarEdges

end
end TriangleExtremeFaces

@[expose] public section CoordinateErosionBody

/-! # Actual removal of the two coordinate segments -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarErosion OAI.Paper092

/-- Vertical segment from the origin to height h. -/
def vertical (h : ℝ) : Set Plane := {0} ×ˢ Icc 0 h

/-- Base points whose vertical displacement by h still lies in C. -/
def verticalErosion (C : Set Plane) (h : ℝ) : Set Plane :=
  {p | p ∈ C ∧ p + (0, h) ∈ C}

theorem swap_add_coordinates (p q : Plane) : (p + q).swap = p.swap + q.swap := rfl

theorem verticalErosion_compact {C : Set Plane} (hC : IsCompact C) (h : ℝ) :
    IsCompact (verticalErosion C h) :=
  hC.inter_right (hC.isClosed.preimage (continuous_id.add continuous_const))

theorem verticalErosion_convex {C : Set Plane} (hC : Convex ℝ C) (h : ℝ) :
    Convex ℝ (verticalErosion C h) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, ?_⟩
  have hp := hC hx.2 hy.2 ha hb hab
  have he : a • (x + (0, h)) + b • (y + (0, h)) =
      (a • x + b • y) + (0, h) := by
    rw [smul_add, smul_add]
    calc
      _ = (a • x + b • y) + (a • (0, h) + b • (0, h)) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  rwa [he] at hp

theorem eq_verticalErosion_add_of_bounds {C : Set Plane}
    (hC : IsCompact C) (hc : Convex ℝ C) {lo hi h : ℝ} (hh : 0 ≤ h)
    (hbound : ∀ p ∈ C, lo ≤ p.1 ∧ p.1 ≤ hi)
    (hlo : ∃ a : ℝ, (lo, a) ∈ C ∧ (lo, a + h) ∈ C)
    (hhi : ∃ b : ℝ, (hi, b) ∈ C ∧ (hi, b + h) ∈ C) :
    C = verticalErosion C h + vertical h := by
  let D : Set Plane := Prod.swap '' C
  have hDc : IsCompact D := hC.image continuous_swap
  have hDv : Convex ℝ D := hc.linear_image (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  have hD := eq_erosion_add_horizontal_of_vertical_bounds hDc hDv hh
    (lo := lo) (hi := hi) (by
      rintro p ⟨q, hq, rfl⟩
      exact hbound q hq)
    (by
      obtain ⟨a, ha, har⟩ := hlo
      exact ⟨a, ⟨(lo, a), ha, rfl⟩, ⟨(lo, a + h), har, rfl⟩⟩)
    (by
      obtain ⟨b, hb, hbr⟩ := hhi
      exact ⟨b, ⟨(hi, b), hb, rfl⟩, ⟨(hi, b + h), hbr, rfl⟩⟩)
  have hswap (p : Plane) : p.swap ∈ D ↔ p ∈ C := by
    constructor
    · rintro ⟨q, hq, he⟩
      have hqp : q = p := by simpa only [Prod.swap_swap] using congrArg Prod.swap he
      exact hqp ▸ hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  ext p
  constructor
  · intro hp
    have hs : p.swap ∈ erosion D h + horizontal h := hD ▸ (hswap p).mpr hp
    obtain ⟨q, hq, r, hr, he⟩ := hs
    have hr0 : r.2 = 0 := hr.2
    refine ⟨q.swap, ⟨(hswap q.swap).mp (by simpa using hq.1), ?_⟩,
      r.swap, ⟨hr0, hr.1⟩, ?_⟩
    · apply (hswap (q.swap + (0, h))).mp
      simpa only [swap_add_coordinates, Prod.swap_swap, Prod.swap_prod_mk] using hq.2
    · have h := congrArg Prod.swap he
      simpa only [swap_add_coordinates, Prod.swap_swap] using h
  · rintro ⟨q, hq, r, hr, rfl⟩
    apply (hswap (q + r)).mp
    rw [hD]
    refine ⟨q.swap, ⟨(hswap q).mpr hq.1, ?_⟩, r.swap, ⟨hr.2, hr.1⟩, ?_⟩
    · have h := (hswap (q + (0, h))).mpr hq.2
      simpa only [swap_add_coordinates, Prod.swap_prod_mk] using h
    · simp only [swap_add_coordinates]

/-- Removing a horizontal summand preserves the left supporting face and
translates the right supporting face by its length. -/
theorem erosion_extreme_vertical_endpoints {C : Set Plane} {r lo hi yl yr : ℝ}
    (hbound : ∀ p ∈ C, lo ≤ p.1 ∧ p.1 ≤ hi)
    (hdecomp : C = erosion C r + horizontal r)
    (hl : (lo, yl) ∈ C) (hr : (hi, yr) ∈ C) :
    (lo, yl) ∈ erosion C r ∧ (hi - r, yr) ∈ erosion C r := by
  constructor
  · have hp : (lo, yl) ∈ erosion C r + horizontal r := hdecomp ▸ hl
    obtain ⟨q, hq, v, hv, he⟩ := hp
    have hb := hbound q hq.1
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    have hv0 : v.2 = 0 := hv.2
    have hfv : v.1 = 0 := by
      change q.1 + v.1 = lo at hx
      linarith [hv.1.1]
    have hqeq : q = (lo, yl) := by
      ext
      · change q.1 + v.1 = lo at hx
        simpa only [hfv, add_zero] using hx
      · change q.2 + v.2 = yl at hy
        simpa only [hv0, add_zero] using hy
    exact hqeq ▸ hq
  · have hp : (hi, yr) ∈ erosion C r + horizontal r := hdecomp ▸ hr
    obtain ⟨q, hq, v, hv, he⟩ := hp
    have hb := hbound (q + (r, 0)) hq.2
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    have hv0 : v.2 = 0 := hv.2
    have hfv : v.1 = r := by
      have hb2 : q.1 + r ≤ hi := hb.2
      change q.1 + v.1 = hi at hx
      linarith [hv.1.2]
    have hqeq : q = (hi - r, yr) := by
      ext
      · change q.1 + v.1 = hi at hx
        linarith
      · change q.2 + v.2 = yr at hy
        simpa only [hv0, add_zero] using hy
    exact hqeq ▸ hq

/-- Two extreme horizontal and two extreme vertical segments yield a literal
rectangle summand, including all degenerate cases. -/
theorem exists_rectangle_remainder (C : ConvexBody Plane)
    {lx ux ly uy w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hbound : ∀ p ∈ C, (lx ≤ p.1 ∧ p.1 ≤ ux) ∧ (ly ≤ p.2 ∧ p.2 ≤ uy))
    (hbottom : ∃ a : ℝ, (a, ly) ∈ C ∧ (a + w, ly) ∈ C)
    (htop : ∃ a : ℝ, (a, uy) ∈ C ∧ (a + w, uy) ∈ C)
    (hleft : ∃ a : ℝ, (lx, a) ∈ C ∧ (lx, a + h) ∈ C)
    (hright : ∃ a : ℝ, (ux, a) ∈ C ∧ (ux, a + h) ∈ C) :
    ∃ Q : ConvexBody Plane, (C : Set Plane) =
      ((Q : Set Plane) + vertical h) + horizontal w := by
  let E := erosion (C : Set Plane) w
  have hE : (C : Set Plane) = E + horizontal w :=
    eq_erosion_add_horizontal_of_vertical_bounds C.isCompact C.convex hw
      (fun p hp => (hbound p hp).2) hbottom htop
  have hEb : ∀ p ∈ E, lx ≤ p.1 ∧ p.1 ≤ ux - w := by
    intro p hp
    have h0 := (hbound p hp.1).1
    have h1 := (hbound (p + (w, 0)) hp.2).1
    have h12 : p.1 + w ≤ ux := h1.2
    exact ⟨h0.1, by linarith⟩
  obtain ⟨a, ha, hah⟩ := hleft
  obtain ⟨b, hb, hbh⟩ := hright
  have hleftE : (lx, a) ∈ E ∧ (lx, a + h) ∈ E := by
    constructor
    · exact (erosion_extreme_vertical_endpoints (fun p hp => (hbound p hp).1) hE ha hb).1
    · exact (erosion_extreme_vertical_endpoints (fun p hp => (hbound p hp).1) hE hah hbh).1
  have hrightE : (ux - w, b) ∈ E ∧ (ux - w, b + h) ∈ E := by
    constructor
    · exact (erosion_extreme_vertical_endpoints (fun p hp => (hbound p hp).1) hE ha hb).2
    · exact (erosion_extreme_vertical_endpoints (fun p hp => (hbound p hp).1) hE hah hbh).2
  have hEc := erosion_compact C.isCompact w
  have hEv := erosion_convex C.convex w
  have hQne : (verticalErosion E h).Nonempty := by
    refine ⟨(lx, a), hleftE.1, ?_⟩
    simpa only [Prod.mk_add_mk, add_zero] using hleftE.2
  let Q : ConvexBody Plane :=
    ⟨verticalErosion E h, verticalErosion_convex hEv h,
      verticalErosion_compact hEc h, hQne⟩
  refine ⟨Q, ?_⟩
  have hV := eq_verticalErosion_add_of_bounds hEc hEv hh hEb
    ⟨a, hleftE.1, hleftE.2⟩ ⟨b, hrightE.1, hrightE.2⟩
  change E = (Q : Set Plane) + vertical h at hV
  rw [hE, hV]

end VolumePolynomials.PlanarEdges

end
end CoordinateErosionBody

@[expose] public section BalancedEdgeBody

/-! # Construction of an actual body from balanced finite edge vectors

Summing literal right triangles and removing an actual rectangle replaces
angular sorting. The resulting body has the prescribed mixed-area functional
and coordinate widths, with no nondegeneracy assumption on individual vectors.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

theorem rightTriangle_horizontal {r : ℝ} (hr : 0 ≤ r) :
    (rightTriangle r 0 : Set Plane) = horizontal r := by
  ext p
  constructor
  · intro hp
    have h := rightTriangle_bounds r 0 hp
    have hy' : 0 ≤ p.2 ∧ p.2 ≤ 0 := by simpa using h.2
    have hy : p.2 = 0 := le_antisymm hy'.2 hy'.1
    exact ⟨by simpa [min_eq_left hr, max_eq_right hr] using h.1, hy⟩
  · intro hp
    have hy : p.2 = 0 := hp.2
    have he : p = (p.1, 0) := by ext <;> simp [hy]
    rw [he]
    apply rightTriangle_axisX
    simpa [min_eq_left hr, max_eq_right hr] using hp.1

theorem rightTriangle_vertical {r : ℝ} (hr : 0 ≤ r) :
    (rightTriangle 0 r : Set Plane) = vertical r := by
  ext p
  constructor
  · intro hp
    have h := rightTriangle_bounds 0 r hp
    have hx' : 0 ≤ p.1 ∧ p.1 ≤ 0 := by simpa using h.1
    have hx : p.1 = 0 := le_antisymm hx'.2 hx'.1
    exact ⟨hx, by simpa [min_eq_left hr, max_eq_right hr] using h.2⟩
  · intro hp
    have hx : p.1 = 0 := hp.1
    have he : p = (0, p.2) := by ext <;> simp [hx]
    rw [he]
    apply rightTriangle_axisY
    simpa [min_eq_left hr, max_eq_right hr] using hp.2

theorem rightTriangle_axisX_mixedArea (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    2 * mixedArea volume A (rightTriangle r 0) = r * height A := by
  rw [rightTriangle_zero_right, mixedArea_translate_right, twice_mixedArea_segment_support]
  have h1 : ((r, 0) : Plane) = r • ((1, 0) : Plane) := by ext <;> simp
  have h2 : -((r, 0) : Plane) = r • ((-1, 0) : Plane) := by ext <;> simp
  rw [h2, h1, normal_smul, normal_smul,
    support_smul_functional _ _ hr, support_smul_functional _ _ hr, ← mul_add,
    support_axisY_sum]

theorem rightTriangle_axisY_mixedArea (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    2 * mixedArea volume A (rightTriangle 0 r) = r * width A := by
  rw [rightTriangle_zero_left, mixedArea_translate_right, twice_mixedArea_segment_support]
  have h1 : ((0, r) : Plane) = r • ((0, 1) : Plane) := by ext <;> simp
  have h2 : -((0, r) : Plane) = r • ((0, -1) : Plane) := by ext <;> simp
  rw [h2, h1, normal_smul, normal_smul,
    support_smul_functional _ _ hr, support_smul_functional _ _ hr, ← mul_add,
    support_axisX_sum]

theorem sum_horizontal_segments {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody Plane) (y r : ι → ℝ)
    (h : ∀ i, ∃ x : ℝ, (x, y i) ∈ K i ∧ (x + r i, y i) ∈ K i) :
    ∃ x : ℝ, (x, ∑ i, y i) ∈ ∑ i, K i ∧
      (x + ∑ i, r i, ∑ i, y i) ∈ ∑ i, K i := by
  choose x hx hxr using h
  refine ⟨∑ i, x i, ?_, ?_⟩
  · apply (mem_sum_body K _).mpr
    refine ⟨fun i => (x i, y i), hx, ?_⟩
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  · apply (mem_sum_body K _).mpr
    refine ⟨fun i => (x i + r i, y i), hxr, ?_⟩
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib]

theorem sum_vertical_segments {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody Plane) (x r : ι → ℝ)
    (h : ∀ i, ∃ y : ℝ, (x i, y) ∈ K i ∧ (x i, y + r i) ∈ K i) :
    ∃ y : ℝ, (∑ i, x i, y) ∈ ∑ i, K i ∧
      (∑ i, x i, y + ∑ i, r i) ∈ ∑ i, K i := by
  choose y hy hyr using h
  refine ⟨∑ i, y i, ?_, ?_⟩
  · apply (mem_sum_body K _).mpr
    refine ⟨fun i => (x i, y i), hy, ?_⟩
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  · apply (mem_sum_body K _).mpr
    refine ⟨fun i => (x i, y i + r i), hyr, ?_⟩
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib]

/-- The hypotheses are the four signed coordinate totals, not an assumed
existence theorem for polygons. The conclusion constructs an actual convex body. -/
theorem exists_body_of_balanced_edges {ι : Type*} [Fintype ι] (e : ι → Plane)
    {w h : ℝ}
    (hxp : (∑ i, max (e i).1 0) = w) (hxn : (∑ i, max (-(e i).1) 0) = w)
    (hyp : (∑ i, max (e i).2 0) = h) (hyn : (∑ i, max (-(e i).2) 0) = h) :
    ∃ Q : ConvexBody Plane, Represents Q e ∧ width Q = w ∧ height Q = h := by
  have hw : 0 ≤ w := by rw [← hxp]; positivity
  have hh : 0 ≤ h := by rw [← hyp]; positivity
  let a (i : ι) := orientation (e i) * (e i).1
  let b (i : ι) := -orientation (e i) * (e i).2
  let lx := ∑ i, min 0 (a i)
  let ux := ∑ i, max 0 (a i)
  let ly := ∑ i, min 0 (b i)
  let uy := ∑ i, max 0 (b i)
  have hbound : ∀ p ∈ triangleSum e,
      (lx ≤ p.1 ∧ p.1 ≤ ux) ∧ (ly ≤ p.2 ∧ p.2 ≤ uy) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (mem_sum_body (fun i => triangleFromEdge (e i)) p).mp hp
    simp only [Prod.fst_sum, Prod.snd_sum]
    exact ⟨⟨Finset.sum_le_sum (fun i _ => (rightTriangle_bounds (a i) (b i) (hq i)).1.1),
      Finset.sum_le_sum (fun i _ => (rightTriangle_bounds (a i) (b i) (hq i)).1.2)⟩,
      ⟨Finset.sum_le_sum (fun i _ => (rightTriangle_bounds (a i) (b i) (hq i)).2.1),
      Finset.sum_le_sum (fun i _ => (rightTriangle_bounds (a i) (b i) (hq i)).2.2)⟩⟩
  have hbottom : ∃ x, (x, ly) ∈ triangleSum e ∧ (x + w, ly) ∈ triangleSum e := by
    simpa only [hxn, ly, triangleSum] using sum_horizontal_segments (fun i => triangleFromEdge
      (e i))
      (fun i => min 0 (b i)) (fun i => max (-(e i).1) 0)
      (fun i => (triangleFromEdge_extreme_segments (e i)).1)
  have htop : ∃ x, (x, uy) ∈ triangleSum e ∧ (x + w, uy) ∈ triangleSum e := by
    simpa only [hxp, uy, triangleSum] using sum_horizontal_segments (fun i => triangleFromEdge
      (e i))
      (fun i => max 0 (b i)) (fun i => max (e i).1 0)
      (fun i => (triangleFromEdge_extreme_segments (e i)).2.1)
  have hleft : ∃ y, (lx, y) ∈ triangleSum e ∧ (lx, y + h) ∈ triangleSum e := by
    simpa only [hyp, lx, triangleSum] using sum_vertical_segments (fun i => triangleFromEdge (e i))
      (fun i => min 0 (a i)) (fun i => max (e i).2 0)
      (fun i => (triangleFromEdge_extreme_segments (e i)).2.2.1)
  have hright : ∃ y, (ux, y) ∈ triangleSum e ∧ (ux, y + h) ∈ triangleSum e := by
    simpa only [hyn, ux, triangleSum] using sum_vertical_segments (fun i => triangleFromEdge (e i))
      (fun i => max 0 (a i)) (fun i => max (-(e i).2) 0)
      (fun i => (triangleFromEdge_extreme_segments (e i)).2.2.2)
  obtain ⟨Q, hQ⟩ := exists_rectangle_remainder (triangleSum e) hw hh hbound
    hbottom htop hleft hright
  have hbody : triangleSum e = (Q + rightTriangle 0 h) + rightTriangle w 0 := by
    apply ConvexBody.ext
    change (triangleSum e : Set Plane) = ((Q : Set Plane) + (rightTriangle 0 h : Set Plane)) + _
    rwa [rightTriangle_horizontal hw, rightTriangle_vertical hh]
  have hvarx : (∑ i, |(e i).1|) = 2 * w := by
    have hi (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
      rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx]
    simp_rw [hi]
    rw [Finset.sum_add_distrib, hxp, hxn]
    ring
  have hvary : (∑ i, |(e i).2|) = 2 * h := by
    have hi (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
      rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx]
    simp_rw [hi]
    rw [Finset.sum_add_distrib, hyp, hyn]
    ring
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro A
    have ht : 2 * mixedArea volume A (triangleSum e) =
        (∑ i, SupportGeometry.support (A : Set Plane) (normal (e i))) +
          h * width A + w * height A := by
      rw [triangleSum, mixedArea_sum_right, Finset.mul_sum]
      simp_rw [triangleFromEdge_mixedArea]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hx := support_sum_balanced A (fun i => -(e i).2) (0, 1) h hyn
        (by simpa using hyp)
      have hy := support_sum_balanced A (fun i => -(e i).1) (1, 0) w hxn
        (by simpa using hxp)
      have heX (i : ι) : (-(e i).2) • ((0, 1) : Plane) = (0, -(e i).2) := by ext <;> simp
      have heY (i : ι) : (-(e i).1) • ((1, 0) : Plane) = (-(e i).1, 0) := by ext <;> simp
      simp only [heX, Prod.neg_mk, neg_zero, support_axisX_sum] at hx
      simp only [heY, Prod.neg_mk, neg_zero, support_axisY_sum] at hy
      rw [hx, hy]
    rw [hbody, mixedArea_add_right, mixedArea_add_right] at ht
    nlinarith [rightTriangle_axisX_mixedArea A hw, rightTriangle_axisY_mixedArea A hh]
  · have ht := triangleSum_width e
    rw [hbody, width_add, width_add, rightTriangle_width, rightTriangle_width,
      abs_zero, abs_of_nonneg hw, hvarx] at ht
    linarith
  · have ht := triangleSum_height e
    rw [hbody, height_add, height_add, rightTriangle_height, rightTriangle_height,
      abs_zero, abs_of_nonneg hh, hvary] at ht
    linarith

end VolumePolynomials.PlanarEdges

end
end BalancedEdgeBody

end Papers.HeineShephard
