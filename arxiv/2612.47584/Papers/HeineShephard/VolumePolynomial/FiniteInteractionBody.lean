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

namespace Papers.HeineShephard

@[expose] public section TripleAlgebra

/-! # Exact trilinearity and coordinate-supported remainders -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

theorem triple_add_middle (A B D C : ConvexBody Plane) :
    triple A (B + D) C = triple A B C + triple A D C := by
  simp only [triple, mapBody_add, mixed3_add_middle]

theorem triple_add_last (A B C D : ConvexBody Plane) :
    triple A B (C + D) = triple A B C + triple A B D := by
  simp only [triple, mapBody_add, mixed3_add_last]

theorem triple_smul_middle (A B C : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    triple A (r • B) C = r * triple A B C := by
  simp only [triple, mapBody_smul, mixed3_smul_middle _ _ _ hr]

theorem triple_smul_last (A B C : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    triple A B (r • C) = r * triple A B C := by
  simp only [triple, mapBody_smul, mixed3_smul_last _ _ _ hr]

theorem triple_translate_middle (A B C : ConvexBody Plane) (v : Plane) :
    triple A (translateBody v B) C = triple A B C := by
  have h := mixed3_translate (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedXZ C)
    0 (embedYZ v) 0
  simpa only [triple, mapBody_translate, translateBody_zero] using h

theorem triple_translate_last (A B C : ConvexBody Plane) (v : Plane) :
    triple A B (translateBody v C) = triple A B C := by
  have h := mixed3_translate (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedXZ C)
    0 0 (embedXZ v)
  simpa only [triple, mapBody_translate, translateBody_zero] using h

theorem triple_point (v : Plane) (B C : ConvexBody Plane) : triple (pointBody v) B C = 0 := by
  rw [triple, mapBody_pointBody, mixed3_point_first]

theorem triple_zero_middle (A C : ConvexBody Plane) : triple A 0 C = 0 := by
  rw [triple, mapBody_zero, mixed3_swap_first, mixed3_zero_first]

theorem triple_zero_last (A B : ConvexBody Plane) : triple A B 0 = 0 := by
  rw [triple, mapBody_zero, mixed3_swap_last, mixed3_swap_first, mixed3_zero_first]

theorem triple_sum_middle {ι : Type*} [Fintype ι] (A C : ConvexBody Plane)
    (B : ι → ConvexBody Plane) : triple A (∑ i, B i) C = ∑ i, triple A (B i) C := by
  classical
  have h (s : Finset ι) : triple A (∑ i ∈ s, B i) C = ∑ i ∈ s, triple A (B i) C := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, triple_zero_middle]
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, triple_add_middle, ih]
  exact h Finset.univ

theorem triple_sum_last {ι : Type*} [Fintype ι] (A B : ConvexBody Plane)
    (C : ι → ConvexBody Plane) : triple A B (∑ i, C i) = ∑ i, triple A B (C i) := by
  classical
  have h (s : Finset ι) : triple A B (∑ i ∈ s, C i) = ∑ i ∈ s, triple A B (C i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, triple_zero_last]
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, triple_add_last, ih]
  exact h Finset.univ

/-- The two functionals differ by a functional supported on the coordinate axes. -/
def AxisEquivalent (F G : ConvexBody Plane → ℝ) : Prop := AxisFunctional (fun A => F A - G A)

theorem AxisEquivalent.refl (F : ConvexBody Plane → ℝ) : AxisEquivalent F F := by
  simpa only [AxisEquivalent, sub_self] using AxisFunctional.zero

theorem AxisEquivalent.symm {F G : ConvexBody Plane → ℝ} (h : AxisEquivalent F G) :
    AxisEquivalent G F := by
  exact h.neg.congr (fun A => by ring)

theorem AxisEquivalent.trans {F G H : ConvexBody Plane → ℝ}
    (hFG : AxisEquivalent F G) (hGH : AxisEquivalent G H) : AxisEquivalent F H := by
  exact (hFG.add hGH).congr (fun A => by ring)

theorem AxisEquivalent.add {F F' G G' : ConvexBody Plane → ℝ}
    (hF : AxisEquivalent F F') (hG : AxisEquivalent G G') :
    AxisEquivalent (fun A => F A + G A) (fun A => F' A + G' A) := by
  exact (AxisFunctional.add hF hG).congr (fun A => by ring)

theorem AxisEquivalent.sum {ι : Type*} [Fintype ι]
    {F G : ι → ConvexBody Plane → ℝ} (h : ∀ i, AxisEquivalent (F i) (G i)) :
    AxisEquivalent (fun A => ∑ i, F i A) (fun A => ∑ i, G i A) := by
  change AxisFunctional (fun A => (∑ i, F i A) - ∑ i, G i A)
  apply (AxisFunctional.sum (F := fun i A => F i A - G i A) h).congr
  intro A
  exact Finset.sum_sub_distrib (s := Finset.univ) (fun i : ι => F i A) (fun i : ι => G i A)

theorem axisEquivalent_of_axisFunctional {F G : ConvexBody Plane → ℝ}
    (hF : AxisFunctional F) (hG : AxisFunctional G) : AxisEquivalent F G := hF.sub hG

theorem support_scaled_axis_pair (A : ConvexBody Plane) (v : Plane) (r : ℝ) :
    SupportGeometry.support (A : Set Plane) (normal (r • v)) +
      SupportGeometry.support (A : Set Plane) (normal (-(r • v))) =
        |r| * (SupportGeometry.support (A : Set Plane) (normal v) +
          SupportGeometry.support (A : Set Plane) (normal (-v))) := by
  have hn : -(r • v) = (-r) • v := by module
  rw [hn, support_normal_signed_smul, support_normal_signed_smul, neg_neg]
  have hsum : max r 0 + max (-r) 0 = |r| := by
    have hp := twice_positive_part r
    have hm := twice_positive_part (-r)
    rw [abs_neg] at hm
    linarith
  calc
    _ = (max r 0 + max (-r) 0) *
        (SupportGeometry.support (A : Set Plane) (normal v) +
          SupportGeometry.support (A : Set Plane) (normal (-v))) := by ring
    _ = _ := by rw [hsum]

theorem rightTriangle_axisX_eq_translate (r : ℝ) :
    ∃ v : Plane, rightTriangle r 0 = translateBody v (|r| • unitX) := by
  apply eq_translate_of_mixedArea_eq
  intro A
  have h : 2 * mixedArea volume A (rightTriangle r 0) = |r| * height A := by
    rw [rightTriangle_zero_right, mixedArea_translate_right, twice_mixedArea_segment_support]
    have he : ((r, 0) : Plane) = r • ((1, 0) : Plane) := by ext <;> simp
    rw [he, support_scaled_axis_pair]
    simpa using congrArg (|r| * ·) (support_axisY_sum A)
  rw [mixedArea_smul_right volume A unitX (abs_nonneg r)]
  rw [← twice_mixedArea_unitX A] at h
  nlinarith [h]

theorem rightTriangle_axisY_eq_translate (r : ℝ) :
    ∃ v : Plane, rightTriangle 0 r = translateBody v (|r| • unitY) := by
  apply eq_translate_of_mixedArea_eq
  intro A
  have h : 2 * mixedArea volume A (rightTriangle 0 r) = |r| * width A := by
    rw [rightTriangle_zero_left, mixedArea_translate_right, twice_mixedArea_segment_support]
    have he : ((0, r) : Plane) = r • ((0, 1) : Plane) := by ext <;> simp
    rw [he, support_scaled_axis_pair]
    simpa using congrArg (|r| * ·) (support_axisX_sum A)
  rw [mixedArea_smul_right volume A unitY (abs_nonneg r)]
  rw [← twice_mixedArea_unitY A] at h
  nlinarith [h]

theorem axisFunctional_triple_middle_triangle {b : Plane} (hb : b.1 = 0 ∨ b.2 = 0)
    (C : ConvexBody Plane) : AxisFunctional (fun A => 6 * triple A (triangleFromEdge b) C) := by
  rcases hb with hb | hb
  · have he : triangleFromEdge b = rightTriangle 0 (-b.2) := by simp [triangleFromEdge,
    orientation, hb]
    obtain ⟨v, hv⟩ := rightTriangle_axisY_eq_translate (-b.2)
    apply (axisFunctional_height.smul (|b.2| * width C)).congr
    intro A
    rw [he, hv, triple_translate_middle, triple_smul_middle _ _ _ (abs_nonneg _), abs_neg]
    nlinarith [congrArg (fun x : ℝ => |b.2| * x) (triple_middle_unitY A C)]
  · have he : triangleFromEdge b = rightTriangle b.1 0 := by simp [triangleFromEdge, orientation,
    hb]
    obtain ⟨v, hv⟩ := rightTriangle_axisX_eq_translate b.1
    apply (axisFunctional_width.smul (|b.1| * height C)).congr
    intro A
    rw [he, hv, triple_translate_middle, triple_smul_middle _ _ _ (abs_nonneg _)]
    nlinarith [congrArg (fun x : ℝ => |b.1| * x) (triple_middle_unitX A C)]

theorem axisFunctional_triple_last_triangle {c : Plane} (hc : c.1 = 0 ∨ c.2 = 0)
    (B : ConvexBody Plane) : AxisFunctional (fun A => 6 * triple A B (triangleFromEdge c)) := by
  rcases hc with hc | hc
  · have he : triangleFromEdge c = rightTriangle 0 (-c.2) := by simp [triangleFromEdge,
    orientation, hc]
    obtain ⟨v, hv⟩ := rightTriangle_axisY_eq_translate (-c.2)
    apply (axisFunctional_width.smul (|c.2| * width B)).congr
    intro A
    rw [he, hv, triple_translate_last, triple_smul_last _ _ _ (abs_nonneg _), abs_neg]
    nlinarith [congrArg (fun x : ℝ => |c.2| * x) (triple_last_unitY A B)]
  · have he : triangleFromEdge c = rightTriangle c.1 0 := by simp [triangleFromEdge, orientation,
    hc]
    obtain ⟨v, hv⟩ := rightTriangle_axisX_eq_translate c.1
    apply (axisFunctional_height.smul (|c.1| * height B)).congr
    intro A
    rw [he, hv, triple_translate_last, triple_smul_last _ _ _ (abs_nonneg _)]
    nlinarith [congrArg (fun x : ℝ => |c.1| * x) (triple_last_unitX A B)]

end VolumePolynomials.PlanarInteraction

end
end TripleAlgebra

@[expose] public section RoofInteractionAlgebra

/-! # The exact non-axis vector contributed by the two roof facets -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

/-- Nonaxial edge contribution from the upper roof of the pair of right triangles. -/
def upperRoofEdge (a b c d : ℝ) : Plane :=
  (-|a| * |c| * max b 0 / a, |a| * |c| * max d 0 / c)

/-- Nonaxial edge contribution from the lower roof of the pair of right triangles. -/
def lowerRoofEdge (a b c d : ℝ) : Plane :=
  (|a| * |c| * min b 0 / a, -|a| * |c| * min d 0 / c)

/-- Upper roof contribution from the negative horizontal components of two input edges. -/
def upperProductEdge (b c : Plane) : Plane :=
  (if b.1 < 0 then -|c.1| * b.2 else 0, if c.1 < 0 then |b.1| * c.2 else 0)

/-- Lower roof contribution from the positive horizontal components of two input edges. -/
def lowerProductEdge (b c : Plane) : Plane :=
  (if 0 < b.1 then -|c.1| * b.2 else 0, if 0 < c.1 then |b.1| * c.2 else 0)

theorem oriented_vertical_ratios {e : Plane} (hx : e.1 ≠ 0) (hy : e.2 ≠ 0) :
    |e.1| * max (-orientation e * e.2) 0 / (orientation e * e.1) =
      (if e.1 < 0 then e.2 else 0) ∧
    |e.1| * min (-orientation e * e.2) 0 / (orientation e * e.1) =
      (if 0 < e.1 then -e.2 else 0) := by
  have hprod : (-orientation e * e.2) * e.1 < 0 := by
    have h := orientation_mul_product e
    have hp := abs_pos.mpr (mul_ne_zero hx hy)
    nlinarith
  have hk := orientation_ne_zero e
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · have hb : 0 < -orientation e * e.2 := by
      by_contra h
      have hn := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) hx'.le
      linarith
    rw [max_eq_left hb.le, min_eq_right hb.le, abs_of_neg hx',
      ite_eq_left hx', ite_eq_right (not_lt_of_ge hx'.le)]
    constructor
    · field_simp [hk, hx]
    · simp
  · have hb : -orientation e * e.2 < 0 := by
      by_contra h
      have hn := mul_nonneg (le_of_not_gt h) hx'.le
      linarith
    rw [max_eq_right hb.le, min_eq_left hb.le, abs_of_pos hx',
      ite_eq_right (not_lt_of_ge hx'.le), ite_eq_left hx']
    constructor
    · simp
    · field_simp [hk, hx]

theorem upperRoofEdge_oriented {b c : Plane}
    (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) :
    upperRoofEdge (orientation b * b.1) (-orientation b * b.2)
      (orientation c * c.1) (-orientation c * c.2) = upperProductEdge b c := by
  have hb := (oriented_vertical_ratios hb1 hb2).1
  have hc := (oriented_vertical_ratios hc1 hc2).1
  have hab : |orientation b * b.1| = |b.1| := by rw [abs_mul, abs_orientation, one_mul]
  have hac : |orientation c * c.1| = |c.1| := by rw [abs_mul, abs_orientation, one_mul]
  apply Prod.ext
  · change -|orientation b * b.1| * |orientation c * c.1| *
      max (-orientation b * b.2) 0 / (orientation b * b.1) = _
    rw [hab, hac]
    calc
      _ = -|c.1| * (|b.1| * max (-orientation b * b.2) 0 / (orientation b * b.1)) := by ring
      _ = _ := by rw [hb]; split_ifs with h <;> simp [upperProductEdge, h]
  · change |orientation b * b.1| * |orientation c * c.1| *
      max (-orientation c * c.2) 0 / (orientation c * c.1) = _
    rw [hab, hac]
    calc
      _ = |b.1| * (|c.1| * max (-orientation c * c.2) 0 / (orientation c * c.1)) := by ring
      _ = _ := by rw [hc]; split_ifs with h <;> simp [upperProductEdge, h]

theorem lowerRoofEdge_oriented {b c : Plane}
    (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) :
    lowerRoofEdge (orientation b * b.1) (-orientation b * b.2)
      (orientation c * c.1) (-orientation c * c.2) = lowerProductEdge b c := by
  have hb := (oriented_vertical_ratios hb1 hb2).2
  have hc := (oriented_vertical_ratios hc1 hc2).2
  have hab : |orientation b * b.1| = |b.1| := by rw [abs_mul, abs_orientation, one_mul]
  have hac : |orientation c * c.1| = |c.1| := by rw [abs_mul, abs_orientation, one_mul]
  apply Prod.ext
  · change |orientation b * b.1| * |orientation c * c.1| *
      min (-orientation b * b.2) 0 / (orientation b * b.1) = _
    rw [hab, hac]
    calc
      _ = |c.1| * (|b.1| * min (-orientation b * b.2) 0 / (orientation b * b.1)) := by ring
      _ = _ := by rw [hb]; split_ifs with h <;> simp [lowerProductEdge, h]
  · change -|orientation b * b.1| * |orientation c * c.1| *
      min (-orientation c * c.2) 0 / (orientation c * c.1) = _
    rw [hab, hac]
    calc
      _ = -|b.1| * (|c.1| * min (-orientation c * c.2) 0 / (orientation c * c.1)) := by ring
      _ = _ := by rw [hc]; split_ifs with h <;> simp [lowerProductEdge, h]

theorem roof_product_axis_equivalent {b c : Plane} (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) :
    AxisEquivalent (fun A => SupportGeometry.support (A : Set Plane) (normal
      (upperProductEdge b c)) +
      SupportGeometry.support (A : Set Plane) (normal (lowerProductEdge b c)))
      (fun A => SupportGeometry.support (A : Set Plane) (normal (interactionEdge b c))) := by
  rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_or_gt_of_ne hc with hc | hc
  · have hq := mul_pos_of_neg_of_neg hb hc
    have hup : upperProductEdge b c = interactionEdge b c := by
      simp [upperProductEdge, interactionEdge, hb, hc, hq]
    have hlo : lowerProductEdge b c = 0 := by
      simp [lowerProductEdge, not_lt_of_ge hb.le, not_lt_of_ge hc.le]
    rw [hup, hlo]
    simpa only [normal_zero, support_zero, add_zero, sub_self,
      AxisEquivalent] using AxisFunctional.zero
  · have hq : ¬0 < b.1 * c.1 := not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hb.le hc.le)
    have hu : (upperProductEdge b c).2 = 0 := by simp [upperProductEdge, not_lt_of_ge hc.le]
    have hl : (lowerProductEdge b c).1 = 0 := by simp [lowerProductEdge, not_lt_of_ge hb.le]
    have h := (axisFunctional_support_normal (Or.inr hu)).add (axisFunctional_support_normal
      (Or.inl hl))
    simpa only [AxisEquivalent, interactionEdge, ite_eq_right hq, normal_zero, support_zero,
      sub_zero] using h
  · have hq : ¬0 < b.1 * c.1 := not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb.le hc.le)
    have hu : (upperProductEdge b c).1 = 0 := by simp [upperProductEdge, not_lt_of_ge hb.le]
    have hl : (lowerProductEdge b c).2 = 0 := by simp [lowerProductEdge, not_lt_of_ge hc.le]
    have h := (axisFunctional_support_normal (Or.inl hu)).add (axisFunctional_support_normal
      (Or.inr hl))
    simpa only [AxisEquivalent, interactionEdge, ite_eq_right hq, normal_zero, support_zero,
      sub_zero] using h
  · have hq := mul_pos hb hc
    have hup : upperProductEdge b c = 0 := by
      simp [upperProductEdge, not_lt_of_ge hb.le, not_lt_of_ge hc.le]
    have hlo : lowerProductEdge b c = interactionEdge b c := by
      simp [lowerProductEdge, interactionEdge, hb, hc, hq]
    rw [hup, hlo]
    simpa only [normal_zero, support_zero, zero_add, sub_self,
      AxisEquivalent] using AxisFunctional.zero

end VolumePolynomials.PlanarInteraction

end
end RoofInteractionAlgebra

@[expose] public section PrismAxisRemainder

/-! # Identification of the non-axis part of the actual triple mixed volume -/

noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

theorem support_embedXY (A : ConvexBody Plane) (l : Space →L[ℝ] ℝ) :
    SupportGeometry.support (mapBody embedXY A : Set Space) l =
      SupportGeometry.support (A : Set Plane) (l.comp embedXY) := by
  unfold SupportGeometry.support
  rw [coe_mapBody, Set.image_image]
  rfl

theorem normal_upperRoofEdge (a b c d : ℝ) :
    normal (upperRoofEdge a b c d) =
      (|a| * |c|) • ((upperPrismNormal a b c d).comp embedXY) := by
  apply ContinuousLinearMap.ext
  intro p
  change (|a| * |c| * max d 0 / c) * p.1 - (-|a| * |c| * max b 0 / a) * p.2 =
    (|a| * |c|) * (0 + (max d 0 / c) * p.1 + (max b 0 / a) * p.2)
  ring

theorem normal_lowerRoofEdge (a b c d : ℝ) :
    normal (lowerRoofEdge a b c d) =
      (|a| * |c|) • ((lowerPrismNormal a b c d).comp embedXY) := by
  apply ContinuousLinearMap.ext
  intro p
  change (-|a| * |c| * min d 0 / c) * p.1 - (|a| * |c| * min b 0 / a) * p.2 =
    (|a| * |c|) * (-(0 : ℝ) - (min d 0 / c) * p.1 - (min b 0 / a) * p.2)
  ring

theorem prism_roof_support {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (A : ConvexBody Plane) :
    prismWeight a b c d ha hb hc 4 *
        SupportGeometry.support (A : Set Plane) ((prismNormals a b c d 4).comp embedXY) =
      SupportGeometry.support (A : Set Plane) (normal (upperRoofEdge a b c d)) ∧
    prismWeight a b c d ha hb hc 5 *
        SupportGeometry.support (A : Set Plane) ((prismNormals a b c d 5).comp embedXY) =
      SupportGeometry.support (A : Set Plane) (normal (lowerRoofEdge a b c d)) := by
  have hH := prismHalfHeight_positive (d := d) hb
  have hw := prism_roof_weights ha hb hc hd
  have hsmul (r : ℝ) (l : Space →L[ℝ] ℝ) : (r • l).comp embedXY = r • (l.comp embedXY) := by
    apply ContinuousLinearMap.ext
    intro p
    rfl
  constructor
  · change prismWeight a b c d ha hb hc 4 *
      SupportGeometry.support (A : Set Plane)
        (((prismHalfHeight b d)⁻¹ • upperPrismNormal a b c d).comp embedXY) = _
    rw [hsmul, support_smul_functional _ _ (inv_nonneg.mpr hH.le), normal_upperRoofEdge,
      support_smul_functional _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    calc
      _ = (prismWeight a b c d ha hb hc 4 / prismHalfHeight b d) *
        SupportGeometry.support (A : Set Plane) ((upperPrismNormal a b c d).comp embedXY) := by ring
      _ = _ := by rw [hw.1]
  · change prismWeight a b c d ha hb hc 5 *
      SupportGeometry.support (A : Set Plane)
        (((prismHalfHeight b d)⁻¹ • lowerPrismNormal a b c d).comp embedXY) = _
    rw [hsmul, support_smul_functional _ _ (inv_nonneg.mpr hH.le), normal_lowerRoofEdge,
      support_smul_functional _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    calc
      _ = (prismWeight a b c d ha hb hc 5 / prismHalfHeight b d) *
        SupportGeometry.support (A : Set Plane) ((lowerPrismNormal a b c d).comp embedXY) := by ring
      _ = _ := by rw [hw.2]

theorem prism_axis_remainder {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    AxisEquivalent (fun A => 3 * mixed3 (mapBody embedXY A)
      (trianglePlaneSum a b c d) (trianglePlaneSum a b c d))
      (fun A => SupportGeometry.support (A : Set Plane) (normal (upperRoofEdge a b c d)) +
        SupportGeometry.support (A : Set Plane) (normal (lowerRoofEdge a b c d))) := by
  let index (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩
  let F (i : Fin 4) (A : ConvexBody Plane) := prismWeight a b c d ha hb hc (index i) *
    SupportGeometry.support (A : Set Plane) ((prismNormals a b c d (index i)).comp embedXY)
  have hF (i : Fin 4) : AxisFunctional (F i) := by
    let l := (prismNormals a b c d (index i)).comp embedXY
    have he : (edgeOfFunctional l).1 = 0 ∨ (edgeOfFunctional l).2 = 0 := by
      fin_cases i <;> simp [l, index, prismNormals, edgeOfFunctional, embedXY,
        xCoord, yCoord]
    have hs := axisFunctional_support_normal he
    simp only [normal_edgeOfFunctional] at hs
    exact hs.smul (prismWeight a b c d ha hb hc (index i))
  apply (AxisFunctional.sum hF).congr
  intro A
  have h := prism_first_variation ha hb hc hd (mapBody embedXY A)
  simp only [support_embedXY] at h
  let G (i : Fin 6) : ℝ := prismWeight a b c d ha hb hc i *
    SupportGeometry.support (A : Set Plane) ((prismNormals a b c d i).comp embedXY)
  change 3 * mixed3 (mapBody embedXY A) (trianglePlaneSum a b c d)
    (trianglePlaneSum a b c d) = ∑ i, G i at h
  have hroof := prism_roof_support ha hb hc hd A
  change G 4 = SupportGeometry.support (A : Set Plane) (normal (upperRoofEdge a b c d)) ∧
    G 5 = SupportGeometry.support (A : Set Plane) (normal (lowerRoofEdge a b c d)) at hroof
  have hsum6 : (∑ i, G i) = G 0 + (G 1 + (G 2 + (G 3 + (G 4 + G 5)))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  have hsum4 : (∑ i, F i A) = G 0 + (G 1 + (G 2 + G 3)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  rw [hsum6, hroof.1, hroof.2] at h
  change (∑ i, F i A) = _
  rw [hsum4]
  linarith

theorem triple_sum_axis_difference (B C : ConvexBody Plane) :
    AxisEquivalent (fun A => 6 * triple A B C)
      (fun A => 3 * mixed3 (mapBody embedXY A)
        (mapBody embedYZ B + mapBody embedXZ C) (mapBody embedYZ B + mapBody embedXZ C)) := by
  have h := ((axisFunctional_width.smul (-volume.real (B : Set Plane))).add
    (axisFunctional_height.smul (-volume.real (C : Set Plane))))
  apply h.congr
  intro A
  dsimp only
  rw [mixed3_add_middle, mixed3_add_last, mixed3_add_last,
    mixed3_swap_last (mapBody embedXY A) (mapBody embedXZ C) (mapBody embedYZ B)]
  have hB := repeated_XY_YZ A B
  have hC := repeated_XY_XZ A C
  dsimp only [triple]
  linarith

/-- For a pair of actual right triangles, the sole non-axis contribution is
exactly the required product vector. The remaining terms are proved to lie
in the four-dimensional coordinate support space. -/
theorem triangle_pair_axis_equivalent (b c : Plane) :
    AxisEquivalent (fun A => 6 * triple A (triangleFromEdge b) (triangleFromEdge c))
      (fun A => SupportGeometry.support (A : Set Plane) (normal (interactionEdge b c))) := by
  by_cases hb : b.1 = 0 ∨ b.2 = 0
  · exact axisEquivalent_of_axisFunctional
      (axisFunctional_triple_middle_triangle hb (triangleFromEdge c))
      (axisFunctional_support_normal (interactionEdge_axis_left hb))
  by_cases hc : c.1 = 0 ∨ c.2 = 0
  · exact axisEquivalent_of_axisFunctional
      (axisFunctional_triple_last_triangle hc (triangleFromEdge b))
      (axisFunctional_support_normal (interactionEdge_axis_right hc))
  have hb1 : b.1 ≠ 0 := fun h => hb (Or.inl h)
  have hb2 : b.2 ≠ 0 := fun h => hb (Or.inr h)
  have hc1 : c.1 ≠ 0 := fun h => hc (Or.inl h)
  have hc2 : c.2 ≠ 0 := fun h => hc (Or.inr h)
  have hab : orientation b * b.1 ≠ 0 := mul_ne_zero (orientation_ne_zero b) hb1
  have hbb : -orientation b * b.2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (orientation_ne_zero b)) hb2
  have hac : orientation c * c.1 ≠ 0 := mul_ne_zero (orientation_ne_zero c) hc1
  have hbc : -orientation c * c.2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (orientation_ne_zero c)) hc2
  have hp := prism_axis_remainder hab hbb hac hbc
  rw [upperRoofEdge_oriented hb1 hb2 hc1 hc2,
    lowerRoofEdge_oriented hb1 hb2 hc1 hc2] at hp
  exact ((triple_sum_axis_difference (triangleFromEdge b) (triangleFromEdge c)).trans hp).trans
    (roof_product_axis_equivalent hb1 hc1)

end VolumePolynomials.PlanarInteraction

end
end PrismAxisRemainder

@[expose] public section FiniteInteractionBody

/-! # The genuine three-dimensional interaction identity for finite edge data

Actual Minkowski decompositions reduce arbitrary finite representations to
right-triangle pairs. Their four-axis remainder is eliminated by translation
and the two unit segments. This proves the mixed-volume identity, not merely
the existence of a body with a prescribed Fourier matrix.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

theorem AxisEquivalent.congr {F G F' G' : ConvexBody Plane → ℝ}
    (h : AxisEquivalent F G) (hF : ∀ A, F A = F' A) (hG : ∀ A, G A = G' A) :
    AxisEquivalent F' G' := by
  apply AxisFunctional.congr h
  intro A
  rw [hF A, hG A]

theorem axisFunctional_triple_middle_rectangle (B C : ConvexBody Plane) :
    AxisFunctional (fun A => 6 * triple A (boundingRectangle B) C) := by
  have h := (axisFunctional_width.smul (width B * height C)).add
    (axisFunctional_height.smul (height B * width C))
  apply h.congr
  intro A
  rw [boundingRectangle, triple_add_middle,
    triple_smul_middle _ _ _ (show 0 ≤ width B from measureReal_nonneg),
    triple_smul_middle _ _ _ (show 0 ≤ height B from measureReal_nonneg)]
  have hx := congrArg (width B * ·) (triple_middle_unitX A C)
  have hy := congrArg (height B * ·) (triple_middle_unitY A C)
  nlinarith

theorem axisFunctional_triple_last_rectangle (B C : ConvexBody Plane) :
    AxisFunctional (fun A => 6 * triple A B (boundingRectangle C)) := by
  have h := (axisFunctional_height.smul (width C * height B)).add
    (axisFunctional_width.smul (height C * width B))
  apply h.congr
  intro A
  rw [boundingRectangle, triple_add_last,
    triple_smul_last _ _ _ (show 0 ≤ width C from measureReal_nonneg),
    triple_smul_last _ _ _ (show 0 ≤ height C from measureReal_nonneg)]
  have hx := congrArg (width C * ·) (triple_last_unitX A B)
  have hy := congrArg (height C * ·) (triple_last_unitY A B)
  nlinarith

theorem finite_representation_triple_reduction {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c) :
    AxisEquivalent (fun A => 6 * triple A B C)
      (fun A => 6 * triple A (triangleSum b) (triangleSum c)) := by
  obtain ⟨vB, hvB⟩ := hB.triangleSum_eq_translate
  obtain ⟨vC, hvC⟩ := hC.triangleSum_eq_translate
  have hR := ((axisFunctional_triple_middle_rectangle B C).add
    (axisFunctional_triple_last_rectangle B C)).add
    (axisFunctional_triple_middle_rectangle B (boundingRectangle C))
  apply hR.neg.congr
  intro A
  dsimp only
  rw [hvB, hvC, triple_translate_middle, triple_translate_last,
    triple_add_middle, triple_add_last, triple_add_last]
  ring

theorem finite_representation_product_axis {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c) :
    AxisEquivalent (fun A => 6 * triple A B C)
      (fun A => ∑ i, ∑ j, SupportGeometry.support (A : Set Plane) (normal (interactionEdge (b i)
        (c j)))) := by
  have hsum := AxisEquivalent.sum (fun i : ι => AxisEquivalent.sum
    (fun j : κ => triangle_pair_axis_equivalent (b i) (c j)))
  have hpair : AxisEquivalent (fun A => 6 * triple A (triangleSum b) (triangleSum c))
      (fun A => ∑ i, ∑ j, SupportGeometry.support (A : Set Plane)
        (normal (interactionEdge (b i) (c j)))) := by
    apply hsum.congr
    · intro A
      simp only [triangleSum, triple_sum_middle, triple_sum_last, Finset.mul_sum]
      rw [Finset.sum_comm]
    · intro A
      rfl
  exact (finite_representation_triple_reduction hB hC).trans hpair

theorem completed_representation_axis {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hQ : Represents Q (completedEdges (productEdges b c))) :
    AxisEquivalent (fun A => ∑ i, ∑ j,
      SupportGeometry.support (A : Set Plane) (normal (interactionEdge (b i) (c j))))
      (fun A => 2 * mixedArea volume A Q) := by
  have haxis (k : Fin 4) : AxisFunctional (fun A =>
      SupportGeometry.support (A : Set Plane) (normal (axisCompletion (productEdges b c) k))) := by
    apply axisFunctional_support_normal
    fin_cases k <;> simp [axisCompletion]
  apply (AxisFunctional.sum haxis).neg.congr
  intro A
  have h := hQ A
  simp only [completedEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    productEdges, Fintype.sum_prod_type] at h
  linarith

/-- The support formula for every input with a finite first-variation
representation. This includes every positive-area polygon and the explicit
finite logarithmic witnesses constructed from balanced vectors. -/
theorem finite_interaction_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C Q : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1)
    (hQ : Represents Q (completedEdges (productEdges b c)))
    (hQw : width Q = 1) (hQh : height Q = 1) :
    ∀ A : ConvexBody Plane, 6 * triple A B C = 2 * mixedArea volume A Q := by
  have haxis := (finite_representation_product_axis hB hC).trans (completed_representation_axis hQ)
  have hpoint (v : Plane) : 6 * triple (pointBody v) B C - 2 * mixedArea volume (pointBody v) Q =
    0 := by
    rw [triple_point, mixedArea_point_left]
    ring
  have hx : 6 * triple unitX B C - 2 * mixedArea volume unitX Q = 0 := by
    rw [triple_unitX, mixedArea_symm volume unitX Q, twice_mixedArea_unitX, hBw, hCh, hQh]
    norm_num
  have hy : 6 * triple unitY B C - 2 * mixedArea volume unitY Q = 0 := by
    rw [triple_unitY, mixedArea_symm volume unitY Q, twice_mixedArea_unitY, hBh, hCw, hQw]
    norm_num
  have hzero := AxisFunctional.eq_zero haxis (hpoint (1, 0)) (hpoint (0, 1)) hx hy
  intro A
  exact sub_eq_zero.mp (hzero A)

theorem finite_interaction_body {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, width Q = 1 ∧ height Q = 1 ∧
      (∀ A, 6 * triple A B C = 2 * mixedArea volume A Q) ∧
      max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real
        (Q : Set Plane) ∧
      Represents Q (completedEdges (productEdges b c)) := by
  obtain ⟨Q, hQ, hQw, hQh⟩ := exists_productEdge_body hB hC hBw hBh hCw hCh
  exact ⟨Q, hQw, hQh, finite_interaction_identity hB hC hBw hBh hCw hCh hQ hQw hQh,
    productEdge_body_area_ge_inputs hB hC hBw hBh hCw hCh hQ hQw hQh, hQ⟩

/-- The interaction body for arbitrary positive-area polygons, with the literal
mixed-volume functional and ordinary coordinate widths. -/
theorem polygon_interaction_body (B C : ConvexBody Plane)
    (hB : PolytopeGeometry.IsFiniteHull (B : Set Plane))
    (hC : PolytopeGeometry.IsFiniteHull (C : Set Plane))
    (hBa : 0 < volume.real (B : Set Plane)) (hCa : 0 < volume.real (C : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, width Q = 1 ∧ height Q = 1 ∧
      (∀ A, 6 * triple A B C = 2 * mixedArea volume A Q) ∧
      max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real
        (Q : Set Plane) := by
  obtain ⟨m, b, hb⟩ := exists_representation B hB hBa
  obtain ⟨n, c, hc⟩ := exists_representation C hC hCa
  obtain ⟨Q, hQw, hQh, hQV, hQa, _⟩ := finite_interaction_body hb hc hBw hBh hCw hCh
  exact ⟨Q, hQw, hQh, hQV, hQa⟩

end VolumePolynomials.PlanarInteraction

end
end FiniteInteractionBody

end Papers.HeineShephard
