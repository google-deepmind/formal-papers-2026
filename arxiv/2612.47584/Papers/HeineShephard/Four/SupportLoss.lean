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

public import Papers.HeineShephard.VolumePolynomial.FiniteInteractionBody

/-!
# Corner deficits in three coordinate planes

In the volume of a sum of three polygons in the coordinate planes, each
pair of matching edges of the second and third polygons tests the support
lost at a corner of the first one. Subtracting these losses removes all
axis contributions. The support rule uses the same finite mixed-area
representation for full-dimensional polygons, segments and points.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

/-- Missing area in the axis-aligned bounding rectangle. -/
def deficit (A : ConvexBody Plane) : ℝ := width A * height A - volume.real (A : Set Plane)

/-- The decrease in the coefficient of `xyz` in the three coordinate planes. -/
def cornerLoss (A B C : ConvexBody Plane) : ℝ :=
  width A * (width B * height C) + height A * (height B * width C) - 6 * triple A B C

theorem deficit_eq (ha : Represents A a) : 2 * deficit A = cornerPairing a a := by
  rw [deficit, ha.area_identity]
  ring

theorem deficit_nonneg (ha : Represents A a) : 0 ≤ deficit A := by
  linarith only [deficit_eq ha, cornerPairing_nonnegative a a]

theorem rectangle_triple (A B C : ConvexBody Plane) :
    6 * triple (boundingRectangle A) B C =
      width A * (width B * height C) + height A * (height B * width C) := by
  rw [boundingRectangle, triple, mapBody_add, mapBody_smul, mapBody_smul, mixed3_add_first,
    mixed3_smul_first _ _ _ (show 0 ≤ width A from measureReal_nonneg),
    mixed3_smul_first _ _ _ (show 0 ≤ height A from measureReal_nonneg)]
  change 6 * (width A * triple unitX B C + height A * triple unitY B C) = _
  rw [← triple_unitX, ← triple_unitY]
  ring

theorem rectangle_widths (A : ConvexBody Plane) :
    width (boundingRectangle A) = width A ∧ height (boundingRectangle A) = height A := by
  have hw : 0 ≤ width A := measureReal_nonneg
  have hh : 0 ≤ height A := measureReal_nonneg
  simp [boundingRectangle, width_add, height_add, width_smul _ hw, width_smul _ hh,
    height_smul _ hw, height_smul _ hh]

theorem cornerLoss_rectangle (A B C : ConvexBody Plane) :
    cornerLoss A B C = 6 * triple (boundingRectangle A) (boundingRectangle B)
      (boundingRectangle C) - 6 * triple A B C := by
  rw [rectangle_triple, (rectangle_widths B).1, (rectangle_widths B).2,
    (rectangle_widths C).1, (rectangle_widths C).2]
  rfl

/-- Support lost in cutting a corner. The direction is `(e.2, -e.1)`. -/
def supportLoss (A : ConvexBody Plane) (e : Plane) : ℝ :=
  SupportGeometry.support (A : Set Plane) (normal (0, e.2)) +
    SupportGeometry.support (A : Set Plane) (normal (e.1, 0)) -
      SupportGeometry.support (A : Set Plane) (normal e)

theorem pairKernel_horizontal (e : Plane) (x : ℝ) : pairKernel e (x, 0) = 0 := by
  simp [pairKernel_eq_min]

theorem pairKernel_vertical (e : Plane) (y : ℝ) : pairKernel e (0, y) = 0 := by
  simp [pairKernel_eq_min]

theorem supportLoss_eq (ha : Represents A a) (e : Plane) :
    supportLoss A e = ∑ i, pairKernel (a i) e := by
  have h (u : Plane) := ha.mixedArea_identity (triangleFromEdge_represents u)
  have he₀ (u) : edgeTriple u 0 = u := rfl
  have he₁ (u) : edgeTriple u 1 = (0, -u.2) := rfl
  have he₂ (u) : edgeTriple u 2 = (-u.1, 0) := rfl
  simp only [triangleFromEdge_mixedArea, triangleFromEdge_width, triangleFromEdge_height,
    cornerPairing, Fin.sum_univ_three, he₀, he₁, he₂, pairKernel_horizontal,
    pairKernel_vertical, add_zero] at h
  have hx := h (e.1, 0)
  have hy := h (0, e.2)
  simp only [neg_zero, normal_pair_zero, support_zero, pairKernel_horizontal, pairKernel_vertical,
    sum_const_zero, abs_zero, mul_zero] at hx hy
  unfold supportLoss
  linarith only [hx, hy, h e]

/-- Every pair of edges of B and C contributes a support loss. This identity
also covers axis-parallel edges, segments and points. -/
theorem cornerLoss_support (A : ConvexBody Plane) (hb : Represents B b) (hc : Represents C c) :
    cornerLoss A B C = ∑ j, ∑ k, supportLoss A (interactionEdge (b j) (c k)) := by
  let F (A : ConvexBody Plane) := cornerLoss A B C -
    ∑ j, ∑ k, supportLoss A (interactionEdge (b j) (c k))
  have haxis : AxisFunctional F := by
    have h := finite_representation_product_axis hb hc
    have hxy := AxisFunctional.sum (fun j => AxisFunctional.sum (fun k =>
      (axisFunctional_support_normal_X (interactionEdge (b j) (c k)).2).add
        (axisFunctional_support_normal_Y (interactionEdge (b j) (c k)).1)))
    have hr := (axisFunctional_width.smul (width B * height C)).add
      (axisFunctional_height.smul (height B * width C))
    apply ((hr.sub h).sub hxy).congr
    intro P
    simp only [F, cornerLoss, supportLoss, sum_sub_distrib]
    ring
  have hp (v : Plane) : F (pointBody v) = 0 := by
    have hl (u) : supportLoss (pointBody v) u = 0 := by
      simp only [supportLoss, support_pointBody, normal_apply]
      ring
    simp [F, hl, cornerLoss, triple_point, width, height, coe_pointBody, measureReal_def]
  have hx : F unitX = 0 := by
    have hl (u) : supportLoss unitX u = 0 := by simp [supportLoss, support_unitX]
    simp [F, hl, cornerLoss, triple_unitX]
  have hy : F unitY = 0 := by
    have hl (u) : supportLoss unitY u = 0 := by simp [supportLoss, support_unitY]
    simp [F, hl, cornerLoss, triple_unitY]
  exact sub_eq_zero.mp (haxis.eq_zero (hp _) (hp _) hx hy A)

/-- Finite minimum formula for the loss in Lemma 4.2. -/
theorem cornerLoss_eq (ha : Represents A a) (hb : Represents B b) (hc : Represents C c) :
    cornerLoss A B C = cornerPairing a (productEdges b c) := by
  simp only [cornerLoss_support A hb hc, supportLoss_eq ha, cornerPairing, productEdges,
    Fintype.sum_prod_type]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j =>
    ∑ k, pairKernel (a i) (interactionEdge (b j) (c k)))]
  exact sum_congr rfl fun _ _ => sum_comm

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
