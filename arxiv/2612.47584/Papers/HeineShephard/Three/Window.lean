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

public import Papers.HeineShephard.PlanarRealization.Code
public import Papers.HeineShephard.VolumePolynomial.FirstVariableCoefficient

/-!
# Planar windows for the coordinate projections on p. 13

The eight-point hull is the Minkowski sum of a square of half-width
1 − t and a diamond with axis intercepts ±t. Each summand is generated
by two segments. The determinant formula still applies at the endpoints.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Planar.Coordinate

open Set MeasureTheory VolumePolynomials.PlanarExtrusion
open scoped Pointwise

/-- Corners of the unit coordinate square cut back by t along each adjacent side. -/
def window (t : ℝ) : Set Point :=
  {(1, 1 - t), (1, -(1 - t)), (-1, 1 - t), (-1, -(1 - t)),
    (1 - t, 1), (1 - t, -1), (-(1 - t), 1), (-(1 - t), -1)}

/-- Two opposite pairs of points exchanged by coordinate transposition. -/
def tiltedRectangle (p : ℝ) : Set Point := {(1, p), (-1, -p), (p, 1), (-p, -1)}

private def cross (a b : Point) : Set Point := {a, -a, b, -b}

private theorem centered_hull (a : Point) :
    centeredSegment a = convexHull ℝ {(-(1 / 2) : ℝ) • a, (1 / 2 : ℝ) • a} := by
  rw [convexHull_pair, centeredSegment, ← segment_eq_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  exact image_segment ℝ (LinearMap.toSpanSingleton ℝ Point a).toAffineMap _ _

private theorem cross_hull (a b : Point) :
    convexHull ℝ (cross a b) = zonotope [a + b, a - b] := by
  rw [zonotope, zonotope_singleton, centered_hull, centered_hull, ← convexHull_add]
  congr 1
  ext z
  simp only [cross, mem_add, mem_insert_iff, mem_singleton_iff, or_and_right, exists_or,
    exists_eq_left, neg_smul]
  rw [show -((1 / 2 : ℝ) • (a - b)) + -((1 / 2 : ℝ) • (a + b)) = -a by module,
    show -((1 / 2 : ℝ) • (a - b)) + (1 / 2 : ℝ) • (a + b) = b by module,
    show (1 / 2 : ℝ) • (a - b) + -((1 / 2 : ℝ) • (a + b)) = -b by module,
    show (1 / 2 : ℝ) • (a - b) + (1 / 2 : ℝ) • (a + b) = a by module]
  simp only [eq_comm (a := z), or_comm, or_left_comm, or_assoc]

/-- At p = 1 the two positive vertices coincide and the hull is a segment. -/
theorem tiltedRectangle_one : convexHull ℝ (tiltedRectangle 1) = segment ℝ (1, 1) (-1, -1) := by
  rw [show tiltedRectangle 1 = {(1, 1), (-1, -1)} by ext; simp [tiltedRectangle], convexHull_pair]

/-- Area of the four-point hull, including its degenerate endpoint. -/
theorem tiltedRectangle_area {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    volume.real (convexHull ℝ (tiltedRectangle p)) = 2 * (1 - p ^ 2) := by
  change volume.real (convexHull ℝ (cross (1, p) (p, 1))) = _
  rw [cross_hull, area_zonotope]
  simp only [pairArea, determinant, Prod.mk_add_mk, Prod.mk_sub_mk, List.map_nil,
    List.map_cons, List.sum_nil, List.sum_cons, add_zero, zero_add]
  rw [show (1 + p) * (p - 1) - (p + 1) * (1 - p) = -(2 * (1 - p ^ 2)) by ring,
    abs_neg, abs_of_nonneg (by nlinarith)]

private def inside (p q : ℝ) : Set Point :=
  {(p, q), (p, -q), (-p, q), (-p, -q), (q, p), (q, -p), (-q, p), (-q, -p)}

private theorem sum_points (t : ℝ) :
    cross (1 - t, 1 - t) (1 - t, -(1 - t)) + cross (t, 0) (0, t) =
      window t ∪ inside (1 - 2 * t) (1 - t) := by
  have add_pair (a b c d : ℝ) : (a, b) + (c, d) = (a + c, b + d) := rfl
  have neg_pair (a b : ℝ) : -(a, b) = (-a, -b) := rfl
  have hpm : 1 - t + -t = 1 - 2 * t := by ring
  have hmp : -(1 - t) + t = -(1 - 2 * t) := by ring
  have hmm : -(1 - t) + -t = -1 := by ring
  ext z
  simp only [cross, window, inside, mem_add, mem_union, mem_insert_iff, mem_singleton_iff,
    or_and_right, exists_or, exists_eq_left, neg_pair, add_pair, neg_zero, add_zero,
    neg_neg, sub_add_cancel, hpm, hmp, hmm, or_assoc]
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [eq_self, or_true, true_or]

private theorem inner_points {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    inside (1 - 2 * t) (1 - t) ⊆ convexHull ℝ (window t) := by
  have hor (x y : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y = 1 - t ∨ y = -(1 - t)) :
      (x, y) ∈ convexHull ℝ (window t) := by
    refine (convex_convexHull ℝ _).segment_subset (x := (-1, y)) (y := (1, y))
      (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) ?_
    · rcases hy with rfl | rfl <;> simp [window]
    · rcases hy with rfl | rfl <;> simp [window]
    · rw [← Prod.image_mk_segment_left]
      exact ⟨x, Icc_subset_segment hx, rfl⟩
  have ver (x y : ℝ) (hx : x = 1 - t ∨ x = -(1 - t)) (hy : y ∈ Icc (-1 : ℝ) 1) :
      (x, y) ∈ convexHull ℝ (window t) := by
    refine (convex_convexHull ℝ _).segment_subset (x := (x, -1)) (y := (x, 1))
      (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) ?_
    · rcases hx with rfl | rfl <;> simp [window]
    · rcases hx with rfl | rfl <;> simp [window]
    · rw [← Prod.image_mk_segment_right]
      exact ⟨y, Icc_subset_segment hy, rfl⟩
  have hp : 1 - 2 * t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hn : -(1 - 2 * t) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rintro z hz
  simp only [inside, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact hor _ _ hp (by simp)
    | exact hor _ _ hn (by simp)
    | exact ver _ _ (by simp) hp
    | exact ver _ _ (by simp) hn

/-- Area of the eight-point hull with four equal corner cuts. -/
theorem window_area {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    volume.real (convexHull ℝ (window t)) = 4 - 2 * t ^ 2 := by
  have he : convexHull ℝ (window t) = convexHull ℝ
      (cross (1 - t, 1 - t) (1 - t, -(1 - t)) + cross (t, 0) (0, t)) := by
    rw [sum_points]
    exact Subset.antisymm (convexHull_mono subset_union_left)
      (convexHull_min (union_subset (subset_convexHull ℝ _) (inner_points h h'))
        (convex_convexHull ℝ _))
  rw [he, convexHull_add, cross_hull, cross_hull, ← zonotope_append, area_zonotope]
  have hp := sub_nonneg.mpr h'
  simp only [List.cons_append, List.nil_append, pairArea, determinant, Prod.mk_add_mk,
    Prod.mk_sub_mk, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    zero_add, sub_zero, zero_sub, mul_zero, zero_mul, add_neg_cancel, sub_self, ← two_mul,
    sub_neg_eq_add, mul_neg, abs_neg, abs_mul, abs_of_nonneg h, abs_of_nonneg hp]
  rw [show -(t * t) - t * t = -(2 * t ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  ring

end Papers.HeineShephard.Planar.Coordinate
