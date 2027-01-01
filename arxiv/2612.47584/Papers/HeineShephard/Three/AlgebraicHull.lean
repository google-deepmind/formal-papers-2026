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

public import Papers.HeineShephard.Three.AlgebraicTracks

/-!
# Algebraic vertices from algebraic edge vectors

The mixed-area representation fixes a polygon only up to translation.
The edge-triangle identity writes a translate of the polygon plus its
bounding rectangle as a sum of right triangles. All these triangles and
the rectangle have algebraic vertices. Cancelling the rectangle preserves
algebraicity even for segments and points.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Pointwise
namespace Papers.HeineShephard.Planar

open VolumePolynomials VolumePolynomials.PolytopeGeometry OAI.Paper092
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner

variable {ι : Type} [Fintype ι]

/-- A finite convex hull with real algebraic generating points. -/
def AlgebraicHull (C : Set Point) : Prop :=
  ∃ S : Set Point, S.Finite ∧ C = convexHull ℝ S ∧ ∀ x ∈ S, AlgebraicPoint x

namespace AlgebraicHull

theorem finiteHull {C : Set Point} (h : AlgebraicHull C) : IsFiniteHull C := by
  obtain ⟨S, hS, he, _⟩ := h
  exact ⟨S, hS, he⟩

theorem vertices {C : Set Point} (h : AlgebraicHull C) (x : Point)
    (hx : x ∈ C.extremePoints ℝ) : IsAlgebraic ℚ x.1 ∧ IsAlgebraic ℚ x.2 := by
  obtain ⟨_, _, rfl, ha⟩ := h
  have hp := ha x (extremePoints_convexHull_subset hx)
  exact ⟨mem_algebraicClosure_iff.mp hp.1, mem_algebraicClosure_iff.mp hp.2⟩

theorem zero : AlgebraicHull (0 : Set Point) := by
  refine ⟨{0}, Set.finite_singleton _, (convexHull_singleton (𝕜 := ℝ) 0).symm, ?_⟩
  rintro x (rfl : x = 0)
  exact ⟨zero_mem _, zero_mem _⟩

theorem add {C D : Set Point} (hc : AlgebraicHull C) (hd : AlgebraicHull D) :
    AlgebraicHull (C + D) := by
  obtain ⟨S, hs, rfl, ha⟩ := hc
  obtain ⟨T, ht, rfl, hb⟩ := hd
  refine ⟨S + T, hs.add ht, (convexHull_add S T).symm, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨add_mem (ha x hx).1 (hb y hy).1, add_mem (ha x hx).2 (hb y hy).2⟩

theorem smul {C : Set Point} (hc : AlgebraicHull C) {r : ℝ}
    (hr : r ∈ algebraicClosure ℚ ℝ) : AlgebraicHull (r • C) := by
  obtain ⟨S, hs, rfl, ha⟩ := hc
  refine ⟨r • S, hs.image (fun x => r • x), (convexHull_smul r S).symm, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mul_mem hr (ha x hx).1, mul_mem hr (ha x hx).2⟩

private theorem centered_segment {u : Point} (hu : AlgebraicPoint u) :
    AlgebraicHull (segmentBody u : Set Point) := by
  let f := (LinearMap.toSpanSingleton ℝ Point u).toAffineMap
  have h : (segmentBody u : Set Point) =
      convexHull ℝ {f (-(1 / 2)), f (1 / 2)} := by
    change f '' Set.Icc (-(1 / 2 : ℝ)) (1 / 2) = _
    rw [← segment_eq_Icc (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num), image_segment,
      convexHull_pair]
  have ha (r : ℝ) (hr : r ∈ algebraicClosure ℚ ℝ) : AlgebraicPoint (f r) :=
    ⟨mul_mem hr hu.1, mul_mem hr hu.2⟩
  have hh : (1 / 2 : ℝ) ∈ algebraicClosure ℚ ℝ := by
    simp
  refine ⟨_, Set.finite_singleton _ |>.insert _, h, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro _ (rfl | rfl)
  · exact ha _ (neg_mem hh)
  · exact ha _ hh

private theorem triangle {e : Point} (he : AlgebraicPoint e) :
    AlgebraicHull (triangleFromEdge e : Set Point) := by
  have ho : orientation e ∈ algebraicClosure ℚ ℝ := by
    unfold orientation
    split
    · exact one_mem _
    · exact neg_mem (one_mem _)
  let a := orientation e * e.1
  let b := -orientation e * e.2
  have ha : a ∈ algebraicClosure ℚ ℝ := mul_mem ho he.1
  have hb : b ∈ algebraicClosure ℚ ℝ := mul_mem (neg_mem ho) he.2
  let f := (diagonalLinear a b).toLinearMap.toAffineMap
  refine ⟨f '' Set.range triangleVertices, (Set.finite_range _).image f, ?_, ?_⟩
  · change f '' (unitTriangle : Set Point) = _
    rw [unitTriangle_eq_convexHull, f.image_convexHull]
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change AlgebraicPoint (diagonalLinear a b (triangleVertices i))
    rw [diagonalLinear_apply]
    have hv : AlgebraicPoint (triangleVertices i) := by
      fin_cases i
      · exact ⟨zero_mem _, zero_mem _⟩
      · exact ⟨one_mem _, zero_mem _⟩
      · exact ⟨zero_mem _, one_mem _⟩
    exact ⟨mul_mem ha hv.1, mul_mem hb hv.2⟩

private theorem triangles {e : ι → Point} (he : ∀ i, AlgebraicPoint (e i)) :
    AlgebraicHull (triangleSum e : Set Point) := by
  rw [triangleSum, coe_sum_body]
  exact sum_induction _ AlgebraicHull (fun _ _ h h' => h.add h') zero (fun i _ => triangle (he i))

private theorem rectangle {P : PlanarBody} {e : ι → Point}
    (h : Represents P e) (he : ∀ i, AlgebraicPoint (e i)) :
    AlgebraicHull (boundingRectangle P : Set Point) := by
  let A := algebraicClosure ℚ ℝ
  have hm {x : ℝ} (hx : x ∈ A) : max x 0 ∈ A := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h]
      exact zero_mem _
    · rwa [max_eq_left h]
  have hw : width P ∈ A := by
    rw [← h.signed_variation.1]
    exact A.sum_mem fun i _ => hm (he i).1
  have hh : height P ∈ A := by
    rw [← h.signed_variation.2.1]
    exact A.sum_mem fun i _ => hm (he i).2
  rw [boundingRectangle, ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul]
  exact ((centered_segment (u := (1, 0)) ⟨one_mem _, zero_mem _⟩).smul hw).add
    ((centered_segment (u := (0, 1)) ⟨zero_mem _, one_mem _⟩).smul hh)

/-- An extreme point of a Minkowski sum decomposes into extreme points
of its summands. In particular every generator needed for the first
summand occurs as a difference of two algebraic vertices. -/
theorem cancel_right (P R : PlanarBody) (ht : AlgebraicHull ((P + R : PlanarBody) : Set Point))
    (hr : AlgebraicHull (R : Set Point)) : AlgebraicHull (P : Set Point) := by
  have hfinite := ht.finiteHull.finite_extremePoints
  obtain ⟨U, hU, htotal, hu⟩ := ht
  obtain ⟨V, hV, hrect, hv⟩ := hr
  let D := (P : Set Point) ∩ (U - V)
  have hd : D.Finite := (hU.sub hV).subset (Set.inter_subset_right)
  have hs : ((P + R : PlanarBody) : Set Point).extremePoints ℝ ⊆ D + (R : Set Point) := by
    intro x hx
    have hu' : x ∈ U := extremePoints_convexHull_subset (htotal ▸ hx)
    obtain ⟨hx', he⟩ := (P + R).convex.mem_extremePoints_iff_forall_add_sub.mp hx
    obtain ⟨p, hp, r, hr, rfl⟩ := hx'
    have hrv : r ∈ V := by
      apply extremePoints_convexHull_subset (𝕜 := ℝ)
      rw [← hrect]
      refine R.convex.mem_extremePoints_iff_forall_add_sub.mpr ⟨hr, fun y hy hz => ?_⟩
      apply he y
      · rw [add_assoc]
        exact ⟨p, hp, r + y, hy, rfl⟩
      · rw [add_sub_assoc]
        exact ⟨p, hp, r - y, hz, rfl⟩
    exact ⟨p, ⟨hp, p + r, hu', r, hrv, add_sub_cancel_right _ _⟩, r, hr, rfl⟩
  have hsub : convexHull ℝ D ⊆ (P : Set Point) :=
    convexHull_min Set.inter_subset_left P.convex
  have heq : (P : Set Point) + (R : Set Point) = convexHull ℝ D + (R : Set Point) := by
    refine Set.Subset.antisymm ?_ (Set.add_subset_add hsub Set.Subset.rfl)
    have h := closure_convexHull_extremePoints (P + R).isCompact (P + R).convex
    rw [(hfinite.isClosed_convexHull ℝ).closure_eq] at h
    change ((P + R : PlanarBody) : Set Point) ⊆ _
    rw [← h]
    exact convexHull_min (hs.trans (Set.add_subset_add (subset_convexHull ℝ D)
      Set.Subset.rfl)) ((convex_convexHull ℝ D).add R.convex)
  refine ⟨D, hd, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (P + R).nonempty
    change x ∈ (P : Set Point) + (R : Set Point) at hx
    rw [heq] at hx
    obtain ⟨y, hy, _⟩ := hx
    have hn : (convexHull ℝ D).Nonempty := ⟨y, hy⟩
    have hc := hd.isCompact_convexHull ℝ
    apply SupportGeometry.eq_of_support_eq P.isCompact P.nonempty P.convex hc hn
      (convex_convexHull ℝ D)
    intro l
    have h := congrArg (fun S : Set Point => SupportGeometry.support S l) heq
    rw [SupportGeometry.support_add P.isCompact P.nonempty R.isCompact R.nonempty,
      SupportGeometry.support_add hc hn R.isCompact R.nonempty] at h
    exact add_right_cancel h
  · rintro _ ⟨_, u, h₁, v, h₂, rfl⟩
    exact ⟨sub_mem (hu u h₁).1 (hv v h₂).1, sub_mem (hu u h₁).2 (hv v h₂).2⟩

/-- A polygon with algebraic directed edges admits a translate with
algebraic vertices. -/
theorem of_representation {P : PlanarBody} {e : ι → Point}
    (h : Represents P e) (he : ∀ i, AlgebraicPoint (e i)) :
    ∃ Q : PlanarBody, Represents Q e ∧ AlgebraicHull (Q : Set Point) := by
  obtain ⟨v, hv⟩ := h.triangleSum_eq_translate
  refine ⟨translateBody v P, h.translate _, cancel_right _ (boundingRectangle P) ?_
    (rectangle h he)⟩
  have ht := triangles he
  rwa [hv, translateBody, ← add_assoc] at ht

end AlgebraicHull

end Papers.HeineShephard.Planar

end

end
