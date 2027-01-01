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

public import Papers.HeineShephard.Three.Intercepts
public import Papers.HeineShephard.Three.ProjectionMaps

/-!
# One body with three pairs of congruent coordinate projections

Put u = 1 − t. Over the eight vertices of the cut square in coordinates
12 put points at distance p on the corresponding axis of plane 34.
Adjoin their images under exchange of the two planes. In coordinates
13 and 24 we see a tilted rectangle, and in 14 and 23 a diamond. The
restriction p ≤ t ensures that no other vertex enlarges these shadows.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

private def vertices (u p : ℝ) : Set (Space 4) :=
  {![1, u, p, 0], ![1, -u, p, 0], ![-1, u, -p, 0], ![-1, -u, -p, 0],
    ![u, 1, 0, p], ![-u, 1, 0, p], ![u, -1, 0, -p], ![-u, -1, 0, -p],
    ![p, 0, 1, u], ![p, 0, 1, -u], ![-p, 0, -1, u], ![-p, 0, -1, -u],
    ![0, p, u, 1], ![0, p, -u, 1], ![0, -p, u, -1], ![0, -p, -u, -1]}

private def box (a b : ℝ) : Set Point := {(a, b), (a, -b), (-a, b), (-a, -b)}

private def shadow (t p : ℝ) (i j : Fin 4) : Set Point :=
  (fun x : Space 4 => (x i, x j)) '' vertices (1 - t) p

private theorem shadows (t p : ℝ) :
    shadow t p 0 1 = window t ∪ intercepts p ∧
    shadow t p 2 3 = window t ∪ intercepts p ∧
    shadow t p 0 2 = tiltedRectangle p ∪ intercepts (1 - t) ∧
    shadow t p 1 3 = tiltedRectangle p ∪ intercepts (1 - t) ∧
    shadow t p 0 3 = intercepts 1 ∪ (box (1 - t) p ∪ box p (1 - t)) ∧
    shadow t p 1 2 = intercepts 1 ∪ (box (1 - t) p ∪ box p (1 - t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [shadow, vertices, image_insert_eq, image_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z
    simp only [window, tiltedRectangle, intercepts, box, mem_union, mem_insert_iff,
      mem_singleton_iff, or_comm, or_left_comm, or_assoc, or_self, or_self_left]

private def model (t p : ℝ) : Body 4 where
  carrier := convexHull ℝ (vertices (1 - t) p)
  convex' := convex_convexHull _ _
  isCompact' := (show (vertices (1 - t) p).Finite by simp [vertices]).isCompact_convexHull ℝ
  nonempty' := convexHull_nonempty_iff.mpr (by simp [vertices])

private theorem projected_model (t p : ℝ) (i j : Fin 4) :
    projectionArea (model t p) i j = volume.real (convexHull ℝ (shadow t p i j)) := by
  let L : Space 4 →ₗ[ℝ] Point := (LinearMap.proj i).prod (LinearMap.proj j)
  exact congrArg volume.real (L.image_convexHull (vertices (1 - t) p))

private theorem redundant {S T : Set Point} (h : T ⊆ convexHull ℝ S) :
    convexHull ℝ (S ∪ T) = convexHull ℝ S :=
  Set.Subset.antisymm
    (convexHull_min (union_subset (subset_convexHull _ _) h) (convex_convexHull _ _))
    (convexHull_mono subset_union_left)

private theorem box_subset {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    box a b ⊆ convexHull ℝ (intercepts 1) := by
  simp only [box, insert_subset_iff, singleton_subset_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply in_diamond
    simpa only [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The normalized pair areas are 4 − 2t², 2(1 − p²) and 2. -/
theorem model_areas {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1) :
    Feasible (4 - 2 * t ^ 2) (2 * (1 - p ^ 2)) 2 2 (2 * (1 - p ^ 2)) (4 - 2 * t ^ 2) := by
  have hp' := hpt.trans ht
  have hu := sub_nonneg.mpr ht
  have hw := redundant (in_window t hp hp')
  have hr := redundant (in_rectangle hp hu (by linarith))
  have hd := redundant (union_subset (box_subset hu hp (by linarith))
    (box_subset hp hu (by linarith)))
  have ha : volume.real (convexHull ℝ (intercepts 1)) = 2 := by
    rw [show intercepts 1 = tiltedRectangle 0 by simp [intercepts, tiltedRectangle],
      tiltedRectangle_area (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨a, f, b, e, c, d⟩ := shadows t p
  refine ⟨model t p, ?_⟩
  simp only [HasAreas, projected_model, a, f, b, e, c, d, hw, hr, hd, ha,
    window_area (hp.trans hpt) ht, tiltedRectangle_area hp hp', and_self]

end Papers.HeineShephard.Planar.Coordinate

end
