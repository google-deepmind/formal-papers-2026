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

public import Papers.HeineShephard.Four.CornerSupport

/-!
# The support computation in Figure 2

The four nonaxial edges have absolute slopes 3, 3/2, 2/3 and 1/3.
The change of slope through one occurs at (6, 6).
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

namespace FigureTwo

/-- The six vertices of Figure 2, using its labelled lengths. -/
def vertices : Set Plane := {(0, 0), (9, 0), (8, 3), (6, 6), (3, 8), (0, 9)}

/-- Counterclockwise edges of the hexagon, beginning on the horizontal axis. -/
def edges : Fin 6 → Plane := ![(9, 0), (-1, 3), (-2, 3), (-3, 2), (-3, 1), (0, -9)]

private def extreme (x y : ℝ) :=
  max 0 (max (9 * x) (max (8 * x + 3 * y) (max (6 * x + 6 * y)
    (max (3 * x + 8 * y) (9 * y)))))

private theorem polygon_support (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (convexHull ℝ vertices) l = extreme (l (1, 0)) (l (0, 1)) := by
  let M := extreme (l (1, 0)) (l (0, 1))
  have hs : ∀ x ∈ vertices, l x ≤ M := by
    have he (x y : ℝ) : l (x, y) = x * l (1, 0) + y * l (0, 1) := functional_coordinates l _
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      rw [he]
      simp only [zero_mul, zero_add, add_zero, M, extreme]
      grind only [max_def]
  have hc : Convex ℝ {x | l x ≤ M} := convex_halfSpace_le l.toLinearMap.isLinear M
  have hf : vertices.Finite := by simp [vertices]
  have hn : (convexHull ℝ vertices).Nonempty :=
    ⟨(0, 0), subset_convexHull ℝ _ (by simp [vertices])⟩
  have hu : vertices ⊆ {x | l x ≤ M} := fun x hx => hs x hx
  have hle : SupportGeometry.support (convexHull ℝ vertices) l ≤ M :=
    SupportGeometry.support_le hn l (convexHull_min hu hc)
  refine le_antisymm hle ?_
  have ht (x : Plane) (hx : x ∈ vertices) :=
    SupportGeometry.le_support (hf.isCompact_convexHull ℝ) l (subset_convexHull ℝ vertices hx)
  have he (x y : ℝ) (hz : (x, y) ∈ vertices) :
      x * l (1, 0) + y * l (0, 1) ≤ SupportGeometry.support (convexHull ℝ vertices) l :=
    (functional_coordinates l (x, y)).symm.trans_le (ht _ hz)
  simp only [extreme, max_le_iff]
  refine ⟨?_, ?_, he 8 3 (by simp [vertices]), he 6 6 (by simp [vertices]),
    he 3 8 (by simp [vertices]), ?_⟩
  · simpa using he 0 0 (by simp [vertices])
  · simpa using he 9 0 (by simp [vertices])
  · simpa using he 0 9 (by simp [vertices])

private theorem maximum_formula (x y : ℝ) :
    9 * max x 0 + 9 * max y 0 -
      (min (max x 0) (max (3 * y) 0) +
       min (max (2 * x) 0) (max (3 * y) 0) +
       min (max (3 * x) 0) (max (2 * y) 0) +
       min (max (3 * x) 0) (max y 0)) = extreme x y := by
  unfold extreme
  grind only [max_def, min_def]

private theorem figure_support (ha : Represents A edges)
    (hW : width A = 9) (hH : height A = 9)
    (hl : SupportGeometry.support (A : Set Plane) (normal (0, -1)) = 0)
    (hb : SupportGeometry.support (A : Set Plane) (normal (1, 0)) = 0)
    (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (A : Set Plane) l = extreme (l (1, 0)) (l (0, 1)) := by
  let x := l (1, 0)
  let y := l (0, 1)
  have he := supportLoss_eq ha (edgeOfFunctional l)
  rw [supportLoss, normal_edgeOfFunctional] at he
  have ha₁ := support_axisX_sum A
  have ha₂ := support_axisY_sum A
  rw [hl, hW, add_zero] at ha₁
  rw [hb, hH, zero_add] at ha₂
  have hx : SupportGeometry.support (A : Set Plane) (normal (0, x)) = 9 * max x 0 := by
    have h := support_normal_signed_smul A x (0, 1)
    rw [show x • ((0, 1) : Plane) = (0, x) by ext <;> simp,
      show -((0, 1) : Plane) = (0, -1) by ext <;> simp, ha₁, hl] at h
    linarith
  have hy : SupportGeometry.support (A : Set Plane) (normal (-y, 0)) = 9 * max y 0 := by
    have h := support_normal_signed_smul A y (-1, 0)
    rw [show y • ((-1, 0) : Plane) = (-y, 0) by ext <;> simp,
      show -((-1, 0) : Plane) = (1, 0) by ext <;> simp, ha₂, hb] at h
    linarith
  change SupportGeometry.support (A : Set Plane) (normal (0, x)) +
    SupportGeometry.support (A : Set Plane) (normal (-y, 0)) -
      SupportGeometry.support (A : Set Plane) l = ∑ i, pairKernel (edges i) (-y, x) at he
  rw [hx, hy] at he
  norm_num [edges, Fin.sum_univ_succ, pairKernel, orientation, min_eq_left, min_eq_right] at he
  linarith only [he, maximum_formula x y]

/-- The drawing has the stated vertices and oriented edges. -/
theorem polygon : ∃ A : ConvexBody Plane, (A : Set Plane) = convexHull ℝ vertices ∧
    Represents A edges := by
  obtain ⟨B, hB, hw, hh⟩ := exists_body_of_balanced_edges edges (w := 9) (h := 9)
    (by norm_num [edges, Fin.sum_univ_succ]) (by norm_num [edges, Fin.sum_univ_succ])
    (by norm_num [edges, Fin.sum_univ_succ]) (by norm_num [edges, Fin.sum_univ_succ])
  let p := (SupportGeometry.support (B : Set Plane) (normal (0, -1)),
    SupportGeometry.support (B : Set Plane) (normal (1, 0)))
  let A := translateBody p B
  have ha := hB.translate p
  have hx : width A = 9 := (width_translate B p).trans hw
  have hy : height A = 9 := (height_translate B p).trans hh
  have hl : SupportGeometry.support (A : Set Plane) (normal (0, -1)) = 0 := by
    rw [show A = _ from rfl, support_translateBody]
    simp [p]
  have hb : SupportGeometry.support (A : Set Plane) (normal (1, 0)) = 0 := by
    rw [show A = _ from rfl, support_translateBody]
    simp [p]
  refine ⟨A, ?_, ha⟩
  have hf : vertices.Finite := by simp [vertices]
  have hn : (convexHull ℝ vertices).Nonempty :=
    ⟨(0, 0), subset_convexHull ℝ _ (by simp [vertices])⟩
  apply SupportGeometry.eq_of_support_eq A.isCompact A.nonempty A.convex
    (hf.isCompact_convexHull ℝ) hn (convex_convexHull ℝ _)
  exact fun l => (figure_support ha hx hy hl hb l).trans (polygon_support l).symm

/-- The four jumps, including the convention at each endpoint. -/
theorem profile {r : ℝ} (hr : 0 < r) :
    cornerProfile edges 1 0 r = (if r ≤ 3 then 1 else 0) +
      (if r ≤ 3 / 2 then 2 else 0) + (if r ≤ 2 / 3 then 3 else 0) +
      (if r ≤ 1 / 3 then 3 else 0) := by
  norm_num [cornerProfile, profileAtom, edges, edgeProfile, signIndex, Fin.sum_univ_succ, hr]
  grind

/-- The loss at (1,1) and the two shaded areas in Figure 2. -/
theorem shaded_areas (ha : Represents A edges) :
    supportLoss A (-1, 1) = 3 + 3 ∧
      (∫ r in Set.Ioc (0 : ℝ) 1, cornerProfile edges 1 0 r) = 3 + 3 ∧
      |(edges 1).1| + |(edges 2).1| = 3 ∧ |(edges 3).2| + |(edges 4).2| = 3 := by
  have h : supportLoss A (-1, 1) = 3 + 3 := by
    rw [supportLoss_eq ha]
    norm_num [edges, Fin.sum_univ_succ, pairKernel_eq_min]
  refine ⟨h, ?_, by norm_num [edges], by norm_num [edges]⟩
  rw [supportLoss_profile ha] at h
  norm_num [signIndex] at h ⊢
  exact h

end FigureTwo

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
