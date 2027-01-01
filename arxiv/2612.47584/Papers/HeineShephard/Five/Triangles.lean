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
public import Papers.HeineShephard.Five.Grid

/-!
# The oriented triangles of Figure 3

Transport the support formula for the unit triangle by the matrix of
two outgoing sides. Positive determinant fixes the outward orientation.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarEdges PlanarExtrusion PlanarMixedForm PolytopeGeometry
open BodySupport Set MeasureTheory

/-- A triangle with a specified vertex and two outgoing edge vectors. -/
def triangle (a e f : Plane) : ConvexBody Plane :=
  translateBody a (mapBody (frameMap e f).toContinuousLinearMap unitTriangle)

theorem triangle_finite (a e f : Plane) : IsFiniteHull (triangle a e f : Set Plane) :=
  (IsFiniteHull.singleton a).add (unitTriangle_finiteHull.linear_image (frameMap e f))

theorem triangle_support (a e f : Plane) (u : Plane →L[ℝ] ℝ) :
    support (triangle a e f) u = u a + max 0 (max (u e) (u f)) := by
  have he : rightTriangle 1 1 = unitTriangle := by
    apply ConvexBody.ext
    rw [rightTriangle, coe_mapBody]
    simp
  have hh := rightTriangle_support 1 1 (u.comp (frameMap e f).toContinuousLinearMap)
  rw [he, one_mul, one_mul] at hh
  have ha : support (pointBody a) u = u a := by simp [support]
  rw [triangle, translateBody, support_add, ha]
  congr 1
  change OAI.Paper092.SupportGeometry.support
    (mapBody (frameMap e f).toContinuousLinearMap unitTriangle : Set Plane) u = _
  rw [support_mapBody, hh]
  change max 0 (max (u ((1 : ℝ) • e + (0 : ℝ) • f)) (u ((0 : ℝ) • e + (1 : ℝ) • f))) = _
  simp

/-- Each positively oriented boundary edge contributes the support value
at its outward normal of length equal to the edge length. -/
theorem triangle_mixed (A : ConvexBody Plane) (a e f : Plane) (hd : 0 < determinant e f) :
    2 * mixedArea volume A (triangle a e f) =
      support A (normal (-f)) + support A (normal e) + support A (normal (f - e)) := by
  let T := ((frameMap e f).equivOfDetNeZero
    (by rw [frameMap_det]; exact hd.ne')).toContinuousLinearEquiv
  let P := mapBody T.symm.toContinuousLinearMap A
  have hp : mapBody T.toContinuousLinearMap P = A := by
    apply ConvexBody.ext
    simp only [P, coe_mapBody, image_image, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Set.image_id']
  have ht (z : Plane) :
      determinant e f * OAI.Paper092.SupportGeometry.support (P : Set Plane) (normal z) =
        support A (normal (frameMap e f z)) := by
    change _ = OAI.Paper092.SupportGeometry.support (A : Set Plane) _
    unfold P
    rw [support_mapBody, ← support_smul_functional _ _ hd.le]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := T.surjective x
    change determinant e f * normal z (T.symm (T y)) = _
    rw [T.symm_apply_apply]
    change determinant e f * normal z y = normal (frameMap e f z) (frameMap e f y)
    simp only [normal_apply, frameMap, determinant, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hm := mixedArea_mapBody T.toContinuousLinearMap P unitTriangle
  rw [hp] at hm
  change mixedArea volume A (mapBody (frameMap e f).toContinuousLinearMap unitTriangle) =
    |LinearMap.det (frameMap e f)| * mixedArea volume P unitTriangle at hm
  rw [triangle, mixedArea_translate_right, hm, frameMap_det, abs_of_pos hd, mul_left_comm,
    unitTriangle_mixedArea, mul_add, mul_add, ht, ht, ht]
  simp [frameMap, sub_eq_add_neg, add_comm]

/-- First triangle, with third vertex (h, −1). -/
def T₀ (h : ℝ) : ConvexBody Plane := triangle (h, -2) (0, 1) (-2 * h, 4)

/-- Second triangle, with third vertex (0, 1). -/
def T₁ (h : ℝ) : ConvexBody Plane := triangle (h, -2) (-h, 3) (-2 * h, 4)

/-- The horizontal normal p in the paper. -/
def p : Plane →L[ℝ] ℝ := normal (0, 1)

/-- The other boundary normal q in the paper. -/
def q (h : ℝ) : Plane →L[ℝ] ℝ := normal (-h, 1)

@[simp] theorem p_apply (x : Plane) : p x = x.1 := by simp [p]
@[simp] theorem q_apply (h : ℝ) (x : Plane) : q h x = x.1 + h * x.2 := by simp [q]

theorem mixed_T₀ {h : ℝ} (hh : 0 < h) (A : ConvexBody Plane) :
    2 * mixedArea volume A (T₀ h) = support A (-((2 : ℝ) • (p + q h))) +
      support A p + support A (p + (2 : ℝ) • q h) := by
  rw [T₀, triangle_mixed _ _ _ _ (by simp [determinant]; linarith)]
  congr 3
  all_goals
    apply ContinuousLinearMap.ext
    intro x
    simp
    ring

theorem mixed_T₁ {h : ℝ} (hh : 0 < h) (A : ConvexBody Plane) :
    2 * mixedArea volume A (T₁ h) = support A (-((2 : ℝ) • (p + q h))) +
      support A ((2 : ℝ) • p + q h) + support A (q h) := by
  rw [T₁, triangle_mixed _ _ _ _ (by simp [determinant]; linarith)]
  congr 3
  all_goals first
    | (apply ContinuousLinearMap.ext; intro x; simp; ring)
    | (ext <;> simp <;> ring)

end Papers.HeineShephard.Comparison.Sharp

end
