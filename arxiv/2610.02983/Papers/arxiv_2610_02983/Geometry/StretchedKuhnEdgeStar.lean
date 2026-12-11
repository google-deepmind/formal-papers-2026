module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.KuhnCellVolume
public import Papers.arxiv_2610_02983.Spatial.StretchedKuhnProducts
public import Papers.arxiv_2610_02983.Spatial.KuhnNodalGradient

/-! Physical simplex volumes in a rectangular cell with arbitrary side lengths, and the
Kuhn simplices incident to an edge of a stretched tensor grid. -/
public noncomputable section

open MeasureTheory Finset
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem coordinatePermutation_jacobian (p : Equiv.Perm (Fin d)) :
    affineJacobian (coordinatePermutation p) = 1 := by
  classical
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hm : LinearMap.toMatrix e e (coordinatePermutation p).toLinearMap =
      (1 : Matrix (Fin d) (Fin d) ℝ).submatrix p.symm (Equiv.refl _) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (coordinatePermutation p (EuclideanSpace.basisFun (Fin d) ℝ j)) i = _
    simp [coordinatePermutation_apply, EuclideanSpace.basisFun_apply, Matrix.one_apply,
      eq_comm]
  rw [affineJacobian, ← LinearMap.det_toMatrix e, hm, Matrix.abs_det_submatrix_equiv_equiv]
  simp

private theorem kuhn_simplex_volume_reference (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (z : Fin d → ℤ) (p : Equiv.Perm (Fin d)) :
    volume.real (simplicialCell (cartesianKuhnSimplex o δ hδ z p).points) =
      (∏ j, δ j) * volume.real (simplicialCell (kuhnReferenceSimplex d).points) := by
  let A := (coordinatePermutation p).trans (coordinateDilation δ hδ)
  let b : SpatialCoordinates d := WithLp.toLp 2 (fun j => o j + (z j : ℝ) * δ j)
  have h := integral_comp_affineChange A b (simplicialCell (kuhnReferenceSimplex d).points)
    (fun _ => (1 : ℝ))
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at h
  have hJ : affineJacobian A = ∏ j, δ j := by
    change |LinearMap.det ((coordinateDilation δ hδ).toLinearMap.comp
      (coordinatePermutation p).toLinearMap)| = _
    rw [LinearMap.det_comp, abs_mul]
    change affineJacobian (coordinateDilation δ hδ) * affineJacobian (coordinatePermutation p) = _
    rw [coordinatePermutation_jacobian, coordinateDilation_jacobian, mul_one]
  rw [← affineSimplex_cell] at h
  change volume.real (simplicialCell (affineSimplex (kuhnReferenceSimplex d) A b).points) = _
  rw [h, hJ, ← mul_assoc, mul_inv_cancel₀ (prod_pos fun j _ ↦ hδ j).ne', one_mul]

/-- Every individual permutation simplex has its box volume divided by the number
of permutations, even when the box has unequal side lengths and arbitrary origin. -/
theorem cartesianKuhnSimplex_volume (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (z : Fin d → ℤ) (p : Equiv.Perm (Fin d)) :
    volume.real (simplicialCell (cartesianKuhnSimplex o δ hδ z p).points) =
      (∏ j, δ j) / Fintype.card (Equiv.Perm (Fin d)) := by
  have h := cartesianKuhnSimplex_sum_permutation_volume o δ hδ
  simp_rw [kuhn_simplex_volume_reference] at h
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  rw [kuhn_simplex_volume_reference]
  exact (eq_div_iff (by exact_mod_cast
    (Fintype.card_pos (α := Equiv.Perm (Fin d))).ne')).mpr ((mul_comm _ _).trans h)

namespace StretchedCartesian

/-- A longitudinal edge together with the side lengths of its complete transverse star. -/
structure EdgeStar (d : ℕ) where
  /-- The initial endpoint of the longitudinal edge in physical coordinates. -/
  base : SpatialCoordinates d
  /-- The coordinate direction parallel to the longitudinal edge. -/
  axis : Fin d
  /-- The distance between the endpoints in the longitudinal coordinate. -/
  length : ℝ
  length_pos : 0 < length
  /-- The side length on the negative side of the edge in each transverse coordinate. -/
  left : Fin d → ℝ
  /-- The side length on the positive side of the edge in each transverse coordinate. -/
  right : Fin d → ℝ
  left_pos : ∀ j ≠ axis, 0 < left j
  right_pos : ∀ j ≠ axis, 0 < right j

namespace EdgeStar

variable (s : EdgeStar d)

/-- Side lengths of the incident box for the given ordering of axis steps. -/
@[expose] def width (p : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  if j = s.axis then s.length else if p j < p s.axis then s.left j else s.right j

private theorem width_axis (p : Equiv.Perm (Fin d)) : s.width p s.axis = s.length := by
  simp [width]

theorem width_pos (p : Equiv.Perm (Fin d)) (j : Fin d) : 0 < s.width p j := by
  unfold width
  split_ifs with h _
  · exact s.length_pos
  · exact s.left_pos j h
  · exact s.right_pos j h

/-- The lower corner of the box, expressed relative to the base point of the edge. -/
@[expose] def origin (p : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  if p j < p s.axis then s.base j - s.left j else s.base j

/-- The physical simplex with these sides and with the direction of each step given by rank. -/
@[expose] def simplex (p : Equiv.Perm (Fin d)) : Affine.Simplex ℝ (SpatialCoordinates d) d :=
  cartesianKuhnSimplex (s.origin p) (s.width p) (s.width_pos p) 0 p.symm

theorem base_vertex (p : Equiv.Perm (Fin d)) :
    (s.simplex p).points (p s.axis).castSucc = s.base := by
  apply PiLp.ext
  intro j
  rw [simplex, cartesianKuhnSimplex_points]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add, Equiv.symm_symm, Fin.val_castSucc]
  by_cases hj : j = s.axis
  · subst j
    simp [origin, width]
  · by_cases h : p j < p s.axis <;> simp [origin, width, hj, h]

theorem tip_vertex (p : Equiv.Perm (Fin d)) :
    (s.simplex p).points (p s.axis).succ =
      s.base + s.length • EuclideanSpace.basisFun (Fin d) ℝ s.axis := by
  have h := cartesianKuhnSimplex_points_step (s.origin p) (s.width p) (s.width_pos p) 0
    p.symm (p s.axis)
  change (s.simplex p).points (p s.axis).succ - (s.simplex p).points (p s.axis).castSucc = _ at h
  rw [s.base_vertex, p.symm_apply_apply] at h
  simpa only [width_axis, add_comm] using sub_eq_iff_eq_add.mp h

theorem volume (p : Equiv.Perm (Fin d)) :
    MeasureTheory.volume.real (simplicialCell (s.simplex p).points) =
      s.length * (∏ j ∈ univ.erase s.axis, if p j < p s.axis then s.left j else s.right j) /
        Fintype.card (Equiv.Perm (Fin d)) := by
  rw [simplex, cartesianKuhnSimplex_volume, ← mul_prod_erase univ (s.width p) (mem_univ s.axis)]
  rw [width_axis]
  congr 2
  apply prod_congr rfl
  intro j hj
  simp only [width, ite_eq_right (mem_erase.mp hj).1]

/-- The actual directional derivative on the simplex is the edge difference quotient. -/
theorem derivative (p : Equiv.Perm (Fin d)) (f : SpatialCoordinates d → ℝ)
    (x : SpatialCoordinates d) :
    fderiv ℝ (simplexNodalInterpolant (s.simplex p) (f ∘ (s.simplex p).points)) x
        (EuclideanSpace.basisFun (Fin d) ℝ s.axis) =
      (f (s.base + s.length • EuclideanSpace.basisFun (Fin d) ℝ s.axis) - f s.base) /
        s.length := by
  have h := cartesianKuhnNodalDerivative_basis (s.origin p) (s.width p) (s.width_pos p) 0 p.symm
    (f ∘ (s.simplex p).points) x (p s.axis)
  change fderiv ℝ (simplexNodalInterpolant (s.simplex p) _) x _ = _ at h
  simpa only [p.symm_apply_apply, Function.comp_apply, s.base_vertex, s.tip_vertex,
    width_axis] using h


/-- Actual integrals of the two longitudinal derivatives over the incident simplices
give the combinatorial Kuhn coefficient times the two unscaled edge differences. -/
theorem integrated_edge_pairing (f g : SpatialCoordinates d → ℝ) :
    (∑ p : Equiv.Perm (Fin d), ∫ x in simplicialCell (s.simplex p).points,
      (fderiv ℝ (simplexNodalInterpolant (s.simplex p) (f ∘ (s.simplex p).points)) x
        (EuclideanSpace.basisFun (Fin d) ℝ s.axis)) *
      (fderiv ℝ (simplexNodalInterpolant (s.simplex p) (g ∘ (s.simplex p).points)) x
        (EuclideanSpace.basisFun (Fin d) ℝ s.axis))) =
      kuhnEdgeCoefficient s.axis s.left s.right s.length *
        (f (s.base + s.length • EuclideanSpace.basisFun (Fin d) ℝ s.axis) - f s.base) *
        (g (s.base + s.length • EuclideanSpace.basisFun (Fin d) ℝ s.axis) - g s.base) := by
  classical
  let P (p : Equiv.Perm (Fin d)) := ∏ j ∈ univ.erase s.axis,
    if p j < p s.axis then s.left j else s.right j
  let n : ℝ := Fintype.card (Equiv.Perm (Fin d))
  let Δ (u : SpatialCoordinates d → ℝ) :=
    u (s.base + s.length • EuclideanSpace.basisFun (Fin d) ℝ s.axis) - u s.base
  simp_rw [s.derivative]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, s.volume]
  change (∑ p, (s.length * P p / n) * ((Δ f / s.length) * (Δ g / s.length))) =
    ((∑ p, P p) / n / s.length) * Δ f * Δ g
  calc
    _ = ∑ p, P p * (Δ f * Δ g / n / s.length) := by
      apply sum_congr rfl
      intro p _
      field_simp [s.length_pos.ne']
    _ = _ := by rw [← sum_mul]; ring

end EdgeStar
end StretchedCartesian
end Papers.arxiv_2610_02983
