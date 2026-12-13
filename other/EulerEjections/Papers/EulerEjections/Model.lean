/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The Newtonian potential in an Euler frame

The first Jacobi column is the normalized Euler configuration. For pair i write
the relative displacement as aᵢ x + bᵢ y. Divide out aᵢ ≠ 0 and put
cᵢ = G mⱼ mₖ / |aᵢ| and zᵢ = bᵢ / aᵢ. Centrality is the vanishing mixed moment.
No restriction on competitors is made by this choice of coordinates.
-/
public section
noncomputable section
open scoped RealInnerProductSpace
namespace Papers.EulerEjections

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive inverse-distance interactions satisfying transverse balance. -/
structure Euler (ι : Type*) [Fintype ι] where
  /-- Interaction weights. -/
  c : ι → ℝ
  /-- Signed transverse slopes. -/
  z : ι → ℝ
  pos : ∀ i, 0 < c i
  central : ∑ i, c i * z i = 0

/-- Tangent as a function of the *squared* separation. -/
lemma inverse_tangent {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    3 / (2*r) - x^2 / (2*r^3) ≤ 1 / x := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (x - r)) (show 0 ≤ x + 2*r by positivity)]

lemma inverse_tangent_strict {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hne : x ≠ r) :
    3 / (2*r) - x^2 / (2*r^3) < 1 / x := by
  field_simp
  nlinarith only [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (show 0 < x + 2*r by positivity)]

lemma sq_dist (x y : E) (z : ℝ) :
    ‖x + z • y‖^2 = ‖x‖^2 + 2*z*⟪x,y⟫ + z^2*‖y‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma kinetic_square (x v : E) (a : ℝ) :
    a * ⟪x,v⟫ ≤ ‖v‖^2/2 + a^2*‖x‖^2/2 := by
  have H := sq_nonneg ‖a • x - v‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at H
  linarith

namespace Euler

variable (D : Euler ι)
/-- Potential at unit radius on the reference ray. -/
@[expose] def U := ∑ i, D.c i
/-- Weighted second moment of the transverse slopes. -/
@[expose] def L := ∑ i, D.c i * D.z i ^ 2
/-- Positive potential in orthonormal coordinates. -/
@[expose] def V (x y : E) := ∑ i, D.c i / ‖x + D.z i • y‖
/-- Each normalized separation is positive. -/
@[expose] def Regular (x y : E) : Prop := ∀ i, 0 < ‖x + D.z i • y‖
/-- Spectral inequality for free-time minimality. -/
@[expose] def Good : Prop := 8 * D.L ≤ 9 * D.U

lemma U_pos [Nonempty ι] : 0 < D.U := Finset.sum_pos (fun i _ ↦ D.pos i) Finset.univ_nonempty

lemma V_axis (x : E) : D.V x 0 = D.U / ‖x‖ := by
  simp [V, U, Finset.sum_div]

lemma moment (x y : E) :
    ∑ i, D.c i * ‖x + D.z i • y‖^2 = D.U*‖x‖^2 + D.L*‖y‖^2 := by
  calc
    _ = ∑ i, (D.c i*‖x‖^2 + (D.c i*D.z i)*(2*⟪x,y⟫)
        + (D.c i*D.z i^2)*‖y‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sq_dist]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, D.central, zero_mul, add_zero, ← Finset.sum_mul]; rfl

lemma support {x y : E} {r : ℝ} (hr : 0 < r) (hxy : D.Regular x y) :
    3*D.U/(2*r) - (D.U*‖x‖^2 + D.L*‖y‖^2)/(2*r^3) ≤ D.V x y := by
  rw [← D.moment x y, U, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have H := mul_le_mul_of_nonneg_left (inverse_tangent (hxy i) hr) (D.pos i).le
  simp only [div_eq_mul_inv] at H ⊢
  linarith only [H]

/-- Weighted squared radius and squared length of its half-gradient. -/
@[expose] def size (x y : E) := ‖x‖^2 + (3/4 : ℝ)*‖y‖^2
/-- Squared norm of the weighted position used in the gradient estimate. -/
@[expose] def dual (x y : E) := ‖x‖^2 + (3/4 : ℝ)^2*‖y‖^2

omit [InnerProductSpace ℝ E] in
lemma size_nonneg (x y : E) : 0 ≤ size x y := by unfold size; positivity

lemma support_weighted [Nonempty ι] (hg : D.Good) {x y : E} {r : ℝ}
    (hr : 0 < r) (hxy : D.Regular x y) (hs : size x y ≤ r ^ 2) :
    D.U * dual x y / r^3 ≤ D.V x y := by
  refine le_trans ?_ (D.support hr hxy)
  unfold Good at hg
  unfold size at hs
  unfold dual
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs D.U_pos.le,
    mul_le_mul_of_nonneg_right hg (sq_nonneg ‖y‖)]

/-- The differential inequality for the smoothed action bound. -/
lemma calibrate [Nonempty ι] (hg : D.Good) {x y : E} (v w : E) {r h a : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hxy : D.Regular x y) (hs : size x y ≤ r ^ 2)
    (ha : a ^ 2 = 2 * h / r ^ 2 + 2 * D.U / r ^ 3) :
    a * (⟪x,v⟫ + (3/4)*⟪y,w⟫) ≤ (‖v‖^2 + ‖w‖^2)/2 + D.V x y + h := by
  have hd : dual x y ≤ r^2 := by
    unfold size at hs
    unfold dual
    linarith [sq_nonneg ‖y‖]
  have hb : a^2 * dual x y / 2 ≤ h + D.V x y := by
    have hz : h * dual x y / r^2 ≤ h := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hd hh
    rw [ha]
    simp only [div_eq_mul_inv] at hz ⊢
    have Hsup := D.support_weighted hg hr hxy hs
    simp only [div_eq_mul_inv] at Hsup
    linarith only [hz, Hsup]
  unfold dual at hb
  linarith only [hb, kinetic_square x v a, kinetic_square y w (a*(3/4))]
end Euler
end Papers.EulerEjections
