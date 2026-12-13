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

public import Papers.EulerEjections.Necessity
public import Mathlib.Tactic.Module

/-!
# Physical gap coordinates

Let u = q₂ - q₁ and w = q₃ - q₂. Put p = m₁m₂/M, q = m₂m₃/M,
s = m₁m₃/M, k = GM. The relative mass metric is
p|u|² + q|w|² + s|u+w|². At the Euler shape the two gaps are a e and b e.
-/
public section
noncomputable section
open scoped RealInnerProductSpace
namespace Papers.EulerEjections

/-- Normalized balanced gaps with positive kinetic weights and gravity scale. -/
structure Gaps where
  /-- Mass weight for the first adjacent pair. -/
  p : ℝ
  /-- Mass weight for the second adjacent pair. -/
  q : ℝ
  /-- Mass weight for the outer pair. -/
  s : ℝ
  /-- Product of the gravitational constant and total mass. -/
  k : ℝ
  /-- First adjacent gap at unit mass radius. -/
  a : ℝ
  /-- Second adjacent gap at unit mass radius. -/
  b : ℝ
  hp : 0 < p
  hq : 0 < q
  hs : 0 < s
  hk : 0 < k
  ha : 0 < a
  hb : 0 < b
  unit : p*a^2 + q*b^2 + s*(a+b)^2 = 1
  balance : (p*a+s*(a+b)) * (q/b^2 + s/(a+b)^2) =
            (q*b+s*(a+b)) * (p/a^2 + s/(a+b)^2)

namespace Gaps
variable (F : Gaps)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First mass dual coefficient of the central configuration. -/
@[expose] def A := F.p*F.a + F.s*(F.a+F.b)
/-- Second mass dual coefficient of the central configuration. -/
@[expose] def B := F.q*F.b + F.s*(F.a+F.b)
/-- Positive square root of the determinant of the gap metric. -/
@[expose] def d := Real.sqrt (F.p*F.q + F.s*(F.p+F.q))
/-- Transverse coefficient of the first gap. -/
@[expose] def l := -F.B/F.d
/-- Transverse coefficient of the second gap. -/
@[expose] def j := F.A/F.d

lemma dpos : 0 < F.d := by
  have := F.hp
  have := F.hq
  have := F.hs
  unfold d
  positivity

lemma dsq : F.d^2 = F.p*F.q + F.s*(F.p+F.q) := by
  have hp := F.hp
  have hq := F.hq
  have hs := F.hs
  exact Real.sq_sqrt (by positivity)

lemma normal : F.A*F.a + F.B*F.b = 1 := by
  unfold A B
  linarith only [F.unit]

lemma orth : F.p*F.a*F.l + F.q*F.b*F.j + F.s*(F.a+F.b)*(F.l+F.j) = 0 := by
  unfold l j A B
  ring

lemma transverse : F.p*F.l^2 + F.q*F.j^2 + F.s*(F.l+F.j)^2 = 1 := by
  have hp := F.dpos
  unfold l j
  field_simp
  rw [F.dsq]
  unfold A B
  linear_combination (F.p*F.q + F.s*(F.p+F.q)) * F.unit

/-- Three normalized interactions induced by the balanced gaps. -/
@[expose] def frame : Euler (Fin 3) where
  c := ![F.k*F.p/F.a, F.k*F.q/F.b, F.k*F.s/(F.a+F.b)]
  z := ![F.l/F.a, F.j/F.b, (F.l+F.j)/(F.a+F.b)]
  pos := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact div_pos (mul_pos F.hk F.hp) F.ha
    refine Fin.cases ?_ (fun k => ?_) j
    · exact div_pos (mul_pos F.hk F.hq) F.hb
    refine Fin.cases ?_ (fun t => Fin.elim0 t) k
    exact div_pos (mul_pos F.hk F.hs) (add_pos F.ha F.hb)
  central := by
    simp only [l, j, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, Finset.sum_const,
      Finset.card_singleton, one_smul]
    have H : F.A * (F.q/F.b^2 + F.s/(F.a+F.b)^2) =
      F.B * (F.p/F.a^2 + F.s/(F.a+F.b)^2) := F.balance
    simp only [div_eq_mul_inv, ← inv_pow] at H ⊢
    linear_combination F.k/F.d * H

/-- The two orthonormal coordinates x,y as functions of the gaps. -/
@[expose] def x (u w : E) := F.A • u + F.B • w
/-- Transverse coordinate in the orthonormal frame. -/
@[expose] def y (u w : E) := F.d • (F.a • w - F.b • u)
/-- First physical gap reconstructed from the frame. -/
@[expose] def u (x y : E) := F.a • x + F.l • y
/-- Second physical gap reconstructed from the frame. -/
@[expose] def w (x y : E) := F.b • x + F.j • y

lemma ux (r t : E) : F.u (F.x r t) (F.y r t) = r := by
  have h := F.dpos
  unfold u x y l
  match_scalars <;> field_simp <;> linarith only [F.normal]

lemma wx (r t : E) : F.w (F.x r t) (F.y r t) = t := by
  have h := F.dpos
  unfold w x y j
  match_scalars <;> field_simp <;> linarith only [F.normal]

lemma xu (r t : E) : F.x (F.u r t) (F.w r t) = r := by
  have h := F.dpos
  unfold u w x l j
  match_scalars <;> field_simp <;> linarith only [F.normal]

lemma yu (r t : E) : F.y (F.u r t) (F.w r t) = t := by
  have h := F.dpos
  unfold u w y l j
  match_scalars <;> field_simp <;> linarith only [F.normal]

lemma norm_linear (a b : ℝ) (x y : E) :
    ‖a • x + b • y‖^2 = a^2*‖x‖^2 + 2*a*b*⟪x,y⟫ + b^2*‖y‖^2 := by
  rw [sq_dist, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  ring

/-- Squared mass norm of the relative configuration. -/
@[expose] def metric (u w : E) := F.p*‖u‖^2 + F.q*‖w‖^2 + F.s*‖u+w‖^2
/-- Positive Newtonian force function in gap coordinates. -/
@[expose] def potential (u w : E) := F.k*F.p/‖u‖ + F.k*F.q/‖w‖ + F.k*F.s/‖u+w‖
/-- All three pair separations are positive. -/
@[expose] def regular (u w : E) : Prop := 0 < ‖u‖ ∧ 0 < ‖w‖ ∧ 0 < ‖u+w‖

lemma uw (r t : E) : F.u r t + F.w r t = (F.a+F.b) • r + (F.l+F.j) • t := by
  unfold u w
  module

lemma isometry (r t : E) : F.metric (F.u r t) (F.w r t) = ‖r‖^2 + ‖t‖^2 := by
  rw [metric, F.uw, u, w, norm_linear, norm_linear, norm_linear]
  linear_combination ‖r‖^2 * F.unit + 2*⟪r,t⟫ * F.orth + ‖t‖^2 * F.transverse

lemma separation {a : ℝ} (ha : 0 < a) (b : ℝ) (r t : E) :
    ‖a • r + b • t‖ = a * ‖r + (b/a) • t‖ := by
  rw [← Real.norm_of_nonneg ha.le, ← norm_smul, smul_add, smul_smul,
    Real.norm_of_nonneg ha.le, mul_div_cancel₀ _ ha.ne']

lemma potential_eq (r t : E) :
    F.potential (F.u r t) (F.w r t) = F.frame.V r t := by
  rw [potential, F.uw, u, w, separation F.ha, separation F.hb,
      separation (add_pos F.ha F.hb)]
  simp only [Euler.V, frame, Fin.sum_univ_succ]
  simp [div_eq_mul_inv]
  ring

lemma regular_iff (r t : E) : regular (F.u r t) (F.w r t) ↔ F.frame.Regular r t := by
  rw [regular, F.uw, u, w, separation F.ha, separation F.hb,
      separation (add_pos F.ha F.hb), mul_pos_iff_of_pos_left F.ha,
      mul_pos_iff_of_pos_left F.hb, mul_pos_iff_of_pos_left (add_pos F.ha F.hb)]
  simp [Euler.Regular, frame, Fin.forall_fin_succ]

end Gaps
end Papers.EulerEjections
