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

public import Papers.EulerEjections.Orbit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-! # Explicit zero-energy rays and the equal-outer-mass specialization -/
public section
noncomputable section
open Set
namespace Papers.EulerEjections

/-- Unit-time radius at zero energy. -/
@[expose] def scale (U : ℝ) := (9*U/2) ^ (1/3 : ℝ)
/-- Explicit zero-energy expansion law. -/
@[expose] def radius (U t : ℝ) := scale U * t ^ (2/3 : ℝ)
/-- Radial speed of the zero-energy expansion at positive times. -/
@[expose] def speed (U t : ℝ) := 2 * radius U t / (3*t)

lemma scale_pos {U : ℝ} (hu : 0 < U) : 0 < scale U := by
  unfold scale
  positivity

lemma radius_cube {U t : ℝ} (hu : 0 < U) (ht : 0 < t) :
    radius U t ^ 3 = 9*U/2 * t^2 := by
  unfold radius scale
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast ht.le]
  norm_num

@[simp] lemma radius_zero (U : ℝ) : radius U 0 = 0 := by
  simp [radius, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

lemma parabolic {U T : ℝ} (hu : 0 < U) (ht : 0 < T) :
    Ray U 0 T (radius U) (speed U) := by
  have rp (t : ℝ) (hp : 0 < t) : 0 < radius U t :=
    mul_pos (scale_pos hu) (Real.rpow_pos_of_pos hp _)
  refine ⟨ht, ?_, fun t h => rp t h.1, fun t h => ?_, fun t h => ?_, fun t h => ?_⟩
  · exact (continuous_const.mul (continuous_id.rpow_const
      (fun _ => Or.inr (by norm_num : 0 ≤ (2/3:ℝ))))).continuousOn
  · exact div_nonneg (mul_nonneg (by norm_num) (rp t h.1).le)
      (mul_nonneg (by norm_num) h.1.le)
  · have hder := (Real.hasDerivAt_rpow_const (p := (2/3:ℝ)) (Or.inl h.1.ne')).const_mul
      (scale U)
    rw [Real.rpow_sub_one h.1.ne'] at hder
    convert! hder using 1
    unfold speed radius
    ring
  · have hr := rp t h.1
    have ht' := h.1
    simp only [speed, mul_zero, zero_add]
    field_simp
    linarith only [radius_cube hu h.1]

namespace Euler

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem parabolic_minimizes (D : Euler ι) (hg : D.Good) {e : E} (he : ‖e‖ = 1)
    {T : ℝ} (ht : 0 < T) :
    D.Minimizes 0 T (axis (radius D.U) (speed D.U) e) :=
  D.minimizes hg le_rfl he (parabolic D.U_pos ht)

/-- Equal outer masses 1, inner mass m, with g = √2 G. -/
@[expose] def symmetric (m g : ℝ) (hm : 0 < m) (hg : 0 < g) : Euler (Fin 3) where
  c := ![g*m, g*m, g/2]
  z := ![Real.sqrt ((m+2)/m), -Real.sqrt ((m+2)/m), 0]
  pos := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mul_pos hg hm
    refine Fin.cases ?_ (fun k => ?_) j
    · exact mul_pos hg hm
    refine Fin.cases ?_ (fun l => Fin.elim0 l) k
    exact div_pos hg (by norm_num)
  central := by simp [Fin.sum_univ_succ]

variable {m g : ℝ} (hm : 0 < m) (hg : 0 < g)

lemma symmetric_U : (symmetric m g hm hg).U = 2*g*(m + 1/4) := by
  simp [U, symmetric, Fin.sum_univ_succ]
  ring

lemma symmetric_L : (symmetric m g hm hg).L = 2*g*(m + 2) := by
  simp [L, symmetric, Fin.sum_univ_succ, Real.sq_sqrt (by positivity : 0 ≤ (m+2)/m)]
  field_simp
  ring

lemma symmetric_threshold : (symmetric m g hm hg).Good ↔ 55/4 ≤ m := by
  rw [Good, symmetric_L, symmetric_U]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hg
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hg.le]

end Euler
end Papers.EulerEjections
