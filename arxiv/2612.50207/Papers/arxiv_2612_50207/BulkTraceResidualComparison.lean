/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkDysonResidual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing the finite-sample and limiting bulk trace equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

/-- For nonnegative traces and t ≥ 1, each diagonal entry of F diag(u,v)
belongs to the unit interval. -/
theorem dysonTraceMatrix_diag_mul_mem_unitInterval {t u v : ℝ}
    (ht : 1 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (a : Fin 2) :
    dysonTraceMatrix t u v a a * (if a = 0 then u else v) ∈ Set.Icc (0 : ℝ) 1 := by
  have ht₀ := zero_le_one.trans ht
  have hsq : 0 ≤ t^2-1 := by nlinarith only [ht, sq_nonneg (t-1)]
  have hD : 0 < dysonDenom t u v := by unfold dysonDenom; positivity
  rw [dysonTraceMatrix_entries hD.ne']
  fin_cases a
  · change 0 ≤ ((t + (t^2-1)*v) / dysonDenom t u v) * u ∧
        ((t + (t^2-1)*v) / dysonDenom t u v) * u ≤ 1
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_one hD]
    unfold dysonDenom
    nlinarith only [mul_nonneg ht₀ hv]
  · change 0 ≤ ((t + (t^2-1)*u) / dysonDenom t u v) * v ∧
        ((t + (t^2-1)*u) / dysonDenom t u v) * v ≤ 1
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_one hD]
    unfold dysonDenom
    nlinarith only [mul_nonneg ht₀ hu]

/-- Replacing the dimension ratio of a view by its limit and the row-count
factor by one changes its equation by at most the sum of the two ratio errors. -/
theorem bulkTraceResidual_compare {p q m : ℕ} (n : ℕ)
    (Z : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (g k : ℝ) {x y t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) (a : Fin 2) :
    let u := bulkResolventTraces n Z x y t
    let s := if a = 0 then u.1 else u.2
    |bulkTraceResidual n Z x y t a - ((if a = 0 then g else k) -
      t*(if a = 0 then x else y)*s - dysonTraceMatrix t u.1 u.2 a a*s)| ≤
      |(if a = 0 then (p : ℝ) else (q : ℝ))/n - (if a = 0 then g else k)| +
      |(m : ℝ)/n-1| := by
  intro u s
  let F := dysonTraceMatrix t u.1 u.2
  let d := (if a = 0 then (p : ℝ) else (q : ℝ))/n
  let γ := if a = 0 then g else k
  let penalty := if a = 0 then x else y
  let c := F a a*s
  have h := (posDef_and_inverse_norm_of_lower_bound _
    (mul_pos (zero_lt_one.trans_le ht) (lt_min hx hy))
    (bulkShiftedPencil_lower_bound n Z (min_le_left x y) (min_le_right x y) ht)).1
  have hu : 0 ≤ u.1 :=
    div_nonneg ((h.inv.posSemidef.submatrix Sum.inl).trace_nonneg) (Nat.cast_nonneg n)
  have hv : 0 ≤ u.2 :=
    div_nonneg ((h.inv.posSemidef.submatrix Sum.inr).trace_nonneg) (Nat.cast_nonneg n)
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := dysonTraceMatrix_diag_mul_mem_unitInterval ht hu hv a
  have hdiag : (F * diagonal ![u.1,u.2]) a a = c := by
    rw [Matrix.mul_diagonal]
    fin_cases a <;> rfl
  change |(d - t*penalty*s - (m/n : ℝ) * (F * diagonal ![u.1,u.2]) a a) -
      (γ - t*penalty*s - c)| ≤ |d-γ| + |(m/n : ℝ)-1|
  rw [hdiag]
  calc
    _ = |(d-γ) + -(((m/n : ℝ)-1)*c)| := congrArg abs (by ring)
    _ ≤ |d-γ| + |-(((m/n : ℝ)-1)*c)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_mul, abs_of_nonneg hc.1]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hc.2)

end Papers.arxiv_2612_50207.SphericalDesign
