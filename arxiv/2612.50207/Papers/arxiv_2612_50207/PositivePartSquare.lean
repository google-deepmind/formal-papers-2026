/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # The square of the positive part at the edge transition -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter
open scoped Topology

/-- At zero the difference quotient is the positive part itself and tends to zero. -/
theorem hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max y 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [id_eq, max_self] using
        ((continuous_id.max continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≠] 0) (𝓝 (max 0 0)))
    simp only [max_self, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul]
    apply h.congr'
    filter_upwards with t
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_right ht]
    · rw [max_eq_left ht.le, sq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · rw [max_eq_left hx.le]
    have h : HasDerivAt (fun y : ℝ ↦ y^2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_left hy.le]

/-- The squared positive part is continuously differentiable, including at the join. -/
theorem contDiff_posPart_sq : ContDiff ℝ 1 (fun x : ℝ ↦ (max x 0)^2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_posPart_sq x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ (max x 0)^2) = fun x ↦ 2 * max x 0 from
    funext fun x ↦ (hasDerivAt_posPart_sq x).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

end Papers.arxiv_2612_50207
