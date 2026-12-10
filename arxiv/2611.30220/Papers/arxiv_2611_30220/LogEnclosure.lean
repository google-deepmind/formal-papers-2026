/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rational enclosures of the logarithm used in Appendix F.2. -/
public section
noncomputable section
open Finset Set Real
namespace Papers.arxiv_2611_30220.LogEnclosure

/-- Half the remainder of the logarithm series, with the denominator 2N+1
that is used in the paper's numerical certificates. -/
theorem half_log_error {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    let s := ∑ i ∈ range N, z ^ (2*i+1) / (2*i+1 : ℝ)
    0 ≤ 1/2 * log ((1+z)/(1-z)) - s ∧
      1/2 * log ((1+z)/(1-z)) - s ≤ z^(2*N+1)/((2*N+1 : ℝ)*(1-z^2)) := by
  dsimp only
  refine ⟨sub_nonneg.mpr (sum_range_le_log_div hz hz1 N), ?_⟩
  let C : ℝ := (2*N+1 : ℝ)*(1-z^2)
  let F (x : ℝ) := x^(2*N+1)/C -
    (1/2 * log ((1+x)/(1-x)) - ∑ i ∈ range N, x^(2*i+1)/(2*i+1 : ℝ))
  have hzsq : 0 < 1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz1) (by linarith : 0 < 1+z)]
  have hD (x : ℝ) (hx : x ∈ Icc 0 z) :
      HasDerivAt F (x^(2*N)/(1-z^2) - (x^2)^N/(1-x^2)) x := by
    have hp := (hasDerivAt_pow (2*N+1) x).div_const C
    have h := hp.sub (hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range N
      (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hz1))
    apply h.congr_deriv
    dsimp [C]
    push_cast
    field_simp
  have hm : MonotoneOn F (Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hD x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [sub_nonneg, ← pow_mul]
    exact div_le_div_of_nonneg_left (pow_nonneg hx'.1 _) hzsq
      (sub_le_sub_left (pow_le_pow_left₀ hx'.1 hx'.2 2) _)
  have h := hm (show 0 ∈ Icc 0 z from ⟨le_rfl,hz⟩) ⟨hz,le_rfl⟩ hz
  simpa [F, C, sub_nonneg] using h

/-- The two-sided enclosure applies in particular to rational y in [1,2],
including the endpoint used to enclose log 2. -/
theorem rational_log_enclosure {y : ℝ} (hy : 1 ≤ y) (N : ℕ) :
    let z := (y-1)/(y+1)
    let s := ∑ i ∈ range N, z^(2*i+1)/(2*i+1 : ℝ)
    0 ≤ log y - 2*s ∧ log y - 2*s ≤ 2*z^(2*N+1)/((2*N+1 : ℝ)*(1-z^2)) := by
  dsimp only
  let z := (y-1)/(y+1)
  have hp : 0 < y+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hy) hp.le
  have h1 : z < 1 := (div_lt_one hp).mpr (by linarith)
  have hfrac : (1+z)/(1-z) = y := by
    apply (div_eq_iff (sub_pos.mpr h1).ne').mpr
    dsimp [z]
    field_simp
    ring
  have h := half_log_error h0 h1 N
  dsimp only at h
  rw [hfrac] at h
  change 0 ≤ log y - 2*_ ∧ log y - 2*_ ≤ 2*z^(2*N+1)/_
  rw [mul_div_assoc]
  constructor <;> linarith [h.1,h.2]

end Papers.arxiv_2611_30220.LogEnclosure
