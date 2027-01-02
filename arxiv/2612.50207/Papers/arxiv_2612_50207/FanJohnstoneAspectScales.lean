/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Changing dimensions in the stochastic domination estimate -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- A strict increase in the exponent absorbs a bounded positive dimension ratio. -/
private theorem eventually_aspect_rpow_le {lo hi s t : ℝ} (hlo : 0 < lo) (hst : s < t) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < n → (p : ℝ)/n ∈ Icc lo hi →
      (p : ℝ)^s ≤ (n : ℝ)^t := by
  let C := max (lo^s) (hi^s)
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hst)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop C)] with n hnC
  intro p hn hratio
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let d := (p:ℝ)/n
  have hd : 0 < d := hlo.trans_le hratio.1
  have hdC : d^s ≤ C := by
    by_cases hs : 0 ≤ s
    · exact (Real.rpow_le_rpow hd.le hratio.2 hs).trans (le_max_right ..)
    · exact (Real.rpow_le_rpow_of_nonpos hlo hratio.1 (le_of_not_ge hs)).trans (le_max_left ..)
  have hid : d*(n:ℝ) = p := div_mul_cancel₀ _ hn'.ne'
  calc
    (p:ℝ)^s = d^s * (n:ℝ)^s := by rw [← Real.mul_rpow hd.le hn'.le,hid]
    _ ≤ (n:ℝ)^(t-s)*(n:ℝ)^s :=
      mul_le_mul_of_nonneg_right (hdC.trans hnC) (Real.rpow_nonneg hn'.le s)
    _ = _ := by rw [← Real.rpow_add hn', sub_add_cancel]

/-- Transfer the minimum width, deviation threshold and tail probability in
Fan–Johnstone's feature dimension to the original observation count. -/
theorem fanJohnstone_aspect_scales {lo hi a ε D : ℝ} (hlo : 0<lo) (ha : 0<a)
    (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), 0<n → 0<p → (p:ℝ)/n ∈ Icc lo hi →
      (p:ℝ)^(-1+a/2) ≤ (n:ℝ)^(-1+a) ∧
      (p:ℝ)^(ε/2)/p ≤ (n:ℝ)^ε/n ∧ (p:ℝ)^(-(2*D)) ≤ (n:ℝ)^(-D) := by
  filter_upwards [eventually_aspect_rpow_le (hi := hi) hlo (show -1+a/2 < -1+a by linarith),
    eventually_aspect_rpow_le (hi := hi) hlo (show ε/2-1 < ε-1 by linarith),
    eventually_aspect_rpow_le (hi := hi) hlo (show -(2*D) < -D by linarith)] with n h₁ h₂ h₃
  intro p hn hp hratio
  refine ⟨h₁ p hn hratio, ?_, h₃ p hn hratio⟩
  simpa only [Real.rpow_sub (Nat.cast_pos.mpr hp), Real.rpow_sub (Nat.cast_pos.mpr hn),
    Real.rpow_one] using h₂ p hn hratio

end Papers.arxiv_2612_50207
