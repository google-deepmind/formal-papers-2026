/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncationBandwidth
import Mathlib.Tactic

/-! # Bandwidth conditions in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Asymptotics
open scoped Topology

/-- The quartic condition implies a polynomial lower bound on the bandwidth. -/
theorem quarticEdgeBandwidth_lower {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n)
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(1/4):ℝ) ≤ η n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpos, hquartic.eventually_ge_atTop 1, hlog.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n hη hq hl hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hl
  have hmul : 1 ≤ (n:ℝ)*(η n)^4 := hl.trans (by simpa only [one_mul] using (le_div_iff₀ hl').mp hq)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hη.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
  norm_num only [Nat.cast_ofNat, show (-(1/4):ℝ)*4 = -1 by norm_num, Real.rpow_neg_one]
  simpa only [one_div] using (div_le_iff₀' hn').mpr hmul

private theorem ratio_tendsto_zero {η : ℕ → ℝ} {r : ℝ} (hr : r < -(1/4))
    (hpos : ∀ᶠ n in atTop, 0 < η n) (hlo : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(1/4):ℝ) ≤ η n) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)^r / η n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (n:ℝ)^(r - (-(1/4):ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [hpos] with n hη using div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hη.le
  · filter_upwards [hlo, eventually_gt_atTop (0:ℕ)] with n hη hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_sub hn']
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn'.le _) (Real.rpow_pos_of_pos hn' _) hη

/-- The quartic condition supplies all four bandwidth bounds with a=1/2 and ε=1/8. -/
theorem quarticEdgeBandwidth {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n)
    (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)^(-(2/3):ℝ) / η n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n:ℝ)^(1/8-1:ℝ) / η n) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+1/2:ℝ) ≤ η n) ∧
    (fun n : ℕ ↦ Real.log (1/η n)) =O[atTop] (fun n : ℕ ↦ Real.log (n:ℝ)) := by
  have hlo := quarticEdgeBandwidth_lower hpos hquartic
  have cert : EdgeTruncationBandwidth η (1/8) := ⟨by norm_num, hpos, hzero,
    ratio_tendsto_zero (by norm_num) hpos hlo, ratio_tendsto_zero (by norm_num) hpos hlo⟩
  refine ⟨cert.confinement, cert.remainder, ?_, cert.scale_and_log.2⟩
  filter_upwards [hlo, eventually_ge_atTop (1:ℕ)] with n hη hn
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)).trans hη

/-- The quartic condition gives the bandwidth hypotheses for direct edge truncation. -/
theorem EdgeTruncationBandwidth.of_quartic {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n)
    (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    EdgeTruncationBandwidth η (1/8) := by
  obtain ⟨hc, hr, _, _⟩ := quarticEdgeBandwidth hpos hzero hquartic
  exact ⟨by norm_num, hpos, hzero, hc, hr⟩

end Papers.arxiv_2612_50207
