/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.ExponentialScale

/-! # Gaussian spectral ranks at the clean crossover -/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

theorem gaussianDecay_sqrtLog_div_nat_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log n)/n) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun n => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    _ exponential_log_div_nat_tendsto
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hn)) (Nat.cast_nonneg _)

/-- The logarithm of the reciprocal trial threshold has slope 1/ν on
the log(n) scale, including the square root in the trial threshold. -/
theorem gaussianDecay_logThreshold_div_log_tendsto {C K ν η : ℝ} (hC : 0 < C) (hK : 0 < K) :
    Tendsto (fun n : ℕ => (Real.log (C/(K*(Real.sqrt (Real.log n)/n)^ν⁻¹))/η)/Real.log n)
      atTop (𝓝 (ν⁻¹/η)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hconst : Tendsto (fun n : ℕ => Real.log (C/K)/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop
      1 0 1 one_ne_zero).comp hlog
  have h := (hconst.add (((tendsto_const_nhds (x :=
    (1:ℝ))).sub (hloglog.div_const 2)).const_mul ν⁻¹)).div_const η
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hln := Real.log_pos hn'
  have hs := Real.sqrt_pos.mpr hln
  have hx := Real.rpow_pos_of_pos (div_pos hs hn₀) ν⁻¹
  change (Real.log (C/K)/Real.log n + ν⁻¹*(1-(Real.log (Real.log n)/Real.log n)/2))/η = _
  rw [Real.log_div hC.ne' hK.ne', Real.log_div hC.ne' (mul_pos hK hx).ne',
    Real.log_mul hK.ne' hx.ne', Real.log_rpow (div_pos hs hn₀),
      Real.log_div hs.ne' hn₀.ne', Real.log_sqrt hln.le]
  field_simp
  ring

/-- The real counting radius divided by √log n has a positive limiting constant
at each fixed multiple of the clean crossover. -/
theorem gaussianDecay_rank_div_sqrtLog_tendsto {C K ν η : ℝ} (hC : 0 < C) (hK : 0 < K) :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (C/(K*(Real.sqrt (Real.log n)/n)^ν⁻¹))/η) /
        Real.sqrt (Real.log n)) atTop (𝓝 (Real.sqrt (ν⁻¹/η))) := by
  simpa only [Real.sqrt_div' _ (Real.log_natCast_nonneg _)] using
    (gaussianDecay_logThreshold_div_log_tendsto (ν:=ν) (η:=η) hC hK).sqrt

theorem gaussianDecay_rank_fits_eventually {p : ℕ → ℕ} {C K ν η φlo : ℝ}
    (hC : 0 < C) (hK : 0 < K) (_hν : 0 < ν) (_hη : 0 < η) (hφ : 0 < φlo)
    (hdim : ∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ) / n) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (Real.log (C/(K*(Real.sqrt (Real.log n)/n)^ν⁻¹))/η) ≤ p n := by
  have hprod := (gaussianDecay_rank_div_sqrtLog_tendsto (ν:=ν)
    (η:=η) hC hK).mul gaussianDecay_sqrtLog_div_nat_tendsto
  have hlim : Tendsto (fun n : ℕ => (Real.sqrt (Real.log (C/(K*(Real.sqrt
    (Real.log n)/n)^ν⁻¹))/η))/n) atTop (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using hprod)
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hl := Real.sqrt_pos.mpr (Real.log_pos hn')
    change (_/Real.sqrt (Real.log n))*(Real.sqrt (Real.log n)/n) = _
    field_simp
  filter_upwards [hdim, hlim.eventually_le_const hφ, eventually_gt_atTop (0:ℕ)] with n hdim' hc hn
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mp (hc.trans hdim')

/-- A sequence in the crossover band satisfies all three limits used by
the matching theorem, including the logarithm of its reciprocal. -/
theorem gaussianDecay_scale_limits {t : ℕ → ℝ} {lo hi ν : ℝ} (hν : 0 < ν) (hlo : 0 < lo)
    (hb : ∀ᶠ n : ℕ in atTop, lo * (Real.sqrt (Real.log n) / n) ^ ν⁻¹ ≤ t n ∧ t n ≤
      hi * (Real.sqrt (Real.log n) / n) ^ ν⁻¹) :
    (∀ᶠ n in atTop, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) := by
  have hpos : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [hb, eventually_gt_atTop (1:ℕ)] with n hn hn'
    have hn'' : (1:ℝ) < n := by exact_mod_cast hn'
    exact (mul_pos hlo (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr (Real.log_pos hn''))
      (zero_lt_one.trans hn'')) _)).trans_le hn.1
  have hx := gaussianDecay_sqrtLog_div_nat_tendsto.rpow_const_nhds_zero (inv_pos.mpr hν)
  have ht := squeeze_zero' (hpos.mono fun _ h => h.le) (hb.mono fun _ h => h.2)
    (by simpa using hx.const_mul hi)
  refine ⟨hpos, ht, ?_⟩
  have hprod := (gaussianDecay_logThreshold_div_log_tendsto (ν:=ν)
    (η:=1) zero_lt_one hlo).mul exponential_log_div_nat_tendsto
  apply squeeze_zero' _ _ (by simpa using hprod)
  · filter_upwards [hpos, ht.eventually_le_const zero_lt_one] with n h hn
    exact div_nonneg (Real.log_nonneg ((one_le_inv₀ h).mpr hn)) (Nat.cast_nonneg _)
  · filter_upwards [hb, eventually_gt_atTop (1:ℕ)] with n hn hn'
    have hn'' : (1:ℝ) < n := by exact_mod_cast hn'
    have hln := Real.log_pos hn''
    have hxl := mul_pos hlo (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hln)
      (zero_lt_one.trans hn'')) ν⁻¹)
    rw [show ((Real.sqrt (Real.log n)/n)^ν⁻¹)⁻¹*lo⁻¹ =
      (lo*(Real.sqrt (Real.log n)/n)^ν⁻¹)⁻¹ from (mul_inv_rev ..).symm]
    rw [div_mul_div_cancel₀ hln.ne']
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Real.log_le_log (inv_pos.mpr (hxl.trans_le hn.1)) (inv_anti₀ hxl hn.1)

end Papers.arxiv_2612_42617
