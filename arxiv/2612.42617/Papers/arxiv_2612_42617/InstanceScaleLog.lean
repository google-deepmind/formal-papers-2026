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

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The logarithmic threshold for the instance perturbation scale -/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

/-- The threshold for comparing the logarithms of the perturbation and crossover scales. -/
noncomputable def instanceScaleLogThreshold (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) * (1 + Real.log t⁻¹))

/-- Subexponential growth of the inverse crossover scale implies that the threshold is
sublinear in the sample size. -/
theorem instanceScaleLogThreshold_div_tendsto_zero {t : ℕ → ℝ}
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => instanceScaleLogThreshold n (t n) / n) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ => (1 + Real.log ((t n)⁻¹)) / n) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using (tendsto_one_div_atTop_nhds_zero_nat.add hlog)
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsum
  rw [Real.sqrt_zero] at hroot
  apply hroot.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.sqrt ((1 + Real.log ((t n)⁻¹)) / n) = instanceScaleLogThreshold n (t n) / n
  calc _ = Real.sqrt (((n : ℝ) * (1 + Real.log ((t n)⁻¹))) / (n : ℝ)^2) := by
            congr 1
            field_simp [hn'.ne']
       _ = _ := by rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn'.le,
         instanceScaleLogThreshold]

/-- Whenever the inverse perturbation has logarithm above the threshold, the perturbation
is eventually bounded by any fixed positive power of the crossover scale. The sample-size
cutoff is uniform over all perturbations satisfying the comparison at that sample size. -/
theorem eventually_le_rpow_of_threshold_lt_log_inv {t : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0))
    {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n in atTop, ∀ c : ℝ, 0 < c → instanceScaleLogThreshold n (t n) < Real.log c⁻¹ →
      c ≤ (t n) ^ m := by
  have hsmall := hlog.eventually_lt_const (show 0 < 1 / m^2 by positivity)
  filter_upwards [ht, hlim.eventually_lt_const zero_lt_one, hsmall, eventually_gt_atTop 0]
      with n ht' ht₁ hratio hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ Real.log ((t n)⁻¹) := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos ht'.le ht₁.le)
  have hbound := (div_lt_div_iff₀ hn' (sq_pos_of_pos hm)).mp hratio
  have hthreshold : m * Real.log ((t n)⁻¹) ≤ instanceScaleLogThreshold n (t n) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_le_mul_of_nonneg_right hbound.le hnonneg, hn'.le]
  intro c hc hgate
  apply (Real.log_le_log_iff hc (Real.rpow_pos_of_pos ht' m)).mp
  have hcomp := hthreshold.trans hgate.le
  rw [Real.log_inv, Real.log_inv] at hcomp
  rw [Real.log_rpow ht']
  linarith

end Papers.arxiv_2612_42617
