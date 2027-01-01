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

public import Papers.arxiv_2612_42617.GaussianDecayCrossover
public import Papers.arxiv_2612_42617.PolynomialStructured

/-! # The structured learning functional under Gaussian spectral decay -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- For Gaussian-decay spectra the structured term alone retains order √log(n)/n
for every measurement variance up to one. The same test threshold works for
all these variances and all spectra in the envelope. -/
theorem gaussianDecay_structuredRate_eventually {η L U R ν : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σsq) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ → ℕ} {φ : ℝ}, 0 < φ →
      (∀ᶠ n : ℕ in atTop, φ ≤ (p n:ℝ)/n) →
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (Fin (p n) → ℝ), S.Nonempty →
        (∀ d ∈ S, HasGaussianDecaySpectrum d η L U) → ∀ c : ℝ≥0, (c:ℝ) ≤ 1 →
        l*(Real.sqrt (Real.log n)/n) ≤ classStructuredRate n S c σsq ν R ∧
        classStructuredRate n S c σsq ν R ≤ u*(Real.sqrt (Real.log n)/n) := by
  let v := Real.sqrt ((ν+1)⁻¹/η)/4
  let J := ((σsq:ℝ)*(4*Real.sqrt (ν⁻¹/η))/R^2)^ν⁻¹
  let l := min (R^2/2) ((σsq:ℝ)*v)
  have hv : 0 < v := by dsimp [v]; positivity
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hJ : 0 < J := by dsimp [J]; positivity
  have hl : 0 < l := lt_min (by positivity) (mul_pos hσ' hv)
  refine ⟨l,R^2*(2*J)^ν,hl,by positivity,?_⟩
  intro p φ hφ hdim
  have hν' : 0 < ν+1 := by positivity
  have hcounts := gaussianDecay_classCount_at_scale hη hL hU zero_lt_one hν' hφ hdim
  have hcross := gaussianDecay_crossover_eventually (R:=R) (ν:=ν)
    (σ:=(σsq:ℝ)) hη hL hU hR hν hσ' hφ hdim
  have hsmall := gaussianDecay_sqrtLog_div_nat_tendsto.rpow_const_nhds_zero (inv_pos.mpr hν')
  filter_upwards [hcounts,hcross,hsmall.eventually_le_const zero_lt_one,eventually_gt_atTop (1:ℕ)]
    with n hcnt hband hs₁ hn
  intro S hne hs c hc
  obtain ⟨d,hd⟩ := hne
  let w := Real.sqrt (Real.log n)/n
  let s := w^(ν+1)⁻¹
  let t := cleanCrossoverScale n S R ν σsq
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hw : 0 < w := div_pos (Real.sqrt_pos.mpr (Real.log_pos hn')) hn₀
  have ht := hband S ⟨d,hd⟩ hs
  have ht₀ : 0 < t := (show 0 <
    ((σsq:ℝ)*(Real.sqrt (ν⁻¹/η)/4)/R^2)^ν⁻¹*w^ν⁻¹ by positivity).trans_le ht.1
  have hs₀ : 0 < s := Real.rpow_pos_of_pos hw _
  have hcs : s+(c:ℝ) ≤ 2 := by change s ≤ 1 at hs₁; linarith only [hs₁,hc]
  have hpow : s^(ν+1) = w := Real.rpow_inv_rpow hw.le hν'.ne'
  have hcount := (hcnt {d} (Set.singleton_nonempty d)
    (fun e he => (Set.mem_singleton_iff.mp he).symm ▸ hs d hd)).1
  have hsn : v*Real.sqrt (Real.log n) ≤ eigenvalueCountAt d s := by
    simpa only [v,s,w,one_mul,classEigenvalueCount,Set.image_singleton,csSup_singleton] using hcount
  constructor
  · apply le_trans _ (structuredRateAt_le_classStructuredRate hd c σsq ν R hs₀)
    change l*w ≤ min (R^2*s^(ν+1)/(s+c)) ((σsq:ℝ)*eigenvalueCountAt d s/n)
    rw [hpow]
    apply le_min
    · calc l*w ≤ (R^2/2)*w := mul_le_mul_of_nonneg_right (min_le_left ..) hw.le
           _ = (R^2*w)/2 := by ring
           _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
             (add_pos_of_pos_of_nonneg hs₀ c.val_nonneg) hcs
    · calc l*w ≤ ((σsq:ℝ)*v)*w := mul_le_mul_of_nonneg_right (min_le_right ..) hw.le
           _ = (σsq:ℝ)*(v*Real.sqrt (Real.log n))/n := by dsimp [w]; ring
           _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsn σsq.val_nonneg) hn₀.le
  · have h := (structuredRate_crossover_bounds c σsq ⟨d,hd⟩ hν.le hσ ht₀ rfl).1
    calc _ ≤ R^2*(2*t)^ν := h
         _ ≤ R^2*((2*J)*w^ν⁻¹)^ν := by
           apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
           apply Real.rpow_le_rpow (by positivity) _ hν.le
           rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht.2 (by norm_num)
         _ = _ := by
           rw [Real.mul_rpow (by positivity : 0 ≤ 2*J) (Real.rpow_nonneg hw.le _),
             Real.rpow_inv_rpow hw.le hν.ne',← mul_assoc]

end Papers.arxiv_2612_42617
