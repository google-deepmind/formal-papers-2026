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
public import Papers.arxiv_2612_42617.ExponentialInstanceProfile

/-! # Inverting a critical iterated logarithm at logarithmic clean rates -/

@[expose] public section

open Filter Asymptotics
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

private theorem logReciprocal_nonneg {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    0 ≤ Real.log (1/c) := by
  rcases hc.eq_or_lt with h | h
  · simp [← h]
  · exact Real.log_nonneg ((one_le_div h).mpr hc₁)

private theorem criticalFactor_ge_one {c D : ℝ} (hD : Real.exp 1 ≤ D) (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    1 ≤ Real.log (D+Real.log (1/c)) := by
  have h := logReciprocal_nonneg hc hc₁
  have hp : 0 < D+Real.log (1/c) := add_pos_of_pos_of_nonneg ((Real.exp_pos _).trans_le hD) h
  exact (Real.le_log_iff_exp_le hp).mpr (by linarith)

/-- The critical double logarithm has the same inversion for any clean rate
between 1/n and log(n)/n. The offset D covers both conventions used in the paper. -/
theorem logLog_instance_precision (x : ℕ → ℝ) {D : ℝ} (hD : Real.exp 1 ≤ D)
    (hD' : D ≤ Real.exp 1 + 1)
    (hx : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ x n ∧ x n ≤ Real.log n / n)
    (c : ℕ → ℝ≥0) (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    (fun n => (c n:ℝ)^2 * Real.log (D+Real.log (1/(c n:ℝ)))) =O[atTop] x ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n : ℕ => Real.sqrt (x n/Real.log (Real.log n))) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have hln : ∀ᶠ n : ℕ in atTop, Real.exp 1+1 ≤ Real.log n := hlog.eventually_ge_atTop _
  have hll : ∀ᶠ n : ℕ in atTop, 2*Real.log 4 + 1 ≤ Real.log (Real.log n) :=
    hloglog.eventually_ge_atTop _
  have hDpos := (Real.exp_pos 1).trans_le hD
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  constructor
  · intro h
    obtain ⟨K,hK,hbound⟩ := h.exists_pos
    have hroot := Real.sqrt_pos.mpr hK
    have hrank := (exponential_rank_div_log_tendsto (C:=1) (K:=Real.sqrt K) (ν:=2) (η:=1)
      one_pos hroot).eventually_const_le (by norm_num : (1:ℝ)/4 < (2:ℝ)⁻¹/1)
    refine isBigO_iff.mpr ⟨Real.sqrt (2*K), ?_⟩
    filter_upwards [hx,hc,hln,hll,hbound.bound,hrank,eventually_gt_atTop (1:ℕ)]
      with n hxn hcn hlnn hlln hh hr hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hn₀ := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    have hll' : 0 < Real.log (Real.log n) := by linarith
    let y := x n
    let u := Real.log (D+Real.log (1/(c n:ℝ)))
    have hy : 0 < y := (one_div_pos.mpr hn₀).trans_le hxn.1
    have hu : 1 ≤ u := criticalFactor_ge_one hD (c n).val_nonneg hcn
    change ‖(c n:ℝ)^2*u‖ ≤ K*‖y‖ at hh
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans hu)),
      Real.norm_of_nonneg hy.le] at hh
    change ‖(c n:ℝ)‖ ≤ Real.sqrt (2*K)*‖Real.sqrt (y/Real.log (Real.log n))‖
    have hcnorm : ‖(c n:ℝ)‖ = (c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    rw [hcnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hcn₀ : 0 ≤ (c n:ℝ) := (c n).val_nonneg
    rcases hcn₀.eq_or_lt with hz | hcp
    · rw [← hz]; positivity
    have hbase : (c n:ℝ)^2 ≤ K*y := (le_mul_of_one_le_right (sq_nonneg _) hu).trans hh
    let z := Real.log (n:ℝ)/n
    have hz : 0 < z := div_pos hl hn₀
    have hcw : (c n:ℝ) ≤ Real.sqrt K * z^(2:ℝ)⁻¹ := by
      have h := Real.sqrt_le_sqrt (hbase.trans (mul_le_mul_of_nonneg_left hxn.2 hK.le))
      rw [Real.sqrt_sq hcn₀,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow z,one_div] at h
      exact h
    have hr' : Real.log n/4 ≤ Real.log (1/(Real.sqrt K*z^(2:ℝ)⁻¹)) := by
      change 1/4 ≤ Real.log (1/(Real.sqrt K*z^(2:ℝ)⁻¹))/1/Real.log n at hr
      rw [div_one, le_div_iff₀ hl] at hr
      linarith
    have hlc : Real.log n/4 ≤ Real.log (1/(c n:ℝ)) := hr'.trans <|
      Real.log_le_log (by positivity : 0 < 1/(Real.sqrt K*z^(2:ℝ)⁻¹))
        (one_div_le_one_div_of_le hcp hcw)
    have hlower : Real.log (Real.log n)/2 ≤ u := by
      have h := Real.log_le_log (show 0 < Real.log n/4 by positivity)
        (show Real.log n/4 ≤ D+Real.log (1/(c n:ℝ)) by linarith)
      rw [Real.log_div hl.ne' (by norm_num : (4:ℝ) ≠ 0)] at h
      dsimp [u]
      linarith
    apply (sq_le_sq₀ (c n).val_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*K),
      Real.sq_sqrt (div_nonneg hy.le hll'.le)]
    rw [← mul_div_assoc, le_div_iff₀ hll']
    have hulg := mul_le_mul_of_nonneg_left hlower (sq_nonneg (c n:ℝ))
    change (c n:ℝ)^2 * Real.log (Real.log n) ≤ 2*K*y
    linarith
  · intro h
    obtain ⟨K,hK,hbound⟩ := h.exists_pos
    let M := max (Real.exp 1+2) (2*K^2)
    refine isBigO_iff.mpr ⟨M,?_⟩
    filter_upwards [hx, hc, hln, hll, hbound.bound, eventually_gt_atTop
      (1:ℕ)] with n hxn hcn hlnn hlln hh hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hn₀ := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    have hll' : 0 < Real.log (Real.log n) := by linarith
    let y := x n
    let u := Real.log (D+Real.log (1/(c n:ℝ)))
    have hy : 0 ≤ y := (one_div_nonneg.mpr hn₀.le).trans hxn.1
    have hu : 0 ≤ u := zero_le_one.trans (criticalFactor_ge_one hD (c n).val_nonneg hcn)
    change ‖(c n:ℝ)^2*u‖ ≤ M*‖y‖
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hu),Real.norm_of_nonneg hy]
    by_cases hsmall : (c n:ℝ) ≤ 1/n
    · have ht : 1/(n:ℝ) ≤ y := hxn.1
      have hlinear : (c n:ℝ)^2*u ≤ (Real.exp 1+2)*(c n:ℝ) := by
        apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log
          (add_pos_of_pos_of_nonneg hDpos (logReciprocal_nonneg (c n).val_nonneg hcn))
            (add_le_add_left hD' _)) (sq_nonneg _))
        simpa [exponentialInstanceNoiseProfile] using
          (exponentialInstanceNoiseProfile_bounds (ν:=2) (by norm_num) (c n).val_nonneg hcn).2
      exact hlinear.trans
        (mul_le_mul (le_max_left ..) (hsmall.trans ht) (c n).val_nonneg
          (show 0 ≤ M from (by positivity : (0:ℝ) ≤ Real.exp 1+2).trans (le_max_left ..)))
    have hcp := (one_div_pos.mpr hn₀).trans (lt_of_not_ge hsmall)
    have hcinv : 1/(c n:ℝ) ≤ n := by
      rw [one_div_le hcp hn₀]
      exact le_of_not_ge hsmall
    have hlc := Real.log_le_log (one_div_pos.mpr hcp) hcinv
    have hupp : u ≤ 2*Real.log (Real.log n) := by
      have h := Real.log_le_log (show 0 < D+Real.log (1/(c n:ℝ)) by
        exact add_pos_of_pos_of_nonneg hDpos (logReciprocal_nonneg (c n).val_nonneg hcn)) (show _ ≤
          2*Real.log n by linarith)
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hl.ne'] at h
      have h24 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 4)
      dsimp [u]
      linarith
    change ‖(c n:ℝ)‖ ≤ K*‖Real.sqrt (y/Real.log (Real.log n))‖ at hh
    have hcnorm : ‖(c n:ℝ)‖ = (c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    rw [hcnorm,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
    have hs := pow_le_pow_left₀ (c n).val_nonneg hh 2
    rw [mul_pow,Real.sq_sqrt (div_nonneg hy hll'.le),← mul_div_assoc,le_div_iff₀ hll'] at hs
    calc (c n:ℝ)^2*u ≤ (c n:ℝ)^2*(2*Real.log (Real.log n)) :=
           mul_le_mul_of_nonneg_left hupp (sq_nonneg _)
         _ = 2*((c n:ℝ)^2 * Real.log (Real.log n)) := by ring
         _ ≤ 2*(K^2*y) := mul_le_mul_of_nonneg_left hs (by norm_num)
         _ = (2*K^2)*y := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hy

end Papers.arxiv_2612_42617
