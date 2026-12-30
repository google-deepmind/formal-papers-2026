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

public import Papers.arxiv_2612_42617.EffectiveDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Growth at a polynomial crossover in proportional dimension -/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

/-- The count predicted at x = (B/n)^e is sublinear whenever e/a < 1.
This removes the finite-dimensional cap at that scale. -/
theorem polynomial_countScale_div_tendsto_zero {a B L e : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hsub : e * a⁻¹ < 1) :
    Tendsto (fun n : ℕ => (L / (B / n)^e)^a⁻¹ / n) atTop (𝓝 0) := by
  let K := (L/B^e)^a⁻¹
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hsub)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Tendsto.congr' _ (by simpa using h.const_mul K)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change K*(n:ℝ)^(e*a⁻¹-1) = _
  rw [Real.div_rpow hB.le hn'.le]
  rw [show L/(B^e/(n:ℝ)^e) = (L/B^e)*(n:ℝ)^e by rw [div_div_eq_mul_div]; ring]
  rw [Real.mul_rpow (by positivity : 0 ≤ L/B^e) (Real.rpow_nonneg hn'.le _), ← Real.rpow_mul hn'.le]
  dsimp only [K]
  rw [Real.rpow_sub_one hn'.ne']
  ring

/-- Positive multiples of a negative power give all three crossover limits in the paper. -/
theorem polynomial_scale_limits {t : ℕ → ℝ} {lo hi e : ℝ}
    (hlo : 0 < lo) (he : 0 < e)
    (hb : ∀ᶠ n : ℕ in atTop, lo * (n : ℝ) ^ (-e) ≤ t n ∧ t n ≤ hi * (n : ℝ) ^ (-e)) :
    (∀ᶠ n in atTop, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) := by
  have hpos : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    exact (mul_pos hlo (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') _)).trans_le hn.1
  have hdec := (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto t atTop (𝓝 0) := squeeze_zero' (hpos.mono fun _ h => h.le)
    (hb.mono fun _ h => h.2) (by simpa using hdec.const_mul hi)
  refine ⟨hpos, ht, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst : Tendsto (fun n : ℕ => Real.log lo/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero' _ _ (by simpa using (hlog.const_mul e).sub hconst)
  · filter_upwards [hpos, ht.eventually_le_const zero_lt_one] with n hn hsmall
    exact div_nonneg (Real.log_nonneg ((one_le_inv₀ hn).mpr hsmall)) (Nat.cast_nonneg _)
  · filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
    have hx := Real.log_le_log (mul_pos hlo (Real.rpow_pos_of_pos hnp _)) hn.1
    rw [Real.log_mul hlo.ne' (Real.rpow_pos_of_pos hnp _).ne', Real.log_rpow hnp] at hx
    rw [Real.log_inv]
    calc
      -Real.log (t n)/n ≤ (e*Real.log n-Real.log lo)/n :=
        div_le_div_of_nonneg_right (by linarith) hnp.le
      _ = _ := by ring

end Papers.arxiv_2612_42617
