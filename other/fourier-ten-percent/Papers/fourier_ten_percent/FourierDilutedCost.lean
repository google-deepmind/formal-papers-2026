/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierDilutedDegree
public import Papers.fourier_ten_percent.FourierLogarithmicTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The coefficient cost of the common logarithmic degree is absorbed by the
entrywise Fourier error, uniformly over the target and exposure grids. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryBranch
open FourierRevelationRates Filter

theorem exp_cost_power_to_invLog {B C D : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, (m n : ℝ) ≤ D * Real.log (L n)) (e : ℕ) :
    ∀ᶠ n in atTop, B*C^(m n)*(n:ℝ)^(-(1:ℝ)/4) ≤ invLog e n := by
  let S := Real.log B + D*Real.log C + (e:ℝ)
  have hlog := Real.tendsto_log_atTop.comp log_grows
  have Hb : 0<B := zero_lt_one.trans_le hB
  have Hc : 0<C := zero_lt_one.trans_le hC
  have lb := Real.log_nonneg hB
  have lc := Real.log_nonneg hC
  filter_upwards [FourierLogarithmicTail.exp_loglog_sq_le_rpow S (by norm_num : (0:ℝ)<1/4),
    hlog.eventually_ge_atTop 1,log_grows.eventually_ge_atTop 1,hm,eventually_ge_atTop (1:ℕ)]
    with n expCap hL hn hdegree hN
  change 1≤Real.log (L n) at hL
  change Real.exp (S*(Real.log (L n))^2) ≤ (n:ℝ)^((1:ℝ)/4) at expCap
  have Npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have Lpos : 0<L n := zero_lt_one.trans_le hn
  let v := Real.log (L n)
  have v1 : 1≤v := hL
  have vs : v ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr v1) (show 0≤v by linarith)]
  have v2 : 1≤v^2 := v1.trans vs
  have ecost : Real.log B + (m n:ℝ)*Real.log C + (e:ℝ)*v ≤ S*v^2 := by
    dsimp only [S]
    have b := mul_le_mul_of_nonneg_left v2 lb
    have cm := mul_le_mul_of_nonneg_right hdegree lc
    change (m n:ℝ)*Real.log C ≤ D*v*Real.log C at cm
    have c := mul_le_mul_of_nonneg_left vs (mul_nonneg hD lc)
    have E := mul_le_mul_of_nonneg_left vs (Nat.cast_nonneg e : (0:ℝ)≤e)
    nlinarith
  have cost : B*C^(m n)*L n^e ≤ (n:ℝ)^((1:ℝ)/4) := by
    calc
      _ = Real.exp (Real.log B + (m n:ℝ)*Real.log C + (e:ℝ)*v) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log Hb,Real.exp_nat_mul,Real.exp_log Hc,
          Real.exp_nat_mul,Real.exp_log Lpos]
      _ ≤ Real.exp (S*v^2) := Real.exp_le_exp.mpr ecost
      _ ≤ _ := expCap
  unfold invLog
  apply (le_div_iff₀ (pow_pos Lpos _)).mpr
  rw [show -(1:ℝ)/4=-((1:ℝ)/4) by ring, Real.rpow_neg Npos.le]
  calc
    _ = (B*C^(m n)*L n^e)/(n:ℝ)^((1:ℝ)/4) := by ring
    _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos Npos _)).mpr cost

end FourierBinaryBranch

end

end Papers.fourier_ten_percent
