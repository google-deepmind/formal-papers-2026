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

public import Papers.fourier_ten_percent.FourierScalarSparseAssembly
public import Papers.fourier_ten_percent.FourierRevelationRates
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fully specified logarithmic budget for the actual finite upper-edge
theorem, including the cost of every old test and both grid copies. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarBudgetSchedule
open FourierRevelationRates FourierScalarSparseAssembly Filter Finset
open scoped Topology

/-- The logarithmic scales in dimension n satisfy the two budget inequalities. -/
@[expose] def Valid (n : ℕ) := 1 ≤ L n ∧ invLog 16 n*(L n)^2 + invLog 5 n ≤ (invLog 2 n/8)^2

theorem valid_eventually : ∀ᶠ n : ℕ in atTop, Valid n :=
  (log_grows.eventually_ge_atTop 1).and paving_parameters

/-- The complete finite budget at dimension n, with C the compact exterior pivot bound. -/
@[expose] def budget (n : ℕ) (hn : Valid n) (C : ℝ) (hC : 0 ≤ C) : Budget where
  theta := invLog 16 n
  leverage := 2*invLog 80 n
  frameBound := 2
  coeffBound := C
  drift := invLog 18 n
  capture := invLog 16 n
  entry := invLog 20 n
  operator := L n
  pavingTolerance := invLog 2 n
  colEnergy := invLog 14 n
  rowEnergy := invLog 5 n
  order := momentOrder n
  hOrder := Nat.mul_pos (by decide : 0 < 2) (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hn.1))
  hTheta := by unfold invLog; positivity
  hTheta' := (div_le_one (pow_pos (lt_of_lt_of_le zero_lt_one hn.1) _)).mpr (one_le_pow₀ hn.1)
  hLeverage := by unfold invLog; positivity
  hFrame := by norm_num
  hCoeff := hC
  hDrift := one_div_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one hn.1) _)
  hCapture := one_div_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one hn.1) _)
  hOperator := zero_le_one.trans hn.1
  hPave := one_div_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one hn.1) _)
  hCol := one_div_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one hn.1) _)
  hRow := one_div_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one hn.1) _)
  threshold := hn.2

/-- No upper estimate is lost in identifying the finite concentration expression
with the two matrix tails and four coefficient paving tests. -/
theorem error_eq (n : ℕ) (hn : Valid n) (C : ℝ) (hC : 0 ≤ C) :
    (budget n hn C hC).error n =
      momentBound n ((2*C)^2*(2*invLog 80 n)*2) (invLog 18 n) +
      momentBound n (4*(2*invLog 80 n)*2) (invLog 16 n) + 4*pavingBound n := rfl

theorem fresh_rate (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : Valid n, (budget n hn C hC).error n ≤ 6*(n:ℝ)^(-A) := by
  filter_upwards [window_rates A C hA,paving_rate A hA] with n win pav hn
  rw [error_eq]
  linarith [win.1,win.2]

/-- For any uniform old-test constant, all losses including the unrevealed sites
and the true doubled grid total at most n to the requested negative power. -/
theorem total_rate (A C C₀ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : Valid n) (old : Fin (batchCount A n) → ℝ),
      (∀ j, old j ≤ C₀*(n:ℝ)^(-(A+2))) →
      (n:ℝ)*(1-(budget n hn C hC).theta)^(batchCount A n) +
        ∑ j : Fin (batchCount A n) × Bool, (old j.1+(budget n hn C hC).error n) ≤ (n:ℝ)^(-A) := by
  filter_upwards [fresh_rate C (A+2) hC (by linarith),batchCount_le A hA,missing_rate A,
    tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually_ge_atTop (1+2*(C₀+6)),
    eventually_ge_atTop (1:ℕ)] with n fresh count missing big n₁ hn old oldCap
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let r := (n:ℝ)^(-(A+2))
  have hr : 0 ≤ r := Real.rpow_nonneg npos.le _
  have hsum : (∑ j : Fin (batchCount A n) × Bool, (old j.1+(budget n hn C hC).error n)) ≤
      ((batchCount A n:ℝ)*2) * ((C₀+6)*r) := by
    calc
      _ ≤ ∑ _ : Fin (batchCount A n) × Bool, (C₀+6)*r := by
        apply sum_le_sum
        intro j _
        linarith only [show old j.1 ≤ C₀*r from oldCap j.1,
          show (budget n hn C hC).error n ≤ 6*r from fresh hn]
      _ = _ := by simp [nsmul_eq_mul]
  have sum' := hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right count (by norm_num : 0 ≤ (2:ℝ)))
      (mul_nonneg (by linarith : 0 ≤ C₀+6) hr))
  have absorb (s : ℝ) : (n:ℝ)*(n:ℝ)^(-(s+1)) = (n:ℝ)^(-s) := by
    rw [← Real.rpow_one (n:ℝ)] at ⊢
    simp only [Real.rpow_one]
    calc
      _ = (n:ℝ)^(1:ℝ) * (n:ℝ)^(-(s+1)) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add npos]; congr 1; ring
  have nr : (n:ℝ)*r = (n:ℝ)^(-(A+1)) := by
    simpa only [r,show A+1+1=A+2 by ring] using absorb (A+1)
  have small : (1+2*(C₀+6))*(n:ℝ)^(-(A+1)) ≤ (n:ℝ)^(-A) :=
    (mul_le_mul_of_nonneg_right big (Real.rpow_nonneg npos.le _)).trans_eq (absorb A)
  change (n:ℝ)*(1-invLog 16 n)^(batchCount A n) + _ ≤ _
  calc
    _ ≤ (n:ℝ)^(-(A+1)) + ((n:ℝ)*2)*((C₀+6)*r) := add_le_add missing sum'
    _ = (1+2*(C₀+6))*(n:ℝ)^(-(A+1)) := by rw [←nr]; ring
    _ ≤ _ := small

end FourierScalarBudgetSchedule

end

end Papers.fourier_ten_percent
