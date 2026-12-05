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

public import Papers.fourier_ten_percent.FourierLogarithmicTail
public import Papers.fourier_ten_percent.FourierWordProbability
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rates for the simultaneous two-basis, three-color word estimate. The
moment order is fixed independently of the dimension and word order. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierSimultaneousTailRates
open Filter

/-- A fixed exponential in the word degree costs an arbitrarily small power of n
when that degree is at most a fixed multiple of log log n. -/
theorem fixed_base_cost (k : ℕ → ℕ) {b D ε : ℝ} (hb : 1 ≤ b) (hD : 0 ≤ D) (hε : 0 < ε)
    (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ D * Real.log (Real.log n)) :
    ∀ᶠ n : ℕ in atTop, b^(k n) ≤ (n:ℝ)^ε := by
  have ll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [FourierLogarithmicTail.exp_loglog_sq_le_rpow (D*Real.log b) hε,
    ll.eventually_ge_atTop 1,hk] with n he hL hd
  let L := Real.log (Real.log n)
  have bl := Real.log_nonneg hb
  calc
    b^(k n) = Real.exp ((k n:ℝ)*Real.log b) := by
      rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hb)]
    _ ≤ Real.exp ((D*Real.log b)*L^2) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (D*L)*Real.log b := mul_le_mul_of_nonneg_right hd bl
        _ ≤ (D*L^2)*Real.log b := by
          apply mul_le_mul_of_nonneg_right _ bl
          exact mul_le_mul_of_nonneg_left (by dsimp [L]; nlinarith) hD
        _ = _ := by ring
    _ ≤ _ := he

private theorem count_bound (k : ℕ) : ((k:ℝ)+1)*6^k ≤ (12:ℝ)^k := by
  have hc : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  calc
    _ ≤ (2:ℝ)^k * 6^k := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- At the entry threshold n^(-1/4), all six letters, four endpoint pairs,
and all words of logarithmic-in-log degree fit within n^(-A) failure mass.
The coherence constant may grow polylogarithmically. -/
theorem simultaneous_rate (k : ℕ → ℕ) (C : ℕ → ℝ) (A D H : ℝ)
    (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ D * Real.log (Real.log n))
    (hC : ∀ᶠ n : ℕ in atTop, 1 ≤ C n)
    (hlogC : ∀ᶠ n : ℕ in atTop, Real.log (C n) ≤ H * Real.log (Real.log n)) :
    ∃ r : ℕ, ∀ᶠ n : ℕ in atTop,
      (2:ℝ)^2*((k n:ℝ)+1)*(6:ℝ)^(k n) *
        ((n:ℝ)^2 * (((max 1 (r*k n):ℕ):ℝ)^(2*r*k n) * C n^(2*r*(k n+1))/(n:ℝ)^r) /
        ((n:ℝ)^(-(1:ℝ)/4))^(2*r)) ≤ (n:ℝ)^(-A) := by
  let r := ⌈2*(A+5)⌉₊
  refine ⟨r,?_⟩
  have hcpos := hC.mono (fun n hn => zero_lt_one.trans_le hn)
  have factor := FourierLogarithmicTail.growing_degree_factor k C r D H hD hH hk hcpos hlogC
    (ε:=1) zero_lt_one
  have count := fixed_base_cost k (b:=12) (by norm_num) hD (ε:=1) zero_lt_one hk
  filter_upwards [factor,count,hC,eventually_ge_atTop (4:ℕ)] with n hf hc hCn hn
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have n1 : 1 ≤ (n:ℝ) := by linarith
  rw [Real.rpow_one] at hc hf
  have hf' : (((max 1 (r*k n):ℕ):ℝ)^(2*r*k n) * C n^(2*r*(k n+1))) ≤ n := by
    by_cases hz : r*k n=0
    · have he : 2*r*k n=0 := by rw [Nat.mul_assoc,hz,Nat.mul_zero]
      simpa [hz,he] using hf
    · simpa [max_eq_right (Nat.one_le_iff_ne_zero.mpr hz)] using hf
  have cnt : (2:ℝ)^2*((k n:ℝ)+1)*6^(k n) ≤ (n:ℝ)^2 := by
    rw [mul_assoc,pow_two (n:ℝ)]
    exact mul_le_mul (by norm_num; exact hn) ((count_bound _).trans hc) (by positivity) np.le
  have cap : (2*(A+5):ℝ) ≤ r := Nat.le_ceil _
  have poweq :
      (n:ℝ)^2 * ((n:ℝ)^2 * ((n:ℝ)/(n:ℝ)^r) / ((n:ℝ)^(-(1:ℝ)/4))^(2*r)) =
      (n:ℝ)^((5:ℝ)-(r:ℝ)/2) := by
    have ex : (5:ℝ)-(r:ℝ)/2 =
        2+(2+(1-(r:ℝ))-(-(1:ℝ)/4)*((2*r:ℕ):ℝ)) := by push_cast; ring
    rw [ex,Real.rpow_add np 2 _,Real.rpow_sub np (2+_) _,Real.rpow_add np 2 _,
      Real.rpow_sub np 1 _,Real.rpow_mul_natCast np.le,Real.rpow_one,Real.rpow_natCast,
      Real.rpow_two]
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)^2 * ((n:ℝ)/(n:ℝ)^r) / ((n:ℝ)^(-(1:ℝ)/4))^(2*r)) := by
      gcongr
    _ = _ := poweq
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)

/-- The normalized discrete Fourier transform has coherence constant one. -/
theorem fourier_simultaneous_rate (k : ℕ → ℕ) (A D : ℝ) (hD : 0 ≤ D)
    (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ D * Real.log (Real.log n)) :
    ∃ r : ℕ, ∀ᶠ n : ℕ in atTop,
      (2:ℝ)^2*((k n:ℝ)+1)*(6:ℝ)^(k n) *
        ((n:ℝ)^2 * ((((max 1 (r*k n):ℕ):ℝ)^(2*r*k n))/(n:ℝ)^r) /
          ((n:ℝ)^(-(1:ℝ)/4))^(2*r)) ≤ (n:ℝ)^(-A) := by
  simpa using simultaneous_rate k (fun _ => 1) A D 0 hD le_rfl hk
    (Filter.Eventually.of_forall fun _ => le_rfl) (Filter.Eventually.of_forall fun _ => by simp)

/-- Exponential coefficient growth in the same range of degrees preserves
a polynomially small entry tolerance for both spectral tests. -/
theorem test_amplification_rate (k : ℕ → ℕ) {b D : ℝ} (hb : 1 ≤ b) (hD : 0 ≤ D)
    (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ D * Real.log (Real.log n)) :
    ∀ᶠ n : ℕ in atTop, b^(k n) * (n:ℝ)^(-(1:ℝ)/4) ≤ (n:ℝ)^(-(1:ℝ)/8) := by
  filter_upwards [fixed_base_cost k hb hD (ε:=(1:ℝ)/8) (by norm_num) hk,
    eventually_ge_atTop (1:ℕ)] with n hc hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ (n:ℝ)^((1:ℝ)/8) * (n:ℝ)^(-(1:ℝ)/4) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn'.le _)
    _ = _ := by rw [← Real.rpow_add hn']; norm_num

end FourierSimultaneousTailRates

end

end Papers.fourier_ten_percent
