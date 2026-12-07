/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs

/-!
# Elementary numerical facts

Positivity of `ℓ_d − 10/3`, `ℓ_d − 17/6`, `C₀ = γ + 6 log 2 − 10/3`, `Λ_d`, `Ω_d`, and the
harmonic-number estimate `0 < H_n − log n − γ < 1/(2n)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset

/-- `C₀ := γ + 6 log 2 − 10/3`. -/
def C0 : ℝ := Real.eulerMascheroniConstant + 6 * Real.log 2 - 10 / 3

theorem C0_def : C0 = Real.eulerMascheroniConstant + 6 * Real.log 2 - 10 / 3 := (rfl)

/-- `C₀ > 2/3` (used in §4); in particular `C₀ > 0`. -/
theorem two_thirds_lt_C0 : 2 / 3 < C0 := by
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.log_two_gt_d9
  rw [C0_def]; norm_num at h2 ⊢; linarith

theorem C0_pos : 0 < C0 := by linarith [two_thirds_lt_C0]

theorem ell_eq_log_add (x : ℝ) : ell x - 10 / 3 = Real.log x + C0 := by
  rw [ell_def, C0_def]; ring

/-- `ℓ_d − 10/3 > 0` for `d ≥ 1`. -/
theorem ell_sub_ten_thirds_pos (d : ℕ) (hd : 1 ≤ d) : 0 < ell d - 10 / 3 := by
  rw [ell_eq_log_add]
  have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  linarith [C0_pos]

/-- `ℓ_d − 17/6 > 0` for `d ≥ 1`. -/
theorem ell_sub_seventeen_sixths_pos (d : ℕ) (hd : 1 ≤ d) : 0 < ell d - 17 / 6 := by
  linarith [ell_sub_ten_thirds_pos d hd]

/-- `harmonicR` agrees with Mathlib's `harmonic`. -/
theorem harmonicR_eq (d : ℕ) : harmonicR d = (harmonic d : ℝ) := by
  simp [harmonicR_def, harmonic_eq_sum_Icc, one_div]

/-- `0 < H_n − log n − γ` for `n ≥ 1`. -/
theorem harmonic_sub_log_sub_gamma_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < harmonicR n - Real.log n - Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hn0, ite_false] at h
  rw [harmonicR_eq]; linarith

/-- `log(1+x) > x/(1+x)` for `x > 0`. -/
theorem div_one_add_lt_log_one_add {x : ℝ} (hx : 0 < x) : x / (1 + x) < Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have := Real.add_one_lt_exp (show -(x / (1 + x)) ≠ 0 by
    exact neg_ne_zero.mpr (div_pos hx h1).ne')
  -- `1 − x/(1+x) = 1/(1+x) < exp(−x/(1+x))`, i.e. `log(1+x) > x/(1+x)`.
  have hlt : 1 / (1 + x) < Real.exp (-(x / (1 + x))) := by
    have : -(x / (1 + x)) + 1 = 1 / (1 + x) := by field_simp; ring
    linarith
  have := Real.log_lt_log (by positivity) hlt
  rw [Real.log_exp, one_div, Real.log_inv] at this
  linarith

/-- `Λ_d > 0` (1.10). -/
theorem Lambda_pos' (d : ℕ) (hd : 1 ≤ d) : 0 < Lambda d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := ell_sub_ten_thirds_pos d hd
  have h2 : 1 / ((d : ℝ) + 1) < Real.log (1 + 1 / (d : ℝ)) := by
    have := div_one_add_lt_log_one_add (one_div_pos.mpr hd')
    convert this using 1
    field_simp
  rw [Lambda_def]
  have : 0 < (ell d - 10 / 3) / ((d : ℝ) + 1) ^ 2 := by positivity
  have : 0 < 1 / (16 * π) := by positivity
  nlinarith

/-- `Ω_d > 0` (text after (1.11)). -/
theorem Omega_pos' (d : ℕ) (hd : 1 ≤ d) : 0 < Omega d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := ell_sub_seventeen_sixths_pos d hd
  rw [Omega_def]
  positivity

/-- `log((k+1)/k) < 1/(2k) + 1/(2(k+1))` for `k ≥ 1` (the inequality
`log(1+x) − x/(1+x) < x²/(2(1+x))` of §4 at `x = 1/k`). -/
theorem log_succ_div_lt (k : ℕ) (hk : 1 ≤ k) :
    Real.log (((k : ℝ) + 1) / k) < 1 / (2 * k) + 1 / (2 * ((k : ℝ) + 1)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := 1 / (2 * (k : ℝ) + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have h := Real.log_div_le_sum_range_add hx0 hx1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hratio : (1 + x) / (1 - x) = ((k : ℝ) + 1) / k := by
    rw [hx]; field_simp; ring
  rw [hratio] at h
  have hsum : (0 : ℝ) + x ^ (2 * 0 + 1) / (2 * ((0 : ℕ) : ℝ) + 1) +
      x ^ (2 * 1 + 1) / (2 * ((1 : ℕ) : ℝ) + 1) + x ^ (2 * 2 + 1) / (1 - x ^ 2) =
      x + x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2) := by norm_num
  have hbound : x + x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2) <
      (1 / (2 * k) + 1 / (2 * ((k : ℝ) + 1))) / 2 := by
    have h2 : 1 - x ^ 2 = 4 * k * (k + 1) / (2 * k + 1) ^ 2 := by
      rw [hx]; field_simp; ring
    rw [h2, hx]
    have hk0 : (0 : ℝ) < k := by linarith
    field_simp
    ring_nf
    nlinarith [hk0, pow_pos hk0 2, pow_pos hk0 3, pow_pos hk0 4, pow_pos hk0 5, pow_pos hk0 6,
      pow_pos hk0 7, pow_pos hk0 8]
  rw [hsum] at h
  linarith

/-- `H_n − log n − γ < 1/(2n)` for `n ≥ 1`. -/
theorem harmonic_sub_log_sub_gamma_lt (n : ℕ) (hn : 1 ≤ n) :
    harmonicR n - Real.log n - Real.eulerMascheroniConstant < 1 / (2 * n) := by
  -- `c m := H_{m+1} − log(m+1) − 1/(2(m+1))` is strictly increasing with limit `γ`.
  set c : ℕ → ℝ := fun m ↦ harmonicR (m + 1) - Real.log ((m : ℝ) + 1) - 1 / (2 * ((m : ℝ) + 1))
    with hc
  have hstep : ∀ m, c m < c (m + 1) := by
    intro m
    have h := log_succ_div_lt (m + 1) (by omega)
    simp only [hc, harmonicR_eq, harmonic_succ]
    push_cast at h ⊢
    have hlog : Real.log ((m : ℝ) + 1 + 1) = Real.log ((m : ℝ) + 1) +
        Real.log (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [hlog]
    have : 1 / (2 * ((m : ℝ) + 1 + 1)) = ((m : ℝ) + 1 + 1)⁻¹ / 2 := by
      rw [one_div, mul_inv]; ring
    linarith
  have hmono : StrictMono c := strictMono_nat_of_lt_succ hstep
  have htend : Filter.Tendsto c Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 := (Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1))
    have h2 : Filter.Tendsto (fun m : ℕ ↦ 1 / (2 * ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
      simpa [mul_comm, div_mul_div_comm, mul_one] using this
    have := h1.sub h2
    simp only [sub_zero] at this
    refine this.congr fun m ↦ ?_
    simp [hc, harmonicR_eq, Function.comp]
  have hle : c n ≤ Real.eulerMascheroniConstant := hmono.monotone.ge_of_tendsto htend n
  have hlt : c (n - 1) < c n := hstep (n - 1) |>.trans_eq (by rw [Nat.sub_add_cancel hn])
  simp only [hc, Nat.sub_add_cancel hn] at hlt
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hcast] at hlt
  linarith

end Papers.arxiv_2609_07802
