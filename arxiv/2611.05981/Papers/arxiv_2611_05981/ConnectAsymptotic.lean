module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.ConnectTransferBound
public import Papers.arxiv_2611_05981.ConnectAsymptoticRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform error estimate in the proof of Theorem 1.1

First bound the three positive exponents at the largest allowed clause count. The
negative exponents from repair then leave a margin of `ρ ^ 10 / 2` per variable.
At fixed width and number of walks, this absorbs the remaining polynomial factors
uniformly over the entire range of clause counts.
-/

namespace Papers.arxiv_2611_05981

public section

open Filter
open scoped Topology

namespace ConnectAsymptotic

variable {k n m b : ℕ} {ρ : ℝ}

private theorem transfer_exponent (hm : m ≤ 2 ^ k * n)
    (hrate : (4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ + 2 * (2 / 3) ^ k ≤ ρ ^ 10 / 2) :
    4 * (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ ^ 2 +
      2 * (m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2) +
      2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k ≤ ρ ^ 10 / 2 * n := by
  have hm' : (m : ℝ) ≤ 2 ^ k * n := by exact_mod_cast hm
  calc
    _ = (m : ℝ) * ((4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ ^ 2 +
      2 * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) := by ring
    _ ≤ (2 : ℝ) ^ k * n * ((4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ ^ 2 +
      2 * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) :=
      mul_le_mul_of_nonneg_right hm' (by positivity)
    _ = ((4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ + 2 * (2 / 3) ^ k) * n := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)

private theorem repair_sum (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    2 * (b + 1 : ℝ) * Real.exp (-4 * ρ ^ 10 * n) + b * Real.exp (-(ρ ^ 8) * n) ≤
      (2 * (b + 1 : ℝ) + b) * Real.exp (-(ρ ^ 10) * n) := by
  rw [add_mul]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [pow_pos hρ 10]) (Nat.cast_nonneg _)
  · refine mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (pow_le_pow_of_le_one hρ.le hρ' (by decide))) (Nat.cast_nonneg _)

private theorem absorb_transfer {s u N x t a d c r : ℝ} (hs : s ≤ u * N)
    (hu : 0 ≤ u) (hn : 0 ≤ N) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hx' : x ≤ t * Real.exp (-r * N)) (he : a + 2 * d + c ≤ r / 2 * N) :
    2 * (15 * s * Real.exp a * x) * (40 * N * Real.exp d) ^ 2 * Real.exp c ≤
      48000 * u * t * (N ^ 3 * Real.exp (-(r / 2) * N)) := by
  calc
    _ ≤ 2 * (15 * (u * N) * Real.exp a * (t * Real.exp (-r * N))) *
        (40 * N * Real.exp d) ^ 2 * Real.exp c := by gcongr
    _ = 48000 * u * t * (N ^ 3 * Real.exp (a + 2 * d + c + -r * N)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, two_mul d, Real.exp_add]
      ring
    _ ≤ _ := by
      have h : a + 2 * d + c + -r * N ≤ -(r / 2) * N := by linarith
      gcongr

/-- Finite bound independent of `m`, once the width satisfies the rate comparison. -/
theorem uniform_bound (hm : m ≤ 2 ^ k * n) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hrate : (4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ + 2 * (2 / 3) ^ k ≤ ρ ^ 10 / 2) :
    connectBound n k m b ρ ≤
      1 / (n : ℝ) ^ 4 + b * Real.exp (-4 * n / (b : ℝ)) +
        48000 * (2 : ℝ) ^ k * (2 * (b + 1 : ℝ) + b) *
          ((n : ℝ) ^ 3 * Real.exp (-(ρ ^ 10 / 2) * n)) := by
  have hs : Real.sqrt m ≤ m := by
    rw [Real.sqrt_le_self_iff]
    exact_mod_cast Nat.eq_zero_or_pos m
  have hm' : (m : ℝ) ≤ 2 ^ k * n := by exact_mod_cast hm
  unfold connectBound cutoffFactor
  exact add_le_add le_rfl (absorb_transfer (hs.trans hm')
    (by positivity) (Nat.cast_nonneg _) (by positivity) (by positivity)
    (repair_sum hρ hρ') (transfer_exponent hm hrate))

private theorem eventual_polynomial_decay (C : ℝ) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) ^ p * Real.exp (-r * n)) ≤ 1 / (12 * (n : ℝ) ^ 2) := by
  have ht : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ (p + 2) * Real.exp (-r * n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p + 2 : ℕ) : ℝ) r hr).comp
        tendsto_natCast_atTop_atTop).const_mul C)
  filter_upwards [ht.eventually_le_const (show (0 : ℝ) < 1 / 12 by positivity),
    eventually_gt_atTop 0] with n h hn
  rw [pow_add] at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

private theorem eventual_at_width (hb : 1 ≤ b) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hrate : (4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ + 2 * (2 / 3) ^ k ≤ ρ ^ 10 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ 2 ^ k * n →
      connectBound n k m b ρ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hwalk := eventual_polynomial_decay b 0 (show 0 < 4 / (b : ℝ) by positivity)
  have htransfer := eventual_polynomial_decay
    (48000 * (2 : ℝ) ^ k * (2 * (b + 1 : ℝ) + b)) 3 (show 0 < ρ ^ 10 / 2 by positivity)
  filter_upwards [eventually_ge_atTop 4, hwalk, htransfer] with n hn hw ht
  intro m hm
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hreg : 1 / (n : ℝ) ^ 4 ≤ 1 / (12 * (n : ℝ) ^ 2) := by
    field_simp
    nlinarith
  rw [pow_zero, one_mul, ← neg_div, div_mul_eq_mul_div] at hw
  refine (uniform_bound hm hρ hρ' hrate).trans ((add_le_add (add_le_add hreg hw) ht).trans ?_)
  exact le_of_eq (by ring)

end ConnectAsymptotic

/-- Numerical estimate for Theorem 1.1. The threshold in `n` may depend on the width
and number of walks, but is uniform in the clause count. -/
theorem eventual_connectBound :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℕ, 1 ≤ b → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ 2 ^ k * n →
      connectBound n k m b ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ ≤
        1 / (4 * (n : ℝ) ^ 2) := by
  filter_upwards [ConnectAsymptotic.eventual_rate, eventually_ge_atTop 1] with k hrate hk
  intro b hb
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  exact ConnectAsymptotic.eventual_at_width hb (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hk')) hrate

end

end Papers.arxiv_2611_05981
