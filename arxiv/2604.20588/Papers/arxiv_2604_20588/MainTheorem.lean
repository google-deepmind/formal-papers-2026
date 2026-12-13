module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Ho Bae, "A resolution of Erdős Problem
   #190 via Erdős-Lovász, BCT, and Baker-Harman-Pintz", arXiv:2604.20588v1,
   https://arxiv.org/abs/2604.20588v1. Original paper copyright (c) 2026 Ji Ho Bae, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.CanonicalArithProg
public import PaperLib.NumberTheory.Sieve.ShortIntervalPrimes
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_20588.BctRecurrence

import Papers.arxiv_2604_20588.LovaszLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Asymptotic Lower Bound on `H(k)` and Resolution of Erdős Problem #190

This module completes the formalization of `arXiv:2604.20588v1` (Sections 1, 3, and 4):

1. **Setup and separation inequality (Section 3.1)**: proves `k / log k < k - 1 - k^0.525`
   for all `k ≥ 10^4`, sets `k₀ := max k_BHP 10^4` and `r₀ k := ⌊k / log k⌋₊`, and obtains the
   BHP prime `p*` satisfying `2 ≤ r₀ k < p* ≤ k - 1`.
2. **Combined EL + BCT + BHP chain (Section 3.2)**: assembles
   `H(k) ≥ (p*)^(p* - r₀) * r₀^(k - 1) / (16 * k)`.
3. **Factor bounds, explicit `o(1)` rate, and main theorem (Sections 3.3–3.4, Theorem 1.1,
   Corollary 1.2)**: proves
   `H(k)^(1/k) / k ≥ (1 / e - ε(k)) * (k / log k)` with explicit
   `ε(k) = (4 log k / k + 3 k^(-0.475) log k) / e = O(k^(-0.475) log k) → 0`, and deduces
   `H(k)^(1/k) / k → ∞`.
4. **Remarks (Sections 4.1, 4.2, and 4.4)**: proves that fixed
   `r = k - 1` Erdős–Lovász gives ratio `→ 1` (bounded), establishes the unique optimization of
   `R(r₀) = r₀ exp(-r₀ log k / k)` at `r₀ = k / log k`, and records the effective explicit form.

The BHP prime existence (`kBHP`, `exists_prime_sub_one_rpow_of_kBHP_le`) relies on the axiomatized
Baker–Harman–Pintz short-interval prime theorem
`PaperLib.Nat.baker_harman_pintz_short_interval_primes`; all other steps are proved under standard
Lean axioms.

## Source correspondence

- `erdos_190_proof.tex` (`arXiv:2604.20588v1`):
  - Section 3.1: `separation_ineq`, `kZero`, `rZero`, `two_le_rZero`,
    `exists_prime_above_rZero`.
  - Section 3.2, Equation (3.2): `canonicalVanDerWaerden_chain_lower`.
  - Sections 3.3–3.4, Equations (3.3)–(3.6):
    `mainError`, `mainError_nonneg`, `mainError_isBigO`, `tendsto_mainError`.
  - Theorem 1.1, Equation (1.1): `main_theorem_explicit`, `main_theorem`.
  - Corollary 1.2: `resolution_erdos_problem_190`.
  - Section 4.1, Section 4.2 (Equation (4.1)), and Section 4.4:
    `fixed_r_erdos_lovasz_ratio_tendsto`, `rZeroRate`,
    `rZeroRate_le_opt`, `rZeroRate_opt`, `rZeroRate_eq_opt_iff`, `effective_main_theorem`.
-/

public section

namespace Papers.arxiv_2604_20588

open Filter

/-! ### 1. Setup and Separation Inequality (Section 3.1) -/

private lemma real_log_gt_nine {x : ℝ} (hx : 10000 ≤ x) : 9 < Real.log x := by
  have hx_pos : 0 < x := by linarith
  rw [Real.lt_log_iff_exp_lt hx_pos]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he9 : Real.exp 9 = (Real.exp 1) ^ (9 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : (Real.exp 1) ^ (9 : ℕ) < (2.7182818286 : ℝ) ^ (9 : ℕ) :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by omega)
  have hnum : (2.7182818286 : ℝ) ^ (9 : ℕ) < 10000 := by norm_num
  linarith

private lemma real_rpow_0525_lt_div_fifty {x : ℝ} (hx : 10000 ≤ x) :
    x ^ (0.525 : ℝ) < x / 50 := by
  have hx_pos : 0 < x := by linarith
  have hexp : (0.525 : ℝ) = (21 : ℝ) / 40 := by norm_num
  rw [hexp]
  have h50_pow : (50 : ℝ) ^ (40 : ℕ) < x ^ (19 : ℕ) := by
    have h1 : (50 : ℝ) ^ (40 : ℕ) < (10000 : ℝ) ^ (19 : ℕ) := by norm_num
    have h2 : (10000 : ℝ) ^ (19 : ℕ) ≤ x ^ (19 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hx 19
    exact lt_of_lt_of_le h1 h2
  have hrpow_pow : (x ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) = x ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ ((21 : ℝ) / 40)) 40, ← Real.rpow_mul hx_pos.le]
    have hmul : ((21 : ℝ) / 40) * (40 : ℕ) = (21 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
  have hpow40 : (50 * x ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) < x ^ (40 : ℕ) := by
    calc
      (50 * x ^ ((21 : ℝ) / 40)) ^ (40 : ℕ)
        = (50 : ℝ) ^ (40 : ℕ) * (x ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) := by rw [mul_pow]
      _ = (50 : ℝ) ^ (40 : ℕ) * x ^ (21 : ℕ) := by rw [hrpow_pow]
      _ < x ^ (19 : ℕ) * x ^ (21 : ℕ) :=
          mul_lt_mul_of_pos_right h50_pow (pow_pos hx_pos 21)
      _ = x ^ (40 : ℕ) := by rw [← pow_add]
  have h50_lt : 50 * x ^ ((21 : ℝ) / 40) < x :=
    lt_of_pow_lt_pow_left₀ 40 hx_pos.le hpow40
  linarith

/-- **Separation inequality**: for every real `x ≥ 10000`, `x / log x < x - 1 - x^0.525`. -/
theorem separation_ineq {x : ℝ} (hx : 10000 ≤ x) :
    x / Real.log x < x - 1 - x ^ (0.525 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog9 : 9 < Real.log x := real_log_gt_nine hx
  have hdiv9 : x / Real.log x < x / 9 := div_lt_div_of_pos_left hx_pos (by norm_num) hlog9
  have hrpow : x ^ (0.525 : ℝ) < x / 50 := real_rpow_0525_lt_div_fifty hx
  linarith

private lemma log_le_ten_rpow_tenth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 10 * x ^ (0.1 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ (0.1 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have h1 : Real.log (x ^ (0.1 : ℝ)) ≤ x ^ (0.1 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at h1
  linarith

private lemma real_log_lt_div_fifty {x : ℝ} (hx : 10000 ≤ x) : Real.log x < x / 50 := by
  have hx_pos : 0 < x := by linarith
  have hlog_sqrt : Real.log (x ^ (0.5 : ℝ)) ≤ x ^ (0.5 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
  rw [Real.log_rpow hx_pos] at hlog_sqrt
  have hsqrt_le : 100 * x ^ (0.5 : ℝ) ≤ x := by
    have hpow2 : (100 * x ^ (0.5 : ℝ)) ^ (2 : ℕ) ≤ x ^ (2 : ℕ) := by
      have hr2 : (x ^ (0.5 : ℝ)) ^ (2 : ℕ) = x := by
        rw [← Real.rpow_natCast (x ^ (0.5 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
        norm_num
      rw [mul_pow, hr2]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hx_pos.le hpow2
  linarith

/-- Working threshold `k₀ := max kBHP 10000` (Section 3.1). -/
noncomputable def kZero : ℕ := max kBHP 10000

/-- `10000 ≤ kZero`. -/
theorem ten_thousand_le_kZero : 10000 ≤ kZero := le_max_right _ _

/-- `2 ≤ kZero`. -/
theorem two_le_kZero : 2 ≤ kZero := le_trans (by omega) ten_thousand_le_kZero

/-- `kBHP ≤ kZero`. -/
theorem kBHP_le_kZero : kBHP ≤ kZero := le_max_left _ _

/-- Growing color count `r₀(k) := ⌊k / log k⌋₊` (Section 3.1). -/
noncomputable def rZero (k : ℕ) : ℕ := ⌊(k : ℝ) / Real.log k⌋₊

/-- Lower bound `2 ≤ rZero k` for all `k ≥ 10000`. -/
theorem two_le_rZero {k : ℕ} (hk : 10000 ≤ k) : 2 ≤ rZero k := by
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log k := lt_trans (by norm_num) (real_log_gt_nine hkx)
  have hlog_lt : Real.log k < (k : ℝ) / 50 := real_log_lt_div_fifty hkx
  have hratio : (50 : ℝ) < (k : ℝ) / Real.log k := by
    rw [lt_div_iff₀ hlog_pos]
    linarith
  exact (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg k) hlog_pos.le)).mpr (by linarith)

/-- Existence of the BHP prime `p*` above `rZero k` for all `k ≥ kZero`: there exists a prime
`p*` satisfying `k - 1 - (k - 1)^0.525 ≤ p* ≤ k - 1` and `rZero k < p*`. -/
theorem exists_prime_above_rZero {k : ℕ} (hk : kZero ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (k : ℝ) - 1 - ((k : ℝ) - 1) ^ (0.525 : ℝ) ≤ (p : ℝ) ∧
      p ≤ k - 1 ∧ rZero k < p := by
  have hk_bhp : kBHP ≤ k := le_trans kBHP_le_kZero hk
  have hk_10k : 10000 ≤ k := le_trans ten_thousand_le_kZero hk
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_10k
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := exists_prime_sub_one_rpow_of_kBHP_le hk_bhp
  refine ⟨p, hp, hp_lo, hp_hi, ?_⟩
  have hlog_pos : 0 < Real.log k := lt_trans (by norm_num) (real_log_gt_nine hkx)
  have hr_le : (rZero k : ℝ) ≤ (k : ℝ) / Real.log k :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hlog_pos.le)
  have hsep : (k : ℝ) / Real.log k < (k : ℝ) - 1 - (k : ℝ) ^ (0.525 : ℝ) :=
    separation_ineq hkx
  have hrpow_mono : ((k : ℝ) - 1) ^ (0.525 : ℝ) ≤ (k : ℝ) ^ (0.525 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hlt_real : (rZero k : ℝ) < (p : ℝ) := by linarith
  exact_mod_cast hlt_real

/-! ### 2. Combined Inequality Chain (Section 3.2) -/

/-- **Combined EL + BCT + Monotonicity + Pigeonhole chain (Equation (3.2))**: for any `k ≥ 10`,
`2 ≤ r ≤ p ≤ k - 1` with `p` prime, `H(k) ≥ p^(p - r) * r^(k - 1) / (16 * k)`. -/
theorem canonicalVanDerWaerden_chain_lower {k p r : ℕ} (hk : 10 ≤ k) (hr : 2 ≤ r)
    (hrp : r ≤ p) (hp : p.Prime) (hpk : p ≤ k - 1) :
    (p : ℝ) ^ (p - r) * ((r : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ≤
      (Nat.canonicalVanDerWaerden k : ℝ) := by
  have h_pigeon : Nat.vanDerWaerden (k - 1) k ≤ Nat.canonicalVanDerWaerden k :=
    canonicalVanDerWaerden_ge_vanDerWaerden (by omega)
  have h_mono : Nat.vanDerWaerden p k ≤ Nat.vanDerWaerden (k - 1) k :=
    vanDerWaerden_mono_of_two_le hp.two_le hpk k
  have h_bct : p ^ (p - r) * (Nat.vanDerWaerden r k - 1) ≤ Nat.vanDerWaerden p k - 1 :=
    bct_chain_iter hp hr hrp (by omega)
  have h_W_pos : 1 ≤ Nat.vanDerWaerden p k :=
    le_trans (by omega) (Nat.le_vanDerWaerden (le_trans (by omega) hp.two_le) k)
  have h_nat : p ^ (p - r) * (Nat.vanDerWaerden r k - 1) ≤ Nat.canonicalVanDerWaerden k := by
    omega
  have h_el : (r : ℝ) ^ (k - 1) / (16 * (k : ℝ)) ≤ ((Nat.vanDerWaerden r k - 1 : ℕ) : ℝ) :=
    erdos_lovasz_vanDerWaerden_lower hr hk
  have h_cast : (p : ℝ) ^ (p - r) * ((Nat.vanDerWaerden r k - 1 : ℕ) : ℝ) ≤
      (Nat.canonicalVanDerWaerden k : ℝ) := by
    exact_mod_cast h_nat
  calc
    (p : ℝ) ^ (p - r) * ((r : ℝ) ^ (k - 1) / (16 * (k : ℝ)))
      ≤ (p : ℝ) ^ (p - r) * ((Nat.vanDerWaerden r k - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h_el (by positivity)
    _ ≤ (Nat.canonicalVanDerWaerden k : ℝ) := h_cast

/-! ### 3. Factor Bounds and Explicit Error Rate (Sections 3.3–3.4) -/

/-- Explicit `o(1)` error function in Theorem 1.1:
`ε(k) = (4 log k / k + 3 k^(-0.475) log k) / e`. -/
@[expose] noncomputable def mainError (k : ℕ) : ℝ :=
  (4 * Real.log k / (k : ℝ) + 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) / Real.exp 1

/-- Definitional unfolding of `mainError`. -/
theorem mainError_def (k : ℕ) :
    mainError k = (4 * Real.log k / (k : ℝ) + 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) /
      Real.exp 1 :=
  rfl

/-- Nonnegativity of `mainError k` for `k ≥ 1`. -/
theorem mainError_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ mainError k := by
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  dsimp [mainError]
  positivity

/-- Asymptotic rate `mainError k = O(k^(-0.475) log k)` as `k → ∞`. -/
theorem mainError_isBigO :
    mainError =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
  refine Asymptotics.IsBigO.of_bound (7 / Real.exp 1) ?_
  rw [eventually_atTop]
  refine ⟨2, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hk_rpow : (k : ℝ) ^ (-1 : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hdiv_le : Real.log k / (k : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) * Real.log k := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ), mul_comm (Real.log k)]
    exact mul_le_mul_of_nonneg_right hk_rpow hlog
  have hnonneg_err : 0 ≤ mainError k := mainError_nonneg (by omega)
  have hnonneg_rhs : 0 ≤ (k : ℝ) ^ (-0.475 : ℝ) * Real.log k := by positivity
  rw [Real.norm_of_nonneg hnonneg_err, Real.norm_of_nonneg hnonneg_rhs]
  dsimp [mainError]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_le_iff₀ he_pos]
  have h4 : 4 * Real.log k / (k : ℝ) ≤ 4 * ((k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
    rw [mul_div_assoc 4 (Real.log k) (k : ℝ)]
    exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
  calc
    4 * Real.log k / (k : ℝ) + 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k
      ≤ 4 * ((k : ℝ) ^ (-0.475 : ℝ) * Real.log k) + 3 * ((k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
          linarith
    _ = (7 / Real.exp 1 * ((k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) * Real.exp 1 := by
          field_simp [he_pos.ne']
          ring

/-- Convergence `mainError k → 0` as `k → ∞`. -/
theorem tendsto_mainError : Tendsto mainError atTop (nhds 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ (70 / Real.exp 1) * (k : ℝ) ^ (-0.375 : ℝ)) atTop (nhds 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-0.375 : ℝ)) atTop (nhds 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.375)
    have hcomp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-0.375 : ℝ)) atTop (nhds 0) :=
      hrpow.comp tendsto_natCast_atTop_atTop
    simpa using hcomp.const_mul (70 / Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · rw [eventually_atTop]
    exact ⟨1, fun k hk ↦ mainError_nonneg hk⟩
  · rw [eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog_pos_bound : Real.log k ≤ 10 * (k : ℝ) ^ (0.1 : ℝ) := log_le_ten_rpow_tenth hk1
    have hk_rpow : (k : ℝ) ^ (-1 : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have hlog_nonneg : 0 ≤ Real.log k := Real.log_nonneg hk1
    have hdiv_le : Real.log k / (k : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) * Real.log k := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ), mul_comm (Real.log k)]
      exact mul_le_mul_of_nonneg_right hk_rpow hlog_nonneg
    have hprod_eq : (k : ℝ) ^ (-0.475 : ℝ) * (k : ℝ) ^ (0.1 : ℝ) = (k : ℝ) ^ (-0.375 : ℝ) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    have hterm : (k : ℝ) ^ (-0.475 : ℝ) * Real.log k ≤ 10 * (k : ℝ) ^ (-0.375 : ℝ) := by
      calc
        (k : ℝ) ^ (-0.475 : ℝ) * Real.log k
          ≤ (k : ℝ) ^ (-0.475 : ℝ) * (10 * (k : ℝ) ^ (0.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_pos_bound (by positivity)
        _ = 10 * ((k : ℝ) ^ (-0.475 : ℝ) * (k : ℝ) ^ (0.1 : ℝ)) := by ring
        _ = 10 * (k : ℝ) ^ (-0.375 : ℝ) := by rw [hprod_eq]
    dsimp [mainError]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_iff₀ he_pos]
    have hmul4 : 4 * Real.log k / (k : ℝ) ≤ 4 * ((k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
      rw [mul_div_assoc 4 (Real.log k) (k : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    calc
      4 * Real.log k / (k : ℝ) + 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k
        ≤ 7 * ((k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by linarith
      _ ≤ 7 * (10 * (k : ℝ) ^ (-0.375 : ℝ)) := by linarith
      _ = (70 / Real.exp 1 * (k : ℝ) ^ (-0.375 : ℝ)) * Real.exp 1 := by
          field_simp [he_pos.ne']
          ring

private lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ h1x]
    nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hlog : Real.log ((1 - x)⁻¹) ≤ 2 * x := by
    calc
      Real.log ((1 - x)⁻¹) ≤ Real.log (Real.exp (2 * x)) :=
        Real.log_le_log (inv_pos.mpr h1x) (hinv_le.trans hexp)
      _ = 2 * x := Real.log_exp (2 * x)
  rw [Real.log_inv] at hlog
  linarith

private lemma factor1_lower {k : ℕ} (hk : 10000 ≤ k) :
    1 - 2 * Real.log k / (k : ℝ) ≤ (16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) := by
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have h16k_pos : 0 < 16 * (k : ℝ) := by positivity
  rw [Real.rpow_def_of_pos h16k_pos]
  have hexp_ge : 1 + Real.log (16 * (k : ℝ)) * (-(1 : ℝ) / (k : ℝ)) ≤
      Real.exp (Real.log (16 * (k : ℝ)) * (-(1 : ℝ) / (k : ℝ))) := by
    linarith [Real.add_one_le_exp (Real.log (16 * (k : ℝ)) * (-(1 : ℝ) / (k : ℝ)))]
  have h16_le : 16 * (k : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
  have hlog_le : Real.log (16 * (k : ℝ)) ≤ 2 * Real.log k := by
    calc
      Real.log (16 * (k : ℝ)) ≤ Real.log ((k : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log h16k_pos h16_le
      _ = 2 * Real.log k := by rw [Real.log_pow]; norm_num
  have hdiv : Real.log (16 * (k : ℝ)) / (k : ℝ) ≤ 2 * Real.log k / (k : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hk_pos.le
  have hmul_eq : Real.log (16 * (k : ℝ)) * (-(1 : ℝ) / (k : ℝ)) =
      -(Real.log (16 * (k : ℝ)) / (k : ℝ)) := by ring
  linarith

private lemma factor2_lower {k : ℕ} (hk : 10000 ≤ k) :
    ((k : ℝ) / Real.log k) * (1 - 2 * Real.log k / (k : ℝ)) ≤
      (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log k := lt_trans (by norm_num) (real_log_gt_nine hkx)
  have hr_ge2 : (2 : ℝ) ≤ (rZero k : ℝ) := by exact_mod_cast two_le_rZero hk
  have hr_pos : 0 < (rZero k : ℝ) := by linarith
  have hsplit : (((k : ℝ) - 1) / (k : ℝ)) = 1 + (-(1 : ℝ) / (k : ℝ)) := by
    field_simp [hk_pos.ne']
    ring
  rw [hsplit, Real.rpow_add hr_pos, Real.rpow_one, Real.rpow_def_of_pos hr_pos]
  have hr_le_k : (rZero k : ℝ) ≤ (k : ℝ) := by
    have hfl : (rZero k : ℝ) ≤ (k : ℝ) / Real.log k :=
      Nat.floor_le (div_nonneg hk_pos.le hlog_pos.le)
    have hlog1 : 1 ≤ Real.log k := by linarith [real_log_gt_nine hkx]
    exact hfl.trans (div_le_self hk_pos.le hlog1)
  have hlog_r_le : Real.log (rZero k) ≤ Real.log k := Real.log_le_log hr_pos hr_le_k
  have hexp_ge : 1 - Real.log k / (k : ℝ) ≤
      Real.exp (Real.log (rZero k) * (-(1 : ℝ) / (k : ℝ))) := by
    have h1 := Real.add_one_le_exp (Real.log (rZero k) * (-(1 : ℝ) / (k : ℝ)))
    have h2 : Real.log (rZero k) / (k : ℝ) ≤ Real.log k / (k : ℝ) :=
      div_le_div_of_nonneg_right hlog_r_le hk_pos.le
    have hmul_eq : Real.log (rZero k) * (-(1 : ℝ) / (k : ℝ)) =
        -(Real.log (rZero k) / (k : ℝ)) := by ring
    linarith
  have hr_low : ((k : ℝ) / Real.log k) * (1 - Real.log k / (k : ℝ)) ≤ (rZero k : ℝ) := by
    have hfl_lt : (k : ℝ) / Real.log k < (rZero k : ℝ) + 1 :=
      Nat.lt_floor_add_one ((k : ℝ) / Real.log k)
    have hprod : ((k : ℝ) / Real.log k) * (1 - Real.log k / (k : ℝ)) =
        (k : ℝ) / Real.log k - 1 := by
      field_simp [hlog_pos.ne', hk_pos.ne']
    linarith
  have h1_nonneg : 0 ≤ 1 - Real.log k / (k : ℝ) := by
    have hlt := real_log_lt_div_fifty hkx
    rw [sub_nonneg, div_le_one hk_pos]
    linarith
  calc
    ((k : ℝ) / Real.log k) * (1 - 2 * Real.log k / (k : ℝ))
      ≤ ((k : ℝ) / Real.log k) * (1 - Real.log k / (k : ℝ)) ^ (2 : ℕ) := by
          have hsq_eq : (1 - Real.log k / (k : ℝ)) ^ (2 : ℕ) =
              1 - 2 * Real.log k / (k : ℝ) + (Real.log k / (k : ℝ)) ^ (2 : ℕ) := by ring
          have hsq : 1 - 2 * Real.log k / (k : ℝ) ≤ (1 - Real.log k / (k : ℝ)) ^ (2 : ℕ) := by
            linarith [sq_nonneg (Real.log k / (k : ℝ))]
          exact mul_le_mul_of_nonneg_left hsq (div_nonneg hk_pos.le hlog_pos.le)
    _ = ((k : ℝ) / Real.log k * (1 - Real.log k / (k : ℝ))) * (1 - Real.log k / (k : ℝ)) := by
          ring
    _ ≤ (rZero k : ℝ) * Real.exp (Real.log (rZero k) * (-(1 : ℝ) / (k : ℝ))) :=
          mul_le_mul hr_low hexp_ge h1_nonneg hr_pos.le

private lemma factor3_lower {k p : ℕ} (hk : 10000 ≤ k) (hp2 : 2 ≤ p)
    (hp_lo : (k : ℝ) - 1 - ((k : ℝ) - 1) ^ (0.525 : ℝ) ≤ (p : ℝ)) :
    (1 / Real.exp 1) * (1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) ≤
      (p : ℝ) ^ (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) / (k : ℝ) := by
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog9 : 9 < Real.log k := real_log_gt_nine hkx
  have hlog_pos : 0 < Real.log k := by linarith
  have hrpow_pos : 0 < (k : ℝ) ^ (-0.475 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hrpow_div : (k : ℝ) ^ (0.525 : ℝ) / (k : ℝ) = (k : ℝ) ^ (-0.475 : ℝ) := by
    calc
      (k : ℝ) ^ (0.525 : ℝ) / (k : ℝ)
        = (k : ℝ) ^ (0.525 : ℝ) / (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (k : ℝ) ^ ((0.525 : ℝ) - 1) := (Real.rpow_sub hk_pos 0.525 1).symm
      _ = (k : ℝ) ^ (-0.475 : ℝ) := by norm_num
  have hinvk_le : 1 / (k : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hk1_rpow_le : ((k : ℝ) - 1) ^ (0.525 : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) := by
    rw [← hrpow_div]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) hk_pos.le
  have hp_div_ge : 1 - 2 * (k : ℝ) ^ (-0.475 : ℝ) ≤ (p : ℝ) / (k : ℝ) := by
    have hdiv : 1 - 1 / (k : ℝ) - ((k : ℝ) - 1) ^ (0.525 : ℝ) / (k : ℝ) ≤ (p : ℝ) / (k : ℝ) := by
      have hp_lo' := div_le_div_of_nonneg_right hp_lo hk_pos.le
      have heq : ((k : ℝ) - 1 - ((k : ℝ) - 1) ^ (0.525 : ℝ)) / (k : ℝ) =
          1 - 1 / (k : ℝ) - ((k : ℝ) - 1) ^ (0.525 : ℝ) / (k : ℝ) := by
        field_simp [hk_pos.ne']
      linarith
    linarith
  have hrpow_small : (k : ℝ) ^ (-0.475 : ℝ) < 1 / 50 := by
    have h := real_rpow_0525_lt_div_fifty hkx
    have hdiv := div_lt_div_of_pos_right h hk_pos
    rw [hrpow_div] at hdiv
    have heq : (k : ℝ) / 50 / (k : ℝ) = 1 / 50 := by field_simp [hk_pos.ne']
    linarith
  have hlog_p_ge : Real.log k - 4 * (k : ℝ) ^ (-0.475 : ℝ) ≤ Real.log p := by
    have hpk_pos : 0 < (p : ℝ) / (k : ℝ) := div_pos hp_pos hk_pos
    have h1x_pos : 0 < 1 - 2 * (k : ℝ) ^ (-0.475 : ℝ) := by linarith
    have hlog_ratio : -4 * (k : ℝ) ^ (-0.475 : ℝ) ≤ Real.log ((p : ℝ) / (k : ℝ)) := by
      calc
        -4 * (k : ℝ) ^ (-0.475 : ℝ)
          = -2 * (2 * (k : ℝ) ^ (-0.475 : ℝ)) := by ring
        _ ≤ Real.log (1 - 2 * (k : ℝ) ^ (-0.475 : ℝ)) :=
            log_one_sub_ge_neg_two_mul (by positivity) (by linarith)
        _ ≤ Real.log ((p : ℝ) / (k : ℝ)) := Real.log_le_log h1x_pos hp_div_ge
    rw [Real.log_div hp_pos.ne' hk_pos.ne'] at hlog_ratio
    linarith
  have hr_div_le : (rZero k : ℝ) / (k : ℝ) ≤ 1 / Real.log k := by
    have hr_le : (rZero k : ℝ) ≤ (k : ℝ) / Real.log k :=
      Nat.floor_le (div_nonneg hk_pos.le hlog_pos.le)
    have h1 := div_le_div_of_nonneg_right hr_le hk_pos.le
    have heq : (k : ℝ) / Real.log k / (k : ℝ) = 1 / Real.log k := by
      field_simp [hk_pos.ne', hlog_pos.ne']
    linarith
  have hcoef_ge : 1 - 1 / Real.log k - 2 * (k : ℝ) ^ (-0.475 : ℝ) ≤
      ((p : ℝ) - (rZero k : ℝ)) / (k : ℝ) := by
    rw [sub_div]
    linarith
  have hcoef_nonneg : 0 ≤ 1 - 1 / Real.log k - 2 * (k : ℝ) ^ (-0.475 : ℝ) := by
    have hinv_log : 1 / Real.log k < 1 / 9 := by
      rw [div_lt_div_iff₀ hlog_pos (by norm_num)]
      linarith
    linarith
  have hlogp_low_nonneg : 0 ≤ Real.log k - 4 * (k : ℝ) ^ (-0.475 : ℝ) := by linarith
  have hprod_ge : Real.log k - 1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k ≤
      (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) * Real.log p := by
    have hmul := mul_le_mul hcoef_ge hlog_p_ge hlogp_low_nonneg
      (hcoef_nonneg.trans hcoef_ge)
    have hexp_mul :
        (1 - 1 / Real.log k - 2 * (k : ℝ) ^ (-0.475 : ℝ)) *
            (Real.log k - 4 * (k : ℝ) ^ (-0.475 : ℝ)) =
          Real.log k - 1 - 2 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k -
            4 * (k : ℝ) ^ (-0.475 : ℝ) + 4 * (k : ℝ) ^ (-0.475 : ℝ) / Real.log k +
            8 * (k : ℝ) ^ (-0.475 : ℝ) * (k : ℝ) ^ (-0.475 : ℝ) := by
      field_simp [hlog_pos.ne']
      ring
    have h4_le_log : 4 * (k : ℝ) ^ (-0.475 : ℝ) ≤ (k : ℝ) ^ (-0.475 : ℝ) * Real.log k := by
      nlinarith
    have hpos1 : 0 ≤ 4 * (k : ℝ) ^ (-0.475 : ℝ) / Real.log k := by positivity
    have hpos2 : 0 ≤ 8 * (k : ℝ) ^ (-0.475 : ℝ) * (k : ℝ) ^ (-0.475 : ℝ) := by positivity
    linarith
  have hrhs_eq : (p : ℝ) ^ (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) / (k : ℝ) =
      Real.exp ((((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) * Real.log p - Real.log k) := by
    rw [Real.rpow_def_of_pos hp_pos, Real.exp_sub, Real.exp_log hk_pos, mul_comm (Real.log p)]
  rw [hrhs_eq]
  have harg : -1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k ≤
      (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) * Real.log p - Real.log k := by linarith
  have hexp_le : 1 + (-3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) ≤
      Real.exp (-3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
    linarith [Real.add_one_le_exp (-3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)]
  calc
    (1 / Real.exp 1) * (1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)
      = Real.exp (-1) * (1 + (-3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) := by
          rw [Real.exp_neg, one_div]; ring
    _ ≤ Real.exp (-1) * Real.exp (-3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-1)).le
    _ = Real.exp (-1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
          rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) * Real.log p - Real.log k) :=
          Real.exp_le_exp.mpr harg

private lemma one_sub_three_rpow_log_nonneg {k : ℕ} (hk : 10000 ≤ k) :
    0 ≤ 1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k := by
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hlog : Real.log k ≤ 10 * (k : ℝ) ^ (0.1 : ℝ) := log_le_ten_rpow_tenth hk1
  have h31 : (31 : ℝ) < (k : ℝ) ^ (0.375 : ℝ) := by
    have hexp : (0.375 : ℝ) = (3 : ℝ) / 8 := by norm_num
    rw [hexp]
    have hpow : (31 : ℝ) ^ (8 : ℕ) < (k : ℝ) ^ (3 : ℕ) := by
      have h1 : (31 : ℝ) ^ (8 : ℕ) < (10000 : ℝ) ^ (3 : ℕ) := by norm_num
      have h2 : (10000 : ℝ) ^ (3 : ℕ) ≤ (k : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hkx 3
      exact lt_of_lt_of_le h1 h2
    have hrpow_pow : ((k : ℝ) ^ ((3 : ℝ) / 8)) ^ (8 : ℕ) = (k : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ ((3 : ℝ) / 8)) 8, ← Real.rpow_mul hk_pos.le]
      have hmul : ((3 : ℝ) / 8) * (8 : ℕ) = (3 : ℕ) := by norm_num
      rw [hmul, Real.rpow_natCast]
    exact lt_of_pow_lt_pow_left₀ 8 (Real.rpow_nonneg hk_pos.le _) (hrpow_pow ▸ hpow)
  have hrpow_inv : (k : ℝ) ^ (-0.375 : ℝ) < 1 / 31 := by
    rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h31
  have hprod : (k : ℝ) ^ (-0.475 : ℝ) * (k : ℝ) ^ (0.1 : ℝ) = (k : ℝ) ^ (-0.375 : ℝ) := by
    rw [← Real.rpow_add hk_pos]
    norm_num
  have hrpow_nonneg : 0 ≤ (k : ℝ) ^ (-0.475 : ℝ) := by positivity
  calc
    0 ≤ 1 - 30 * (1 / 31 : ℝ) := by norm_num
    _ ≤ 1 - 30 * (k : ℝ) ^ (-0.375 : ℝ) := by linarith
    _ = 1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * (10 * (k : ℝ) ^ (0.1 : ℝ)) := by
        rw [show 3 * (k : ℝ) ^ (-0.475 : ℝ) * (10 * (k : ℝ) ^ (0.1 : ℝ)) =
            30 * ((k : ℝ) ^ (-0.475 : ℝ) * (k : ℝ) ^ (0.1 : ℝ)) by ring, hprod]
    _ ≤ 1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k := by
        have := mul_le_mul_of_nonneg_left hlog hrpow_nonneg
        linarith

/-! ### 4. Main Theorem and Resolution of Erdős Problem #190 (Theorem 1.1, Corollary 1.2) -/

/-- **Main theorem (explicit form, Theorem 1.1)**: for every `k ≥ kZero = max kBHP 10000`,
`H(k)^(1 / k) / k ≥ (1 / e - mainError k) * (k / log k)`. -/
theorem main_theorem_explicit {k : ℕ} (hk : kZero ≤ k) :
    (1 / Real.exp 1 - mainError k) * ((k : ℝ) / Real.log k) ≤
      (Nat.canonicalVanDerWaerden k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ) := by
  have hk10k : 10000 ≤ k := le_trans ten_thousand_le_kZero hk
  have hk10 : 10 ≤ k := le_trans (by omega) hk10k
  have hkx : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10k
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log k := lt_trans (by norm_num) (real_log_gt_nine hkx)
  obtain ⟨p, hp, hp_lo, hp_hi, hr_lt_p⟩ := exists_prime_above_rZero hk
  have hr2 : 2 ≤ rZero k := two_le_rZero hk10k
  have hchain : (p : ℝ) ^ (p - rZero k) * ((rZero k : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ≤
      (Nat.canonicalVanDerWaerden k : ℝ) :=
    canonicalVanDerWaerden_chain_lower hk10 hr2 hr_lt_p.le hp hp_hi
  have hchain_pos : 0 ≤ (p : ℝ) ^ (p - rZero k) * ((rZero k : ℝ) ^ (k - 1) / (16 * (k : ℝ))) := by
    positivity
  have hroot := Real.rpow_le_rpow hchain_pos hchain (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
  have hdiv_root := div_le_div_of_nonneg_right hroot hk_pos.le
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr_pos : 0 < (rZero k : ℝ) := by exact_mod_cast (by omega : 0 < rZero k)
  have h16k_pos : 0 < 16 * (k : ℝ) := by positivity
  have hrhs_decomp :
      ((p : ℝ) ^ (p - rZero k) * ((rZero k : ℝ) ^ (k - 1) / (16 * (k : ℝ)))) ^
          ((1 : ℝ) / (k : ℝ)) / (k : ℝ) =
        (16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) *
          (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) *
          ((p : ℝ) ^ (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) / (k : ℝ)) := by
    have hpow_p : ((p : ℝ) ^ (p - rZero k)) ^ ((1 : ℝ) / (k : ℝ)) =
        (p : ℝ) ^ (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (p : ℝ) (p - rZero k), ← Real.rpow_mul hp_pos.le,
        Nat.cast_sub hr_lt_p.le]
      ring_nf
    have hpow_r : ((rZero k : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) =
        (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (rZero k : ℝ) (k - 1), ← Real.rpow_mul hr_pos.le,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring_nf
    have hpow_16k : ((16 * (k : ℝ))⁻¹) ^ ((1 : ℝ) / (k : ℝ)) =
        (16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_neg_one (16 * (k : ℝ)), ← Real.rpow_mul h16k_pos.le]
      ring_nf
    rw [Real.mul_rpow (by positivity) (by positivity),
      div_eq_mul_inv ((rZero k : ℝ) ^ (k - 1)) (16 * (k : ℝ)),
      Real.mul_rpow (by positivity) (by positivity), hpow_p, hpow_r, hpow_16k]
    ring
  have hf1 := factor1_lower hk10k
  have hf2 := factor2_lower hk10k
  have hf3 := factor3_lower hk10k hp.two_le hp_lo
  have hlog_small : 4 * Real.log k / (k : ℝ) ≤ 1 := by
    have hlt := real_log_lt_div_fifty hkx
    rw [div_le_one hk_pos]
    linarith
  have h1a_nonneg : 0 ≤ 1 - 2 * Real.log k / (k : ℝ) := by
    have h24 : 2 * Real.log k / (k : ℝ) ≤ 4 * Real.log k / (k : ℝ) := by
      rw [mul_div_assoc 2, mul_div_assoc 4]
      nlinarith [div_nonneg hlog_pos.le hk_pos.le]
    linarith
  have h12a_nonneg : 0 ≤ 1 - 4 * Real.log k / (k : ℝ) := by linarith
  have h1b_nonneg : 0 ≤ 1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k :=
    one_sub_three_rpow_log_nonneg hk10k
  have hprod_12 :
      ((k : ℝ) / Real.log k) * (1 - 4 * Real.log k / (k : ℝ)) ≤
        (16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) * (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    have hsq_eq : (1 - 2 * Real.log k / (k : ℝ)) ^ (2 : ℕ) =
        1 - 4 * Real.log k / (k : ℝ) + (2 * Real.log k / (k : ℝ)) ^ (2 : ℕ) := by ring
    have hsq : 1 - 4 * Real.log k / (k : ℝ) ≤ (1 - 2 * Real.log k / (k : ℝ)) ^ (2 : ℕ) := by
      linarith [sq_nonneg (2 * Real.log k / (k : ℝ))]
    calc
      ((k : ℝ) / Real.log k) * (1 - 4 * Real.log k / (k : ℝ))
        ≤ ((k : ℝ) / Real.log k) * (1 - 2 * Real.log k / (k : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg hk_pos.le hlog_pos.le)
      _ = (1 - 2 * Real.log k / (k : ℝ)) *
            (((k : ℝ) / Real.log k) * (1 - 2 * Real.log k / (k : ℝ))) := by ring
      _ ≤ (16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) * (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) :=
            mul_le_mul hf1 hf2 (by positivity) (by positivity)
  have hprod_123 :
      (1 / Real.exp 1) * (1 - (4 * Real.log k / (k : ℝ) +
          3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) * ((k : ℝ) / Real.log k) ≤
        ((16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) * (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ))) *
          ((p : ℝ) ^ (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) / (k : ℝ)) := by
    have hdrop :
        1 - (4 * Real.log k / (k : ℝ) + 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) ≤
          (1 - 4 * Real.log k / (k : ℝ)) * (1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) := by
      have hpos_m : 0 ≤ (4 * Real.log k / (k : ℝ)) * (3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) :=
        by positivity
      linarith
    calc
      (1 / Real.exp 1) * (1 - (4 * Real.log k / (k : ℝ) +
          3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) * ((k : ℝ) / Real.log k)
        ≤ (1 / Real.exp 1) * ((1 - 4 * Real.log k / (k : ℝ)) *
            (1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) * ((k : ℝ) / Real.log k) := by
            gcongr
      _ = (((k : ℝ) / Real.log k) * (1 - 4 * Real.log k / (k : ℝ))) *
            ((1 / Real.exp 1) * (1 - 3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) := by ring
      _ ≤ ((16 * (k : ℝ)) ^ (-(1 : ℝ) / (k : ℝ)) * (rZero k : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ))) *
            ((p : ℝ) ^ (((p : ℝ) - (rZero k : ℝ)) / (k : ℝ)) / (k : ℝ)) :=
            mul_le_mul hprod_12 hf3 (by positivity) (by positivity)
  have hlhs_eq :
      (1 / Real.exp 1 - mainError k) * ((k : ℝ) / Real.log k) =
        (1 / Real.exp 1) * (1 - (4 * Real.log k / (k : ℝ) +
          3 * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k)) * ((k : ℝ) / Real.log k) := by
    dsimp [mainError]
    ring
  rw [hlhs_eq]
  exact hprod_123.trans (hrhs_decomp ▸ hdiv_root)

/-- **Main theorem (Theorem 1.1, Equation (1.1))**: there exists an absolute constant `k₀ ≥ 2` and
an error function `ε : ℕ → ℝ` with `ε(k) = O(k^(-0.475) log k)` and `ε(k) → 0` as `k → ∞` such
that for every `k ≥ k₀`, `H(k)^(1 / k) / k ≥ (1 / e - ε(k)) * (k / log k)`. -/
theorem main_theorem :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∃ ε : ℕ → ℝ,
      (∀ k : ℕ, k₀ ≤ k → (1 / Real.exp 1 - ε k) * ((k : ℝ) / Real.log k) ≤
        (Nat.canonicalVanDerWaerden k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ)) ∧
      ε =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-0.475 : ℝ) * Real.log k) ∧
      Tendsto ε atTop (nhds 0) :=
  ⟨kZero, two_le_kZero, mainError, fun _ hk ↦ main_theorem_explicit hk,
    mainError_isBigO, tendsto_mainError⟩

/-! #### Corollary 1.2 from Bertrand's postulate

The divergence `H(k)^(1/k) / k → ∞` needs only a prime `p` with `(k - 1) / 2 < p ≤ k - 1`
(Bertrand's postulate, `Nat.exists_prime_lt_and_le_two_mul`) fed into
`canonicalVanDerWaerden_chain_lower`, which gives `H(k)^(1/k) / k ≥ C * k^0.1` for `k ≥ 10000`.
This keeps Corollary 1.2 free of the Baker–Harman–Pintz megatheorem, which only the explicit
rate of Theorem 1.1 needs. -/

/-- Bertrand's postulate in the form used here: for `k ≥ 3` there is a prime `p` with
`(k - 1) / 2 < p ≤ k - 1`. -/
private theorem exists_bertrand_prime_half {k : ℕ} (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (k - 1) / 2 < p ∧ p ≤ k - 1 := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ((k - 1) / 2) (by omega)
  exact ⟨p, hp, hlt, by omega⟩

/-- `log x ≤ 10 * x ^ 0.1` for `x ≥ 0`. -/
private lemma log_le_ten_rpow_tenth' {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 10 * x ^ (0.1 : ℝ) := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 0.1)
  calc Real.log x ≤ x ^ (0.1 : ℝ) / 0.1 := h
    _ = 10 * x ^ (0.1 : ℝ) := by ring

/-- The polynomial lower bound behind the divergence: for `k ≥ 10000`,
`(1 / 4) ^ 0.3 * (1 / 20) ^ 0.9 / 16 ^ 0.01 * k ^ 0.1 ≤ H(k) ^ (1 / k) / k`. -/
private theorem rpow_tenth_le_canonicalVanDerWaerden_root {k : ℕ} (hk : 10000 ≤ k) :
    ((1 / 4 : ℝ) ^ (0.3 : ℝ) * (1 / 20 : ℝ) ^ (0.9 : ℝ) / (16 : ℝ) ^ (0.01 : ℝ)) *
        (k : ℝ) ^ (0.1 : ℝ) ≤
      (Nat.canonicalVanDerWaerden k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ) := by
  -- the Bertrand prime and the color count
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := exists_bertrand_prime_half (k := k) (by omega)
  have hkR : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog_le : Real.log k ≤ 10 * (k : ℝ) ^ (0.1 : ℝ) := log_le_ten_rpow_tenth' hk_pos.le
  have hlog_gt : (9 : ℝ) < Real.log k := by
    rw [Real.lt_log_iff_exp_lt hk_pos]
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he9 : Real.exp 9 = (Real.exp 1) ^ (9 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (Real.exp 1) ^ (9 : ℕ) < (2.7182818286 : ℝ) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by omega)
    have hnum : (2.7182818286 : ℝ) ^ (9 : ℕ) < 10000 := by norm_num
    linarith
  have hk09 : (k : ℝ) ^ (0.9 : ℝ) * (k : ℝ) ^ (0.1 : ℝ) = (k : ℝ) := by
    rw [← Real.rpow_add hk_pos]; norm_num
  have hk09_big : (20 : ℝ) ≤ (k : ℝ) ^ (0.9 : ℝ) := by
    have hs : Real.sqrt 10000 = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h100 : (100 : ℝ) ≤ Real.sqrt (k : ℝ) := hs ▸ Real.sqrt_le_sqrt hkR
    have hhalf : Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ (0.9 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    linarith
  have hdiv : (k : ℝ) ^ (0.9 : ℝ) / 10 ≤ (k : ℝ) / Real.log k := by
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    calc (k : ℝ) ^ (0.9 : ℝ) * Real.log k
        ≤ (k : ℝ) ^ (0.9 : ℝ) * (10 * (k : ℝ) ^ (0.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (k : ℝ) * 10 := by
          rw [show (k : ℝ) ^ (0.9 : ℝ) * (10 * (k : ℝ) ^ (0.1 : ℝ)) =
            10 * ((k : ℝ) ^ (0.9 : ℝ) * (k : ℝ) ^ (0.1 : ℝ)) by ring, hk09]
          ring
  -- the color count r = ⌊k / log k⌋ (the paper's `rZero`, which is not exposed to importers)
  set r : ℕ := ⌊(k : ℝ) / Real.log k⌋₊ with hr_def
  have hr2 : 2 ≤ r := by
    have h2 : (2 : ℕ) ≤ ⌊(k : ℝ) / Real.log k⌋₊ :=
      Nat.le_floor (by exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) / Real.log k by linarith))
    rw [← hr_def] at h2
    exact h2
  have hr_le : (r : ℝ) ≤ (k : ℝ) / Real.log k := by
    have h := Nat.floor_le (div_nonneg hk_pos.le hlog_pos.le)
    rw [← hr_def] at h
    exact h
  have hr_ge : (k : ℝ) / Real.log k - 1 ≤ (r : ℝ) := by
    have h := Nat.lt_floor_add_one ((k : ℝ) / Real.log k)
    rw [← hr_def] at h
    linarith
  have hr_le_ninth : (r : ℝ) ≤ (k : ℝ) / 9 := by
    refine hr_le.trans ?_
    rw [div_le_div_iff₀ hlog_pos (by norm_num)]
    nlinarith
  have hp_loR : (k : ℝ) / 2 - 1 ≤ (p : ℝ) := by
    have h : (k - 1) / 2 + 1 ≤ p := hp_lo
    have h2 : (k : ℝ) / 2 - 1 ≤ (((k - 1) / 2 + 1 : ℕ) : ℝ) := by
      have : (k - 1) ≤ 2 * ((k - 1) / 2) + 1 := by omega
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h3 : ((k - 1 : ℕ) : ℝ) ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      push_cast
      linarith
    exact h2.trans (by exact_mod_cast h)
  have hrp : r ≤ p := by
    have : (r : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast this
  -- the paper's chain bound, then the `1 / k`-th root
  have hchain := canonicalVanDerWaerden_chain_lower (k := k) (p := p) (r := r) (by omega) hr2 hrp
    hp hp_hi
  set a : ℝ := 1 / (k : ℝ) with ha
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 0.01 := by
    rw [ha, div_le_iff₀ hk_pos]
    linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_trans (by norm_num) hr2 : 1 ≤ r)
  have hroot := Real.rpow_le_rpow (by positivity) hchain ha_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity)] at hroot
  -- factor 1: (p ^ (p - r)) ^ a ≥ (1 / 4) ^ 0.3 * k ^ 0.3
  have hA : (1 / 4 : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.3 : ℝ) ≤ ((p : ℝ) ^ (p - r)) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have he : (0.3 : ℝ) ≤ ((p - r : ℕ) : ℝ) * a := by
      rw [Nat.cast_sub hrp, ha, mul_one_div, le_div_iff₀ hk_pos]
      linarith
    calc (1 / 4 : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.3 : ℝ)
        = ((k : ℝ) / 4) ^ (0.3 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) hk_pos.le]
          congr 1
          ring
      _ ≤ (p : ℝ) ^ (0.3 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ (p : ℝ) ^ (((p - r : ℕ) : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hp1 he
  -- factor 2: (r ^ (k - 1)) ^ a ≥ (1 / 20) ^ 0.9 * k ^ 0.81
  have hr_lo : (k : ℝ) ^ (0.9 : ℝ) / 20 ≤ (r : ℝ) := by linarith
  have hB : (1 / 20 : ℝ) ^ (0.9 : ℝ) * (k : ℝ) ^ (0.81 : ℝ) ≤ ((r : ℝ) ^ (k - 1)) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have he : (0.9 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * a := by
      rw [Nat.cast_sub (by omega), ha, mul_one_div, le_div_iff₀ hk_pos]
      push_cast
      linarith
    calc (1 / 20 : ℝ) ^ (0.9 : ℝ) * (k : ℝ) ^ (0.81 : ℝ)
        = ((k : ℝ) ^ (0.9 : ℝ) / 20) ^ (0.9 : ℝ) := by
          rw [show (k : ℝ) ^ (0.9 : ℝ) / 20 = (1 / 20) * (k : ℝ) ^ (0.9 : ℝ) by ring,
            Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk_pos.le]
          norm_num
      _ ≤ (r : ℝ) ^ (0.9 : ℝ) := Real.rpow_le_rpow (by positivity) hr_lo (by norm_num)
      _ ≤ (r : ℝ) ^ (((k - 1 : ℕ) : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le hr1 he
  -- factor 3: (16 k) ^ a ≤ 16 ^ 0.01 * k ^ 0.01
  have hD : (16 * (k : ℝ)) ^ a ≤ (16 : ℝ) ^ (0.01 : ℝ) * (k : ℝ) ^ (0.01 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hk_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ha_le
  -- assemble
  have hk_pow : (k : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.81 : ℝ) =
      (k : ℝ) ^ (0.1 : ℝ) * (k : ℝ) ^ (0.01 : ℝ) * (k : ℝ) := by
    have h : (k : ℝ) ^ (0.1 : ℝ) * (k : ℝ) ^ (0.01 : ℝ) * (k : ℝ) =
        (k : ℝ) ^ ((0.1 : ℝ) + 0.01 + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_add hk_pos, Real.rpow_one]
    rw [h, ← Real.rpow_add hk_pos]
    norm_num
  have h16 : (0 : ℝ) < (16 : ℝ) ^ (0.01 : ℝ) := by positivity
  have hk001 : (0 : ℝ) < (k : ℝ) ^ (0.01 : ℝ) := by positivity
  have hk01 : (0 : ℝ) < (k : ℝ) ^ (0.1 : ℝ) := by positivity
  have key : (k : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.81 : ℝ) / (k : ℝ) ^ (0.01 : ℝ) / (k : ℝ) =
      (k : ℝ) ^ (0.1 : ℝ) := by
    rw [hk_pow, div_div, mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  calc ((1 / 4 : ℝ) ^ (0.3 : ℝ) * (1 / 20 : ℝ) ^ (0.9 : ℝ) / (16 : ℝ) ^ (0.01 : ℝ)) *
        (k : ℝ) ^ (0.1 : ℝ)
      = ((1 / 4 : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.3 : ℝ)) *
          ((1 / 20 : ℝ) ^ (0.9 : ℝ) * (k : ℝ) ^ (0.81 : ℝ)) /
          ((16 : ℝ) ^ (0.01 : ℝ) * (k : ℝ) ^ (0.01 : ℝ)) / (k : ℝ) := by
        rw [show ((1 / 4 : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.3 : ℝ)) *
            ((1 / 20 : ℝ) ^ (0.9 : ℝ) * (k : ℝ) ^ (0.81 : ℝ)) /
            ((16 : ℝ) ^ (0.01 : ℝ) * (k : ℝ) ^ (0.01 : ℝ)) / (k : ℝ) =
            (1 / 4 : ℝ) ^ (0.3 : ℝ) * (1 / 20 : ℝ) ^ (0.9 : ℝ) / (16 : ℝ) ^ (0.01 : ℝ) *
            ((k : ℝ) ^ (0.3 : ℝ) * (k : ℝ) ^ (0.81 : ℝ) / (k : ℝ) ^ (0.01 : ℝ) / (k : ℝ)) by
          ring, key]
    _ ≤ ((p : ℝ) ^ (p - r)) ^ a * ((r : ℝ) ^ (k - 1)) ^ a / (16 * (k : ℝ)) ^ a / (k : ℝ) := by
        gcongr
    _ ≤ (Nat.canonicalVanDerWaerden k : ℝ) ^ a / (k : ℝ) := by
        rw [mul_div_assoc]
        gcongr

/-- **Resolution of Erdős Problem #190 (Corollary 1.2)**:
`lim_{k → ∞} H(k)^(1 / k) / k = ∞`.
Proved here from Bertrand's postulate (see above), not via the explicit rate of Theorem 1.1. -/
theorem resolution_erdos_problem_190 :
    Tendsto (fun k : ℕ ↦
      (Nat.canonicalVanDerWaerden k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ)) atTop atTop := by
  set C : ℝ := (1 / 4 : ℝ) ^ (0.3 : ℝ) * (1 / 20 : ℝ) ^ (0.9 : ℝ) / (16 : ℝ) ^ (0.01 : ℝ)
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (0.1 : ℝ) ≤
      (Nat.canonicalVanDerWaerden k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ) :=
    (eventually_ge_atTop 10000).mono fun _ hk ↦ rpow_tenth_le_canonicalVanDerWaerden_root hk
  have htop : Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ (0.1 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hC
  exact tendsto_atTop_mono' atTop hev htop

/-! ### 5. Section 4 Remarks: Fixed-`r` EL Ratio, `R(r₀)` Optimization, and Effective Form -/

/-- **Remark (Section 4.1)**: directly applying the Erdős–Lovász bound at `r = k - 1`
without BCT iteration yields a bounded ratio converging to `1` as `k → ∞` (hence does not give
divergence of `H(k)^(1 / k) / k`). -/
theorem fixed_r_erdos_lovasz_ratio_tendsto :
    Tendsto (fun k : ℕ ↦
      (((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) / (k : ℝ))
      atTop (nhds 1) := by
  have hev_upper : ∀ᶠ k : ℕ in atTop,
      (((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) / (k : ℝ) ≤ 1 := by
    rw [eventually_atTop]
    refine ⟨2, fun k hk ↦ ?_⟩
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    have hbase : (k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ)) ≤ (k : ℝ) ^ k := by
      have h1 : (k - 1 : ℝ) ^ (k - 1) ≤ (k : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ hk1_nn (by linarith) _
      have h2 : (k : ℝ) ^ (k - 1) ≤ (k : ℝ) ^ k :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (Nat.sub_le k 1)
      have h3 : (k : ℝ) ^ k / (16 * (k : ℝ)) ≤ (k : ℝ) ^ k :=
        div_le_self (by positivity) (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
      exact (div_le_div_of_nonneg_right (h1.trans h2) (by positivity)).trans h3
    have hroot : ((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) ≤ (k : ℝ) := by
      calc
        ((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ^ ((1 : ℝ) / (k : ℝ))
          ≤ ((k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
              Real.rpow_le_rpow (div_nonneg (pow_nonneg hk1_nn _) (by positivity)) hbase
                (by positivity)
        _ = (k : ℝ) := by
            rw [← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_mul hk_pos.le]
            have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
            rw [this, Real.rpow_one]
    exact (div_le_one hk_pos).mpr hroot
  have hlower_lim : Tendsto (fun k : ℕ ↦
      (1 - 1 / (k : ℝ)) * Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ 1 - 1 / (k : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
    have hlog_zero : Tendsto (fun k : ℕ ↦ -Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ -(16 * (k : ℝ) ^ (-0.9 : ℝ) + 20 * (k : ℝ) ^ (-0.9 : ℝ)))
          atTop (nhds 0) := by
        have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.9)).comp
          tendsto_natCast_atTop_atTop
        simpa using ((hr.const_mul 16).add (hr.const_mul 20)).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
      · rw [eventually_atTop]
        refine ⟨1, fun k hk ↦ ?_⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk_pos : 0 < (k : ℝ) := by linarith
        have hlog16 : Real.log (16 * (k : ℝ) ^ (2 : ℕ)) =
            Real.log 16 + 2 * Real.log (k : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          ring
        have hlog16_le : Real.log 16 ≤ 16 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlogk_le : Real.log k ≤ 10 * (k : ℝ) ^ (0.1 : ℝ) := log_le_ten_rpow_tenth hk1
        have hdiv1 : 16 / (k : ℝ) ≤ 16 * (k : ℝ) ^ (-0.9 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
            (by norm_num)
        have hdiv2 : 2 * Real.log k / (k : ℝ) ≤ 20 * (k : ℝ) ^ (-0.9 : ℝ) := by
          calc
            2 * Real.log k / (k : ℝ) ≤ 2 * (10 * (k : ℝ) ^ (0.1 : ℝ)) / (k : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogk_le (by norm_num))
                  hk_pos.le
            _ = 20 * ((k : ℝ) ^ (0.1 : ℝ) / (k : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 20 * (k : ℝ) ^ (-0.9 : ℝ) := by
                rw [← Real.rpow_sub hk_pos 0.1 1]; norm_num
        have h16 : Real.log 16 / (k : ℝ) ≤ 16 / (k : ℝ) :=
          div_le_div_of_nonneg_right hlog16_le hk_pos.le
        have hsplit : -(Real.log 16 + 2 * Real.log (k : ℝ)) / (k : ℝ) =
            -(Real.log 16 / (k : ℝ) + 2 * Real.log (k : ℝ) / (k : ℝ)) := by ring
        rw [hlog16, hsplit]
        linarith
      · rw [eventually_atTop]
        refine ⟨1, fun k hk ↦ ?_⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog_nn : 0 ≤ Real.log (16 * (k : ℝ) ^ (2 : ℕ)) :=
          Real.log_nonneg (by nlinarith)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hsub' : Tendsto (fun k : ℕ ↦ 1 - 1 / (k : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using hsub
    have hexp' :
        Tendsto (fun k : ℕ ↦ Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)))
          atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hlog_zero
    simpa only [mul_one] using hsub'.mul hexp'
  have hev_lower : ∀ᶠ k : ℕ in atTop,
      (1 - 1 / (k : ℝ)) * Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)) ≤
        (((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) ^ ((1 : ℝ) / (k : ℝ))) / (k : ℝ) := by
    rw [eventually_atTop]
    refine ⟨2, fun k hk ↦ ?_⟩
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : 0 < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    have hbase : (k - 1 : ℝ) ^ k / (16 * (k : ℝ) ^ (2 : ℕ)) ≤
        (k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ)) := by
      have h1 : (k - 1 : ℝ) ^ k = (k - 1 : ℝ) ^ (k - 1) * (k - 1 : ℝ) := by
        rw [← pow_succ (k - 1 : ℝ) (k - 1), Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [h1]
      have h2 : (k - 1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
      calc
        (k - 1 : ℝ) ^ (k - 1) * (k - 1 : ℝ) / (16 * (k : ℝ) ^ (2 : ℕ))
          = ((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) * ((k - 1 : ℝ) / (k : ℝ)) := by
              rw [sq]; field_simp [hk_pos.ne']
        _ ≤ ((k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg (pow_nonneg hk1_pos.le _) (by positivity))
        _ = (k - 1 : ℝ) ^ (k - 1) / (16 * (k : ℝ)) := mul_one _
    have hroot := Real.rpow_le_rpow (div_nonneg (pow_nonneg hk1_pos.le _) (by positivity)) hbase
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    have hlhs_eq :
        ((k - 1 : ℝ) ^ k / (16 * (k : ℝ) ^ (2 : ℕ))) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ) =
          (1 - 1 / (k : ℝ)) * Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)) := by
      have hpow1 : ((k - 1 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = (k - 1 : ℝ) := by
        rw [← Real.rpow_natCast (k - 1 : ℝ) k, ← Real.rpow_mul hk1_pos.le]
        have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
        rw [this, Real.rpow_one]
      have hpow2 : ((16 * (k : ℝ) ^ (2 : ℕ))⁻¹) ^ ((1 : ℝ) / (k : ℝ)) =
          Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)) := by
        rw [← Real.rpow_neg_one (16 * (k : ℝ) ^ (2 : ℕ)),
          ← Real.rpow_mul (by positivity : 0 ≤ 16 * (k : ℝ) ^ (2 : ℕ)),
          Real.rpow_def_of_pos (by positivity)]
        ring_nf
      rw [div_eq_mul_inv ((k - 1 : ℝ) ^ k) (16 * (k : ℝ) ^ (2 : ℕ)),
        Real.mul_rpow (by positivity) (by positivity), hpow1, hpow2]
      have hsub_eq : (k - 1 : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by field_simp [hk_pos.ne']
      rw [show (k - 1 : ℝ) * Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)) / (k : ℝ) =
          ((k - 1 : ℝ) / (k : ℝ)) * Real.exp (-Real.log (16 * (k : ℝ) ^ (2 : ℕ)) / (k : ℝ)) by
        ring, hsub_eq]
    exact hlhs_eq ▸ div_le_div_of_nonneg_right hroot hk_pos.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds hev_lower hev_upper

/-- Method-limit function `R(r₀) := r₀ * exp(-r₀ log k / k)` from Section 4.2, Equation (4.1). -/
noncomputable def rZeroRate (k r₀ : ℝ) : ℝ :=
  r₀ * Real.exp (-r₀ * Real.log k / k)

/-- Global upper bound `R(r₀) ≤ k / (e * log k)` for `1 < k` and `r₀ > 0` (Section 4.2). -/
theorem rZeroRate_le_opt {k r₀ : ℝ} (hk : 1 < k) (hr₀ : 0 < r₀) :
    rZeroRate k r₀ ≤ k / (Real.exp 1 * Real.log k) := by
  have hk_pos : 0 < k := by linarith
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  let x : ℝ := r₀ * Real.log k / k
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h2 : x * Real.exp (-x) ≤ Real.exp (-1) := by
    calc
      x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hr₀_eq : rZeroRate k r₀ = (k / Real.log k) * (x * Real.exp (-x)) := by
    dsimp [rZeroRate, x]
    have heq : -r₀ * Real.log k / k = -(r₀ * Real.log k / k) := by ring
    rw [heq]
    field_simp [hlog_pos.ne', hk_pos.ne']
  rw [hr₀_eq]
  calc
    (k / Real.log k) * (x * Real.exp (-x))
      ≤ (k / Real.log k) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hk_pos.le hlog_pos.le)
    _ = k / (Real.exp 1 * Real.log k) := by
        rw [Real.exp_neg]
        field_simp [hlog_pos.ne', (Real.exp_pos 1).ne']

/-- Optimizer `r₀ = k / log k` attains `R(k / log k) = k / (e * log k)` (Section 4.2). -/
theorem rZeroRate_opt {k : ℝ} (hk : 1 < k) :
    rZeroRate k (k / Real.log k) = k / (Real.exp 1 * Real.log k) := by
  have hk_pos : 0 < k := by linarith
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  dsimp [rZeroRate]
  have heq : -(k / Real.log k) * Real.log k / k = -1 := by
    field_simp [hlog_pos.ne', hk_pos.ne']
  rw [heq, Real.exp_neg]
  field_simp [hlog_pos.ne', (Real.exp_pos 1).ne']

/-- Uniqueness of the optimizer (Section 4.2): for `1 < k` and `0 < r₀`,
`R(r₀) = k / (e * log k)` if and only if `r₀ = k / log k`. -/
theorem rZeroRate_eq_opt_iff {k r₀ : ℝ} (hk : 1 < k) (hr₀ : 0 < r₀) :
    rZeroRate k r₀ = k / (Real.exp 1 * Real.log k) ↔ r₀ = k / Real.log k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rZeroRate_opt hk⟩
  have hk_pos : 0 < k := by linarith
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  let x : ℝ := r₀ * Real.log k / k
  have hx_eq : x = 1 := by
    by_contra hne
    have hlt : x < Real.exp (x - 1) := by
      have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      linarith
    have h2 : x * Real.exp (-x) < Real.exp (-1) := by
      calc
        x * Real.exp (-x) < Real.exp (x - 1) * Real.exp (-x) :=
            mul_lt_mul_of_pos_right hlt (Real.exp_pos (-x))
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    have hr₀_eq : rZeroRate k r₀ = (k / Real.log k) * (x * Real.exp (-x)) := by
      dsimp [rZeroRate, x]
      have heq : -r₀ * Real.log k / k = -(r₀ * Real.log k / k) := by ring
      rw [heq]
      field_simp [hlog_pos.ne', hk_pos.ne']
    have hstrict : rZeroRate k r₀ < k / (Real.exp 1 * Real.log k) := by
      rw [hr₀_eq]
      calc
        (k / Real.log k) * (x * Real.exp (-x))
          < (k / Real.log k) * Real.exp (-1) :=
              mul_lt_mul_of_pos_left h2 (div_pos hk_pos hlog_pos)
        _ = k / (Real.exp 1 * Real.log k) := by
              rw [Real.exp_neg]
              field_simp [hlog_pos.ne', (Real.exp_pos 1).ne']
    exact hstrict.ne h
  have hmul : r₀ * Real.log k = k := by
    have : r₀ * Real.log k / k = 1 := hx_eq
    rwa [div_eq_one_iff_eq hk_pos.ne'] at this
  exact (eq_div_iff hlog_pos.ne').mpr hmul

/-- **Effective explicit-constant form (Section 4.4)**: there exist explicit constants
`C, C' > 0` and `K ≥ 2` such that for all `k ≥ max kBHP K`,
`H(k)^(1 / k) / k ≥ (1 / e - C * k^(-0.475) log k - C' * log k / k) * (k / log k)`. -/
theorem effective_main_theorem :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, max kBHP K ≤ k →
      (1 / Real.exp 1 - C * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k -
          C' * (Real.log k / (k : ℝ))) * ((k : ℝ) / Real.log k) ≤
        (Nat.canonicalVanDerWaerden k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (k : ℝ) := by
  refine ⟨3 / Real.exp 1, 4 / Real.exp 1, by positivity, by positivity, 10000, by omega,
    fun k hk ↦ ?_⟩
  have hk_k₀ : kZero ≤ k := hk
  have hmain := main_theorem_explicit hk_k₀
  have hcoeff :
      1 / Real.exp 1 - (3 / Real.exp 1) * (k : ℝ) ^ (-0.475 : ℝ) * Real.log k -
          (4 / Real.exp 1) * (Real.log k / (k : ℝ)) =
        1 / Real.exp 1 - mainError k := by
    dsimp [mainError]
    ring
  rwa [hcoeff]

end Papers.arxiv_2604_20588
