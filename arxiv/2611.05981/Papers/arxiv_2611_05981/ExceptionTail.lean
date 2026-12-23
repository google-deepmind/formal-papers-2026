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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for exceptional clauses in Lemma 7.7(ii)

Once the endpoint is far from the starting assignment, the union bound over
the possible true literal gives a small mean for the number of exceptional
clauses. A Chernoff estimate on the Poisson measure then gives the desired
failure probability at the repair threshold.
-/

namespace Papers.arxiv_2611_05981

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n k m d : ℕ} {ρ : ℝ} {μ : ℝ≥0}

/-- A count from a Poisson law has exponential moment `exp (μ * (exp t - 1))`. -/
private theorem poisson_mgf (μ : ℝ≥0) (t : ℝ) :
    Integrable (fun j : ℕ => Real.exp (t * j)) (poissonMeasure μ) ∧
      mgf (fun j : ℕ => (j : ℝ)) (poissonMeasure μ) t = Real.exp (μ * (Real.exp t - 1)) := by
  have hs : HasSum (fun j : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ j / j.factorial *
      Real.exp (t * j)) (Real.exp (μ * (Real.exp t - 1))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((μ : ℝ) * Real.exp t)).mul_left
      (Real.exp (-(μ : ℝ))) using 1
    · funext j
      rw [mul_comm t, Real.exp_nat_mul, mul_pow]
      ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
  have hi : Integrable (fun j : ℕ => Real.exp (t * j)) (poissonMeasure μ) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hs.summable
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique hs⟩

/-- The Poisson upper tail used in Lemma 7.7(ii), for arbitrary real threshold
`s > 0` and positive upper bound `a` on the mean. -/
theorem poisson_tail {a s : ℝ} (hμ : (μ : ℝ) ≤ a) (ha : 0 < a) (hs : 0 < s) :
    (poissonMeasure μ).real {j : ℕ | s < (j : ℝ)} ≤ (Real.exp 1 * a / s) ^ s := by
  rcases le_total s a with h | h
  · refine measureReal_le_one.trans (Real.one_le_rpow ?_ hs.le)
    rw [le_div_iff₀ hs, one_mul]
    exact h.trans (le_mul_of_one_le_left ha.le (Real.one_le_exp_iff.mpr zero_le_one))
  have ht := Real.log_nonneg ((one_le_div ha).mpr h)
  obtain ⟨hi, he⟩ := poisson_mgf μ (Real.log (s / a))
  have hc := measure_ge_le_exp_mul_mgf (X := (fun j : ℕ => (j : ℝ))) s ht hi
  have hsub : {j : ℕ | s < (j : ℝ)} ⊆ {j : ℕ | s ≤ (j : ℝ)} :=
    fun j hj => (show s < (j : ℝ) from hj).le
  refine (measureReal_mono hsub).trans (hc.trans ?_)
  rw [he, ← Real.exp_add, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp,
    Real.exp_log (by positivity), Real.log_div hs.ne' ha.ne',
    Real.log_div (by positivity) hs.ne', Real.log_mul (by positivity) ha.ne', Real.log_exp]
  have hm := mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr ((one_le_div ha).mpr h))
  rw [mul_sub a, mul_div_cancel₀ _ ha.ne'] at hm
  linarith

/-- The power in the probability for a single position is at most `ρ ^ 6`. -/
theorem exception_distance_power (hk : 4 ≤ k) (hn : 0 < n) (hρ : 0 < ρ)
    (hd : 8 * Real.log (1 / ρ) * n / k ≤ (d : ℝ)) (hdn : d ≤ n) :
    (1 - (d : ℝ) / n) ^ (k - 1) ≤ ρ ^ 6 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hsub := sub_nonneg.mpr ((div_le_one hn').mpr (Nat.cast_le.mpr hdn))
  have hexp : 1 - (d : ℝ) / n ≤ Real.exp (-(d : ℝ) / n) := by
    rw [sub_eq_add_neg, ← neg_div, add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ hsub hexp _).trans ?_
  rw [← Real.exp_nat_mul]
  conv_rhs => rw [← Real.exp_log hρ, ← Real.exp_nat_mul]
  rw [Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat,
    ← mul_div_assoc, div_le_iff₀ hn']
  rw [one_div, Real.log_inv, div_le_iff₀ hk0] at hd
  have hscale : (6 : ℝ) * k ≤ 8 * ((k : ℝ) - 1) := by linarith
  linarith only [hd, mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- After the distance estimate in Lemma 7.7(ii), the union bound over the possible
position of a true literal gives this upper bound on the mean. -/
theorem exception_mean (hk : 4 ≤ k) (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ))
    (hm : m ≤ 2 ^ k * n) (hd : 8 * Real.log (1 / ρ) * n / k ≤ (d : ℝ)) (hdn : d ≤ n) :
    (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ * k * (1 - (d : ℝ) / n) ^ (k - 1) ≤ ρ ^ 5 * n := by
  by_cases hn : n = 0
  · subst n
    simp only [mul_zero, Nat.le_zero] at hm
    simp [hm]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmul := (le_div_iff₀' hk0).mp hρk
  have hm' : (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ n := by
    rw [← div_eq_mul_inv, div_le_iff₀' (by positivity)]
    exact_mod_cast hm
  calc
    _ ≤ (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ * k * ρ ^ 6 :=
      mul_le_mul_of_nonneg_left (exception_distance_power hk (Nat.pos_of_ne_zero hn) hρ hd hdn)
        (by positivity)
    _ ≤ (n : ℝ) * k * ρ ^ 6 := by gcongr
    _ = (k * ρ) * (ρ ^ 5 * (n : ℝ)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hmul

/-- The radius used throughout §7 meets the smallness condition on `ρ`. -/
theorem exception_radius (hk : 16 ≤ k) :
    0 < ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ ∧
      ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ ≤ 1 / k := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 := zero_lt_one.trans hk'
  have hc := Nat.ceil_pos.mpr (pow_pos (Real.log_pos hk') 6)
  rw [one_div]
  exact ⟨by positivity, inv_anti₀ hk0 (le_self_pow₀ hk'.le (by positivity))⟩

/-- At `s = ρ ^ 4 * n`, the power on the right of the Poisson bound is absorbed
by the error term for the distance estimate. -/
theorem exception_power (hk : 16 ≤ k) (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ)) :
    (Real.exp 1 * ρ) ^ (ρ ^ 4 * n : ℝ) ≤ Real.exp (-4 * ρ ^ 10 * n) := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall := hρk.trans (one_div_le_one_div_of_le (by positivity) hk')
  have he : Real.exp 1 * ρ ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have h3 := Real.exp_one_lt_three.le
    refine le_trans (b := (3 : ℝ) * (1 / 16) * 3) ?_ (by norm_num)
    exact mul_le_mul (mul_le_mul h3 hsmall hρ.le (by norm_num)) h3
      (Real.exp_pos _).le (by positivity)
  refine (Real.rpow_le_rpow (by positivity) he (by positivity)).trans ?_
  rw [← Real.exp_mul, Real.exp_le_exp]
  have hpow : ρ ^ 6 ≤ ρ := by
    simpa using pow_le_pow_of_le_one hρ.le (show ρ ≤ 1 by linarith) (show 1 ≤ 6 by decide)
  have h4 : 4 * ρ ^ 6 ≤ 1 := by linarith
  linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ ρ ^ 4 * n by positivity)]

/-- The conditional Poisson tail at the threshold in the proof of Theorem 1.1,
including the degenerate case of a zero mean. -/
theorem exception_tail (hk : 16 ≤ k) (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ))
    (hμ : (μ : ℝ) ≤ ρ ^ 5 * n) :
    (poissonMeasure μ).real {j : ℕ | ρ ^ 4 * n < (j : ℝ)} ≤ Real.exp (-4 * ρ ^ 10 * n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero, mul_zero, Real.exp_zero] using
      (measureReal_le_one (μ := poissonMeasure μ) (s := {j : ℕ | 0 < (j : ℝ)}))
  have hn' := Nat.pos_of_ne_zero hn
  refine (poisson_tail hμ (by positivity) (show 0 < ρ ^ 4 * n by positivity)).trans ?_
  rw [show Real.exp 1 * (ρ ^ 5 * n) / (ρ ^ 4 * n) = Real.exp 1 * ρ by field_simp]
  exact exception_power hk hρ hρk

/-- The same tail estimate from a factorial moment of any integer order at least
the threshold. This also applies when the exceptional clauses are counted by
successive deletions. -/
theorem exception_factorial_tail (hk : 16 ≤ k) (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ))
    {r : ℕ} (hr : ρ ^ 4 * n ≤ (r : ℝ)) :
    (ρ ^ 5 * n) ^ r / r.factorial ≤ Real.exp (-4 * ρ ^ 10 * n) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hρ' := hρk.trans (one_div_le_one_div_of_le zero_lt_one hk')
  rw [div_one] at hρ'
  have hp := Real.rpow_le_rpow_of_exponent_ge hρ hρ' hr
  rw [Real.rpow_natCast] at hp
  refine le_trans ?_ (exception_power hk hρ hρk)
  rw [show ρ ^ 5 * n = ρ * (ρ ^ 4 * n) by ring, mul_pow, mul_div_assoc,
    Real.mul_rpow (Real.exp_pos _).le hρ.le, ← Real.exp_mul, one_mul, mul_comm (Real.exp _)]
  exact mul_le_mul hp (Real.pow_div_factorial_le_exp _ (by positivity) r)
    (by positivity) (by positivity)

end

end Papers.arxiv_2611_05981
