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

public import Papers.arxiv_2611_05981.ConnectivityReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A factorial moment bound for Lemma 7.11(i)

The exponent is split into a constant multiple of the minimum count, and
a second term proportional to the size of the avoided set. Summing the
resulting geometric weights over the powerset loses only a small fraction
of the first term.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Connectivity
open scoped Topology

private theorem eventual_log_cost :
    ∀ᶠ k : ℕ in atTop, 1000000 * Real.log k ^ 27 ≤ -Real.log (3 / 5) * k := by
  have ht : Tendsto (fun k : ℕ ↦ 1000000 * Real.log k ^ 27 / k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_natCast,
      ← mul_div_assoc, mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop ((27 : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul 1000000)
  have hp : 0 < -Real.log (3 / 5) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  filter_upwards [ht.eventually_le_const hp, eventually_gt_atTop 0] with k h hk
  exact (div_le_iff₀ (by positivity)).mp h

private theorem eventual_mark_decay (q : ℕ → ℝ) (hq : ∀ k, 0 < q k)
    (hcost : ∀ᶠ k : ℕ in atTop, 1000000 * Real.log k ^ 27 ≤ -Real.log (q k) * k) :
    ∀ᶠ k : ℕ in atTop, q k ^ k ≤
      Real.exp (-12 + Real.log (repairScale k ^ 4) * (1024 * Real.log k ^ 20)) *
        repairScale k ^ 4 := by
  filter_upwards [hcost, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with k hc hk hl
  change 1 ≤ Real.log k at hl
  have hqk := hq k
  have hp := (repairScale_bounds hk).1
  have h : -Real.log (repairScale k ^ 4) ≤ 800 * Real.log k ^ 7 := by
    rw [Real.log_pow, Nat.cast_ofNat, repairScale, ite_eq_left hk, Real.log_inv, Real.log_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    have hceil := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ Real.log k ^ 6 by positivity)).le (zero_le_one.trans hl)
    linarith only [hceil, le_self_pow₀ hl (show (7 : ℕ) ≠ 0 by decide)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  linarith only [hc, h, mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log k ^ 20 by positivity),
    pow_le_pow_right₀ hl (show 7 ≤ 27 by decide), one_le_pow₀ hl (n := 27)]

/-- The two parts of the threshold pay the uniform and the size-dependent
portions of the probability estimate, respectively. -/
private theorem eventual_general_rate (q : ℕ → ℝ) (hq : ∀ k, 0 < q k)
    (hcost : ∀ᶠ k : ℕ in atTop, 1000000 * Real.log k ^ 27 ≤ -Real.log (q k) * k) :
    ∀ᶠ k : ℕ in atTop, ∀ (n m b r : ℕ), 0 < n → m ≤ 2 ^ k * n →
      max (repairScale k ^ 4 * n) (b / (1024 * Real.log k ^ 20)) ≤ (r : ℝ) →
      ((m : ℝ) * (q k ^ k / 2 ^ k)) ^ r / r.factorial ≤
        Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ b := by
  filter_upwards [eventual_mark_decay q hq hcost, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with k hc hk hl
  change 1 ≤ Real.log k at hl
  have hqk := hq k
  have hpos : 0 < Real.log k := zero_lt_one.trans_le hl
  obtain ⟨hp, _, hlt⟩ := repairScale_bounds hk
  intro n m b r _ hm hr
  obtain ⟨hbase, hb⟩ := max_le_iff.mp hr
  rw [div_le_iff₀ (by positivity)] at hb
  let C := -12 + Real.log (repairScale k ^ 4) * (1024 * Real.log k ^ 20)
  have hmean : m * (q k ^ k / 2 ^ k) ≤ Real.exp C * (repairScale k ^ 4 * n) := by
    calc
      _ ≤ 2 ^ k * (n : ℝ) * (q k ^ k / 2 ^ k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = q k ^ k * n := by field_simp
      _ ≤ _ := by
        rw [← mul_assoc (Real.exp C)]
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmean r)
    (by positivity : (0 : ℝ) ≤ r.factorial)).trans ?_
  rw [mul_pow, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp _ (by positivity) r) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, show (repairScale k ^ 4) ^ b =
    Real.exp (b * Real.log (repairScale k ^ 4)) by rw [Real.exp_nat_mul,
      Real.exp_log (by positivity)], ← Real.exp_add]
  apply Real.exp_monotone
  have hlog := Real.log_nonpos (by positivity) (pow_le_one₀ hp.le hlt.le (n := 4))
  unfold C
  linarith only [hbase, mul_le_mul_of_nonpos_right hb hlog]

/-- The two parts of the threshold pay the uniform and the size-dependent
portions of the probability estimate, respectively. -/
theorem eventual_blocked_rate :
    ∀ᶠ k : ℕ in atTop, ∀ (n m b r : ℕ), 0 < n → m ≤ 2 ^ k * n →
      max (repairScale k ^ 4 * n) (b / (1024 * Real.log k ^ 20)) ≤ (r : ℝ) →
      ((m : ℝ) * ((3 / 5) ^ k / 2 ^ k)) ^ r / r.factorial ≤
        Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ b :=
  eventual_general_rate (fun _ ↦ 3 / 5) (fun _ ↦ by norm_num) eventual_log_cost

/-- A width-dependent fraction of allowed roots still pays the entropy cost. -/
theorem eventual_thin_rate :
    ∀ᶠ k : ℕ in atTop, ∀ (n m b r : ℕ), 0 < n → m ≤ 2 ^ k * n →
      max (repairScale k ^ 4 * n) (b / (1024 * Real.log k ^ 20)) ≤ (r : ℝ) →
      ((m : ℝ) * (Real.exp (-(Real.log k ^ 32) / (4 * k)) ^ k / 2 ^ k)) ^ r / r.factorial ≤
        Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ b := by
  refine eventual_general_rate (fun k ↦ Real.exp (-(Real.log k ^ 32) / (4 * k)))
    (fun _ ↦ Real.exp_pos _) ?_
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4000000]
    with k hk hl
  change 4000000 ≤ Real.log k at hl
  rw [Real.log_exp, ← neg_div, neg_neg, ← mul_div_right_comm,
    show Real.log k ^ 32 * k / (4 * k) = Real.log k ^ 32 / 4 by field_simp]
  have h1 : 1 ≤ Real.log k := by linarith
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ Real.log k ^ 27 by positivity),
    pow_le_pow_right₀ h1 (show 28 ≤ 32 by decide)]

end

end Papers.arxiv_2611_05981.LocalRepair
