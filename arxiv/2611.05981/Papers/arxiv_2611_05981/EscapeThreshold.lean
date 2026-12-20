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

public import Papers.arxiv_2611_05981.ConnectivityEndpoint
public import Papers.arxiv_2611_05981.EscapeBall
public import Papers.arxiv_2611_05981.EscapeUnforced
import Papers.arxiv_2611_05981.OverlapNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smaller tolerance for escape by unforced moves

At the repair scale the log of the reciprocal radius parameter costs
seven powers of `log k`. The Hamming ball estimate uses one further
power. Matching the unforced-root probability to this tolerance gives
the density below.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

noncomputable section

open Finset Filter Augmentation Connectivity

variable {k : ℕ}

/-- Fraction of exceptional roots allowed in the unforced-move argument. -/
@[expose] def entropyTolerance (k : ℕ) : ℝ :=
  if 2 ≤ k then 8192 * Real.log k ^ 8 / k else 0

/-- Density at which the unforced probability is four times the tolerance. -/
@[expose] def entropyDensity (k : ℕ) : ℝ :=
  if 2 ≤ k then
    2 ^ k / (k : ℝ) * (Real.log k - 8 * Real.log (Real.log k) - Real.log 32768)
  else 0

private theorem entropy_rate (hk : 2 ≤ k) (hl : 2 ≤ Real.log k) :
    8 * Real.log (1 / repairScale k) * Real.log k / k + 1 / (k : ℝ) ≤
      entropyTolerance k / 8 := by
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 ≤ Real.log k := by linarith
  have hc : (⌈Real.log k ^ 6⌉₊ : ℝ) ≤ 6 / 5 * Real.log k ^ 6 := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ Real.log k ^ 6 by positivity),
      pow_le_pow_left₀ (by norm_num) hl 6]
  rw [entropyTolerance, ite_eq_left hk, repairScale, ite_eq_left hk, one_div, inv_inv,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log k)), one_le_pow₀ h1 (n := 8)]

/-- The tolerance controls the size of every Hamming ball used for escape,
as well as the error terms from truncation and the repair scale. -/
theorem eventual_entropy :
    ∀ᶠ k : ℕ in atTop, 0 < entropyTolerance k ∧ 1 / (k : ℝ) ≤ entropyTolerance k ∧
      128 * repairScale k ^ 10 ≤ entropyTolerance k ∧
      (∀ (n : ℕ) (z : Assignment n), ((ball k (repairScale k) z).card : ℝ) ≤
        Real.exp (entropyTolerance k / 8 * n)) ∧
      entropyDensity k ≤ connectivityDensity k 1 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with k hk hl hll
  change 2 ≤ Real.log k at hl
  change 1 ≤ Real.log (Real.log k) at hll
  have hk' : 2 ≤ k := by omega
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h8 := one_le_pow₀ (n := 8) (show 1 ≤ Real.log k by linarith)
  have htol : 128 * (1 / (k : ℝ)) ≤ entropyTolerance k := by
    rw [entropyTolerance, ite_eq_left hk', ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [h8]) hp.le
  have hsmall : 1 / (k : ℝ) ≤ entropyTolerance k :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 128)).trans htol
  refine ⟨lt_of_lt_of_le (by positivity) hsmall, hsmall, ?_, ?_, ?_⟩
  · obtain ⟨hr, hb, hlt⟩ := repairScale_bounds hk'
    have hpow : repairScale k ^ 10 ≤ repairScale k := by
      simpa using pow_le_pow_of_le_one hr.le hlt.le (show 1 ≤ 10 by decide)
    exact (mul_le_mul_of_nonneg_left (hpow.trans hb) (by positivity)).trans htol
  · intro n z
    refine (Weighted.hamming_count (by omega : 1 ≤ k) z
      (8 * Real.log (1 / repairScale k)) _ ?_).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (entropy_rate hk' hl) (Nat.cast_nonneg n)))
    intro y hy
    rw [div_mul_eq_mul_div]
    exact (mem_filter.mp hy).2
  · have he := Real.one_le_rpow hll (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have hi := (div_le_one (zero_lt_one.trans_le he)).mpr he
    rw [entropyDensity, ite_eq_left hk', connectivityDensity, ite_eq_left hk]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hll, hi, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32768)]

/-- At this density the mean number of unforced roots supplies four
times the allowance for exceptional roots. -/
theorem eventual_entropy_lower :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ entropyDensity k → ∀ z, 4 * entropyTolerance k * n ≤
        poissonMass (clauseWeight hkn) (total unforcedScore z) m := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hp : 1 < (k : ℝ) := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans hp
  have he : 4 * entropyTolerance k =
      Real.exp (-(Real.log k - 8 * Real.log (Real.log k) - Real.log 32768)) := by
    rw [entropyTolerance, ite_eq_left hk, neg_sub, Real.exp_sub, Real.exp_log (by norm_num),
      Real.exp_sub, Real.exp_log hk0, ← Real.exp_log (pow_pos (Real.log_pos hp) 8),
      Real.log_pow, Nat.cast_ofNat]
    field_simp
    ring
  intro n hkn m hm z
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : m * ((k : ℝ) / n / 2 ^ k) ≤
      Real.log k - 8 * Real.log (Real.log k) - Real.log 32768 := by
    rw [entropyDensity, ite_eq_left hk] at hm
    field_simp at hm ⊢
    linarith only [hm]
  rw [unforced_mass]
  calc
    _ = ∑ _i : Fin n, 4 * entropyTolerance k := by
      rw [sum_const, card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [he, neg_mul]
      have hi := mul_le_mul_of_nonneg_left (forceMass_le (by omega) hkn z i) (Nat.cast_nonneg m)
      exact Real.exp_monotone (neg_le_neg (hi.trans hh))

/-- The eighth-power tolerance eventually enlarges the density range
obtained with the tenth-power tolerance. -/
theorem eventual_unforced_lt_entropy :
    ∀ᶠ k : ℕ in atTop, unforcedDensity k < entropyDensity k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_gt_atTop (Real.log 32768)] with k hk hl
  change Real.log 32768 < Real.log (Real.log k) at hl
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [unforcedDensity, entropyDensity, ite_eq_left hk, ← div_mul_eq_mul_div]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  linarith only [hl, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32768)]

/-- The improved range still falls strictly below the endpoint of Theorem 1.1. -/
theorem eventual_entropy_lt_endpoint :
    ∀ᶠ k : ℕ in atTop, entropyDensity k < Connectivity.endpoint k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with k hk hl
  change 1 ≤ Real.log (Real.log k) at hl
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have he := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hi := (div_le_one (zero_lt_one.trans_le he)).mpr he
  rw [entropyDensity, ite_eq_left (by omega), endpoint, connectivityDensity, ite_eq_left hk]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  linarith only [hi, hl, SoftField.gammaStar_bounds.1,
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32768)]

end

end

end Papers.arxiv_2611_05981.Escape
