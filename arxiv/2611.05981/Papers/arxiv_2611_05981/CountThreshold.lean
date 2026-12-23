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

public import Papers.arxiv_2611_05981.ConnectivityDensity
public import Papers.arxiv_2611_05981.RandomFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential size of the solution-count threshold

This is the deterministic second conclusion of Lemma 2.8. The logarithm of the
first moment loses at most `2 * ε₀ ^ 2` per clause beyond the linear term. Allowing
one additional unit of density absorbs any `o_n(1)` perturbation. We bound both
the width error and the logarithm of the prefactor by `n / (4 * log k)`.
-/

namespace Papers.arxiv_2611_05981

public section

open Filter
open scoped Topology

namespace CountThreshold

variable {n k m : ℕ}

private theorem log_penalty {u : ℝ} (hu : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) := by
  have hx : 0 < 1 - u := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hx)
  field_simp
  linarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)]

private theorem eventual_width_error :
    ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) ^ 3 + 3) * ((2 : ℝ) ^ k)⁻¹ ≤ (1 / Real.log k) / 4 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually_le_const (show (0 : ℝ) < 1 / 16 by positivity)] with k hk h
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hL := Real.log_pos hk'
  have hk0 := zero_lt_one.trans hk'
  rw [inv_pow] at h
  have hK : (k : ℝ) ^ 3 + 3 ≤ 4 * (k : ℝ) ^ 3 := by
    linarith [one_le_pow₀ hk'.le (n := 3)]
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hL]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity))
      (Real.log_le_self hk0.le) hL.le (by positivity)) ?_
  linarith only [h]

private theorem eventual_prefactor {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, Real.log (40 * (n : ℝ)) ≤ 1 / L / 4 * n := by
  have ht : Tendsto (fun n : ℕ => 40 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  filter_upwards [h.eventually_le_const (show 0 < 1 / L / 160 by positivity),
    eventually_gt_atTop 0] with n h' hn
  change Real.log (40 * (n : ℝ)) / (40 * n) ≤ 1 / L / 160 at h'
  rw [div_le_iff₀ (by positivity)] at h'
  linarith only [h']

private theorem density_loss (hk : 2 ≤ k) (hn : 0 < n)
    (hd : (m : ℝ) / n ≤ countDensity k + 1) :
    (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤
      (Real.log 2 - 1 / Real.log k + ((2 : ℝ) ^ k)⁻¹) * n := by
  rw [countDensity, ite_eq_left hk, div_le_iff₀ (Nat.cast_pos.mpr hn)] at hd
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ ((2 : ℝ) ^ k)⁻¹ by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private theorem log_lower {M N K r u : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hd : M * u ≤ (Real.log 2 - r + u) * N)
    (he : (K + 3) * u ≤ r / 4) (hp : Real.log (40 * N) ≤ r / 4 * N) :
    r / 2 * N ≤ N * Real.log 2 + M * Real.log (1 - u) -
      (Real.log (40 * N) + M * K * u ^ 2) := by
  have hr : u ≤ r := by linarith [mul_nonneg hK hu]
  have hm : M * u ≤ N := by
    have h : Real.log 2 - r + u ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact hd.trans (mul_le_of_le_one_left hN h)
  have h₁ := mul_le_mul_of_nonneg_left (log_penalty hu') hM
  have h₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ (K + 2) * u by positivity)
  have h₃ := mul_le_mul_of_nonneg_right he hN
  linarith only [hd, hp, h₁, h₂, h₃]

private theorem threshold_lower (hk : 2 ≤ k) (hn : 0 < n)
    (hd : (m : ℝ) / n ≤ countDensity k + 1)
    (he : ((k : ℝ) ^ 3 + 3) * ((2 : ℝ) ^ k)⁻¹ ≤ (1 / Real.log k) / 4)
    (hp : Real.log (40 * (n : ℝ)) ≤ 1 / Real.log k / 4 * n) :
    Real.exp ((n : ℝ) / (2 * Real.log k)) ≤
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) / cutoffFactor n k m := by
  have hu : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have hpos : 0 < 1 - ((2 : ℝ) ^ k)⁻¹ := by linarith
  have h := Real.exp_monotone (log_lower (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity) (by positivity) hu (density_loss hk hn hd) he hp)
  rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_log hpos,
    Real.exp_add, Real.exp_log (by positivity)] at h
  rw [show (n : ℝ) / (2 * Real.log k) = 1 / Real.log k / 2 * n by ring]
  exact h

end CountThreshold

/-- The second conclusion of Lemma 2.8, with the stronger fixed slack of one unit
of density. The threshold in `n` is uniform in the number of clauses. -/
theorem eventual_cutoff_lower :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) / n ≤ countDensity k + 1 →
      Real.exp ((n : ℝ) / (2 * Real.log k)) ≤
        (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) / cutoffFactor n k m := by
  filter_upwards [eventually_ge_atTop 2, CountThreshold.eventual_width_error] with k hk he
  have hlog := Real.log_pos (show (1 : ℝ) < k by exact_mod_cast hk)
  filter_upwards [eventually_gt_atTop 0, CountThreshold.eventual_prefactor hlog] with n hn hp
  exact fun _ hd => CountThreshold.threshold_lower hk hn hd he hp

/-- The original vanishing-slack form allows the perturbation to depend on `k`. -/
theorem eventual_cutoff_lower_of_tendsto :
    ∀ᶠ k : ℕ in atTop, ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) / n ≤ countDensity k + δ n →
        Real.exp ((n : ℝ) / (2 * Real.log k)) ≤
          (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) / cutoffFactor n k m := by
  filter_upwards [eventual_cutoff_lower] with k hk
  intro δ hδ
  filter_upwards [hk, hδ.eventually_le_const zero_lt_one] with n hn h
  exact fun m hd => hn m (hd.trans (add_le_add_right h _))

end

end Papers.arxiv_2611_05981
