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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Density ranges in the proof of Theorem 1.1

The upper endpoint in Theorem 1.1 eventually meets the hypotheses of the pair
transfer, the repair estimate, and the solution-count bound. We use zero outside
the domains of the iterated logarithms and real powers in the endpoints.
-/

namespace Papers.arxiv_2611_05981

public section

open Filter

/-- The upper endpoint in Theorem 1.1, with the critical constant as parameter. -/
@[expose] noncomputable def connectivityDensity (k : ℕ) (γ : ℝ) : ℝ :=
  if 3 ≤ k then
    2 ^ k / (k : ℝ) * (Real.log k + Real.log (Real.log k) + γ -
      1 / Real.log (Real.log k) ^ (1 / 16 : ℝ))
  else 0

/-- The upper endpoint for `m / n` in Lemma 7.4. -/
@[expose] noncomputable def repairDensity (k : ℕ) : ℝ :=
  if 2 ≤ k then
    2 ^ k / (k : ℝ) * (Real.log k + Real.log (Real.log k) + 1 +
      (Real.log (Real.log k) + 1 / 2) / Real.log k -
      6 * Real.log (Real.log k) ^ 2 / Real.log k ^ 2)
  else 0

/-- The solution-count density threshold in Lemma 2.8 before the vanishing term. -/
@[expose] noncomputable def countDensity (k : ℕ) : ℝ :=
  if 2 ≤ k then 2 ^ k * (Real.log 2 - 1 / Real.log k) else 0

private theorem eventual_log_scale {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ a * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_le_const ha,
    eventually_gt_atTop 0] with x h hx
  exact (div_le_iff₀ hx).mp h

private theorem repair_correction {L : ℝ} (hL : 4 ≤ L) (hlog : Real.log L ≤ 1 / 6 * L) :
    6 * Real.log L ^ 2 / L ^ 2 ≤ (Real.log L + 1 / 2) / L := by
  have hL0 : 0 < L := by linarith
  have hp := Real.log_nonneg (show 1 ≤ L by linarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hlog hp]

/-- The three density hypotheses needed in the proof of Theorem 1.1 all hold
eventually if the critical parameter is at most one. -/
theorem eventual_density {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, connectivityDensity k γ ≤ (2 : ℝ) ^ k / 512 ∧
      connectivityDensity k γ ≤ repairDensity k ∧
      connectivityDensity k γ ≤ countDensity k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually_ge_atTop 4,
    ht.eventually (eventual_log_scale (show (0 : ℝ) < 1 / 6 by positivity)),
    tendsto_natCast_atTop_atTop.eventually
      (eventual_log_scale (show (0 : ℝ) < 1 / 1536 by positivity))] with k hk hL hl hk'
  change 4 ≤ Real.log k at hL
  change Real.log (Real.log k) ≤ 1 / 6 * Real.log k at hl
  change Real.log k ≤ 1 / 1536 * k at hk'
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_pos (show 1 < Real.log k by linarith)
  have hsub : 0 ≤ 1 / Real.log (Real.log k) ^ (1 / 16 : ℝ) := by positivity
  have hpair : connectivityDensity k γ ≤ (2 : ℝ) ^ k / 512 := by
    rw [connectivityDensity, ite_eq_left hk]
    refine le_trans (b := 2 ^ k / (k : ℝ) * (3 * Real.log k))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
    field_simp
    linarith
  refine ⟨hpair, ?_, hpair.trans ?_⟩
  · rw [connectivityDensity, ite_eq_left hk, repairDensity, ite_eq_left (by omega)]
    exact mul_le_mul_of_nonneg_left (by linarith [repair_correction hL hl]) (by positivity)
  · rw [countDensity, ite_eq_left (by omega), div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hinv := one_div_le_one_div_of_le (show (0 : ℝ) < 4 by positivity) hL
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by positivity)]

end

end Papers.arxiv_2611_05981
