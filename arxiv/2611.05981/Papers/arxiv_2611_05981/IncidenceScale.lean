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

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The large-width estimates for clause incidence

In Lemma 8.8 the entropy and Chernoff error terms, after rescaling by the number
of variables divided by the squared width, tend to zero as the width tends to infinity.
-/

namespace Papers.arxiv_2611_05981.AuxiliaryCore

public section

open Filter
open scoped Topology

private theorem tendsto_scaled_log (c : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ c * Real.log k / (k : ℝ) ^ r) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ← mul_div_assoc, mul_zero] using
    (((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul c)

/-- Lemma 8.8. Both scale conditions hold simultaneously for all sufficiently large
widths, with the threshold depending only on the two positive constants. -/
theorem eventual_scale {ε κ : ℝ} (he : 0 < ε) (hc : 0 < κ) :
    ∀ᶠ k : ℕ in atTop, (1 / (k : ℝ) + 3 * Real.log k / k + 3 * Real.log k / Real.sqrt k ≤
      ε * κ / 256 ∧ 32 * Real.log k ≤ ε * (k : ℝ) ^ 2) := by
  have h₁ := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add
    (tendsto_scaled_log 3 zero_lt_one)).add (tendsto_scaled_log 3 one_half_pos)
  have h₂ := tendsto_scaled_log 32 (show (0 : ℝ) < 2 by norm_num)
  simp only [zero_add, Real.rpow_one, ← Real.sqrt_eq_rpow] at h₁
  simp only [Real.rpow_two] at h₂
  filter_upwards [h₁.eventually_le_const (show (0 : ℝ) < ε * κ / 256 by positivity),
    h₂.eventually_le_const he, eventually_gt_atTop 0] with k hk hk' hk₀
  exact ⟨hk, (div_le_iff₀ (by positivity)).mp hk'⟩

end

end Papers.arxiv_2611_05981.AuxiliaryCore
