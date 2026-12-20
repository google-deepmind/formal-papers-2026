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

public import Papers.arxiv_2611_05981.TreeFlowBoundary
public import Papers.arxiv_2611_05981.SoftFieldEndpoint
import Mathlib.Tactic.Linarith

/-!
# Uniform gain on the ordered marked tree at the stated rates
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

open Filter

variable {k d : ℕ} {μ a : ℝ}

/-- The half-log-odds cutoff from the marginal test of Algorithm 1. -/
@[expose] def radius (k : ℕ) : ℝ := (max 1 (log (log k))) ^ (3 / 4 : ℝ)

theorem radius_nonneg (k : ℕ) : 0 ≤ radius k :=
  rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _

/-- Average the free-root statistic over the finite ordered tree and the bits. -/
@[expose] def mean (S : Finset (Shape d)) (k : ℕ) (μ θ : ℝ) (r : ℕ) :=
  ∑' x, rootMass S μ θ r x * eval reward (rootMessage S (radius k) r x)

theorem low_rate (h : Width k a) (hu : μ ≤ log k / 2) :
    log k ^ 10 / k ≤ exp (-μ) / 2 := by
  have he : log 2 + 10 * log (log k) ≤ -μ + log k := by
    linarith only [hu, h.scale, h.bound, h.lge, h.big.one,
      log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_le_div_iff₀ h.kpos (by norm_num), mul_comm,
    ← log_le_log_iff (mul_pos (by norm_num) (pow_pos h.lpos 10))
      (mul_pos (exp_pos _) h.kpos), log_mul (by norm_num) (pow_pos h.lpos 10).ne',
    log_mul (exp_pos _).ne' h.kpos.ne', log_pow, Nat.cast_ofNat, log_exp]
  exact he

theorem marked_gain (h : Width k a) (hl : 0 ≤ μ)
    (hu : μ ≤ log k + log (log k) + gammaStar - 1 / a + 1 / log k) :
    ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧ (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * a ∧
      ∀ S : Finset (Shape (k - 1)), Admissible S → log k ^ 10 / k ≤ mean S k μ θ r := by
  have hd : 0 < k - 1 := by have := h.degree; omega
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases le_total μ (log k / 2) with hs | hs
  · refine ⟨0, 0, ht, ?_, fun S hm ↦ (low_rate h hs).trans ?_⟩
    · rw [Nat.cast_zero, zero_add]
      exact one_le_mul_of_one_le_of_one_le (by linarith only [depthConstant_pos]) h.big.one
    rcases hl.eq_or_lt with hh | hp
    · subst μ
      rw [mean, (root_zero S (radius_nonneg k)).tsum_eq, neg_zero, exp_zero]
    let P : Params := ⟨k - 1, μ, radius k, hd, hp⟩
    exact (depth_one P (radius_nonneg k)).trans_eq
      (Admissible.prediction (P := P) hm ht 0).tsum_eq.symm
  · let P : Params := ⟨k - 1, μ, radius k, hd, lt_of_lt_of_le (half_pos h.lpos) hs⟩
    have hh : RateRange k a P := ⟨h, rfl, h.radius, hs, hu⟩
    obtain ⟨r, θ, he, hr, hb⟩ := hh.predicted
    exact ⟨r, θ, he, hr, fun S hm ↦ hb.trans_eq
      (Admissible.prediction (P := P) hm he r).tsum_eq.symm⟩

/-- The same depth and coin work before and after restricting to active
patterns. Here the observable is the message-based free-size payoff. -/
theorem eventual_gain :
    ∀ᶠ k : ℕ in atTop, ∀ μ : ℝ, 0 ≤ μ →
      μ ≤ log k + log (log k) + gammaStar - 1 / log (log k) ^ (1 / 16 : ℝ) + 1 / log k →
      ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
        (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * log (log k) ^ (1 / 16 : ℝ) ∧
        log k ^ 10 / k ≤ mean (satisfied (k - 1)) k μ θ r ∧
        log k ^ 10 / k ≤ mean (active (k - 1)) k μ θ r := by
  filter_upwards [eventual_width] with k hh
  obtain ⟨a, h⟩ := hh
  rw [h.root]
  intro μ hl hu
  obtain ⟨r, θ, ht, hr, he⟩ := marked_gain h hl hu
  exact ⟨r, θ, ht, hr, he _ (satisfied_admissible _), he _ (active_admissible _)⟩

end

end

end Papers.arxiv_2611_05981.TreeFlow
