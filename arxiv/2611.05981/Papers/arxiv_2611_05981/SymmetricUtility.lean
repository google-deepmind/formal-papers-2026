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

public import Papers.arxiv_2611_05981.SymmetricIntensity
public import Mathlib.Analysis.Convex.Continuous

/-!
# An exact concave posterior representation of bounded likelihood tests
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {f ψ : ℝ → ℝ} {p C : ℝ}

/-- The inverse of `q` at interior bit probabilities. -/
@[expose] def logit (p : ℝ) := log (p / (1 - p)) / 2

theorem q_logit (hp : p ∈ Set.Ioo (0 : ℝ) 1) : q (logit p) = p := by
  have h := sub_pos.mpr hp.2
  rw [q, logit, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log (div_pos hp.1 h)]
  field_simp
  ring

theorem logit_q (z : ℝ) : logit (q z) = z := by
  rw [logit, one_sub_q, q]
  have he : exp (2 * z) / (1 + exp (2 * z)) / (1 / (1 + exp (2 * z))) = exp (2 * z) := by
    field_simp
  rw [he, log_exp]
  ring

/-- Inverse transform of a field-coordinate test, zero at both endpoints. -/
@[expose] def utility (f : ℝ → ℝ) (p : ℝ) :=
  2 * sqrt p * sqrt (1 - p) * f (logit p)

theorem score_utility (f : ℝ → ℝ) : score (utility f) = f := by
  funext z
  rw [score, utility, logit_q, ← mul_assoc, cosh_weight, one_mul]

theorem match_point (hf : Test f) (hC : ∀ z, f z ≤ C) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ∀ ψ, Utility ψ →
      (∀ z, min (score (tent C n) z) (f z) ≤ score ψ z) →
      score ψ (logit p) ≤ f (logit p) → ψ p = utility f p := by
  filter_upwards [tent_enough hf hC (logit p)] with n hn
  intro ψ hψ hl hu
  rcases hp.1.eq_or_lt with rfl|h₀
  · simp [hψ.left, utility]
  rcases hp.2.eq_or_lt with rfl|h₁
  · simp [hψ.right, utility]
  have he : score ψ (logit p) = score (utility f) (logit p) := by
    rw [score_utility]
    exact le_antisymm hu ((min_eq_right hn).symm.trans_le (hl _))
  rw [score, score, q_logit ⟨h₀, h₁⟩] at he
  exact mul_left_cancel₀ (cosh_pos _).ne' he

theorem utility_concave (hf : Test f) : ConcaveOn ℝ (Set.Icc 0 1) (utility f) := by
  classical
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  obtain ⟨n, h₁, h₂, h₃⟩ := ((match_point hf hC hx).and
    ((match_point hf hC hy).and (match_point hf hC hz))).exists
  obtain ⟨g, hg, _, hl, hu⟩ := hf.polygon hC n
    {logit x, logit y, logit (a • x + b • y)}
  rw [← h₁ g hg hl (hu _ (by simp)), ← h₂ g hg hl (hu _ (by simp)),
    ← h₃ g hg hl (hu _ (by simp))]
  exact hg.concave.2 hx hy ha hb hab

theorem utility_endpoint (hf : Test f) (hp : p = 0 ∨ p = 1) : ContinuousAt (utility f) p := by
  obtain ⟨C, hC⟩ := hf.bound
  let g (x : ℝ) := 2 * sqrt x * sqrt (1 - x) * C
  have hg : Continuous g := by unfold g; fun_prop
  have he : utility f p = 0 ∧ g p = 0 := by rcases hp with rfl|rfl <;> simp [g, utility]
  rw [ContinuousAt, he.1]
  have ht : Tendsto g (𝓝 p) (𝓝 0) := he.2 ▸ hg.tendsto p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun x ↦ ?_) (fun x ↦ ?_)
  · exact mul_nonneg (by positivity) (hf.nonneg _)
  exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

theorem utility_valid (hf : Test f) : Utility (utility f) := by
  refine ⟨?_, utility_concave hf, by simp [utility], by simp [utility]⟩
  intro x hx
  by_cases he : x = 0 ∨ x = 1
  · exact (utility_endpoint hf he).continuousWithinAt
  have hi : x ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    exact ⟨hx.1.lt_of_ne (Ne.symm (not_or.mp he).1), hx.2.lt_of_ne (not_or.mp he).2⟩
  exact ((utility_concave hf).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hi)).continuousWithinAt

theorem score_cont (hψ : Utility ψ) : Continuous (score ψ) :=
  continuous_cosh.mul (hψ.cont.comp_continuous q_cont Square.q_mem)

theorem test_cont (hf : Test f) : Continuous f := by
  rw [← score_utility f]
  exact score_cont (utility_valid hf)

end

end

end Papers.arxiv_2611_05981.Symmetric
