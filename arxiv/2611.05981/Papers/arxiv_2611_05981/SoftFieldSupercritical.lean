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

public import Papers.arxiv_2611_05981.SoftFieldDrift

/-!
# Supercritical drift with the constant of Lemma 4.6
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {γ ε : ℝ}

private theorem mass_room (hε : 0 < ε) (h : ε ≤ 1 / 100) :
    exp (99 / 100 * ε) ≤ 1 + ε := by
  let u := (99 : ℝ) / 100 * ε
  apply le_of_mul_le_mul_right _ (exp_pos (-u))
  rw [← exp_add, show 99 / 100 * ε + -u = 0 from add_neg_cancel _, exp_zero]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-u))
    (by positivity : 0 ≤ 1 + ε)
  unfold u at *
  linarith only [ht, hε, mul_le_mul_of_nonneg_left h hε.le]

private theorem cubic_room (h : ε ≤ 1 / 100) :
    ε ^ 2 / 7 ≤ 3 * (99 / 100 * ε) ^ 2 * (1 - 99 / 100 * ε) / 20 := by
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ε), sq_nonneg ε]

/-- The supercritical drift holds without a bound on the previous mass. -/
theorem supercritical_drift :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ γ : ℝ, γ ≤ 1 →
      ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ r : ℕ, 1 + ε ≤ M γ (r + 1) →
        ε ^ 2 / 7 ≤ H γ (r + 1) - H γ r := by
  refine ⟨min (1 / 100) driftCap,
    ⟨lt_min (by norm_num) driftCap_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    fun γ hγ ε hε r hm ↦ ?_⟩
  obtain ⟨he, h⟩ := hε
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  have hu := (mass_room he h₁).trans (hm.trans (M_mono γ (Nat.le_succ (r + 1))))
  rw [M_step, exp_le_exp] at hu
  exact (cubic_room h₁).trans
    (log_mass_drift_cubic hγ r (by positivity) (by linarith only [he, h₂]) hu)

end

end

end Papers.arxiv_2611_05981.SoftField
