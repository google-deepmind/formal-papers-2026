module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Weights.HeatRemainderBound

/-! Choosing the manuscript's beta and q threshold before all temporal data. -/
public noncomputable section

namespace Papers.arxiv_2610_02983

theorem exists_heat_absorption_parameters {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    ∃ β qc : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ ∀ Q : ℝ, qc ≤ Q →
      C*(Q^2+(β+β^2)*Q^3) ≤ (m/2)*Q^3 := by
  let β := min 1 (m/(8*C))
  let qc := max 1 (4*C/m)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβm : β*(8*C) ≤ m := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨β,qc,hβ,hβ1,le_max_left _ _,?_⟩
  intro Q hQ
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ0 : 0 ≤ Q := by linarith
  have hCQ : 4*C ≤ Q*m := (div_le_iff₀ hm).mp ((le_max_right _ _).trans hQ)
  have hβsq : β^2 ≤ β := by nlinarith
  have hsmall : C*(β+β^2) ≤ m/4 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hCQ (sq_nonneg Q)
  have h2 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Q^3 by positivity)
  nlinarith

end Papers.arxiv_2610_02983
