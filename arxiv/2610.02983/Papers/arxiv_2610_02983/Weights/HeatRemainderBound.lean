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

public import Papers.arxiv_2610_02983.Weights.InteriorHeatB

/-! A quantitative remainder estimate preserving the manuscript's q and beta orders. -/
public noncomputable section

namespace Papers.arxiv_2610_02983

theorem heat_remainder_bound {K Q Q₁ Q₂ β A₂ A₁ A₀ ρ : ℝ}
    (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hβ : 0 ≤ β)
    (hQ₁ : |Q₁| ≤ β * Q ^ 2) (hQ₂ : |Q₂| ≤ β ^ 2 * Q ^ 3)
    (hA₂ : |A₂| ≤ K) (hA₁ : |A₁| ≤ K) (hA₀ : |A₀| ≤ K) (hρ : |ρ| ≤ K) :
    |Q^2*A₂+Q₁*(Q*A₁+A₀)+Q₂*ρ| ≤ 2*K*(Q^2+(β+β^2)*Q^3) := by
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : |Q^2*A₂| ≤ K*Q^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg Q)]
    nlinarith [mul_le_mul_of_nonneg_left hA₂ (sq_nonneg Q)]
  have hc : |Q*A₁+A₀| ≤ 2*K*Q := by
    have hh := abs_add_le (Q*A₁) A₀
    rw [abs_mul,abs_of_nonneg hQ0] at hh
    nlinarith [mul_le_mul_of_nonneg_left hA₁ hQ0,
      mul_nonneg hK (sub_nonneg.mpr hQ)]
  have h2 : |Q₁*(Q*A₁+A₀)| ≤ 2*K*β*Q^3 := by
    rw [abs_mul]
    have hh := mul_le_mul hQ₁ hc (abs_nonneg _) (show 0 ≤ β*Q^2 by positivity)
    nlinarith [hh]
  have h3 : |Q₂*ρ| ≤ K*β^2*Q^3 := by
    rw [abs_mul]
    have hh := mul_le_mul hQ₂ hρ (abs_nonneg _) (show 0 ≤ β^2*Q^3 by positivity)
    nlinarith [hh]
  have ha := abs_add_le (Q^2*A₂+Q₁*(Q*A₁+A₀)) (Q₂*ρ)
  have hb := abs_add_le (Q^2*A₂) (Q₁*(Q*A₁+A₀))
  have hn : 0 ≤ K*Q^2+K*β^2*Q^3 := by positivity
  nlinarith

end Papers.arxiv_2610_02983
