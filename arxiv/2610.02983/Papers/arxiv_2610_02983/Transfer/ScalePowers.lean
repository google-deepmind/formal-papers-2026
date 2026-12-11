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

public import Papers.arxiv_2610_02983.Transfer.ScaleExponents

/-! Positive scale thresholds and real-power budget bounds, including the
separate zero-exponent case. -/
public noncomputable section

namespace Papers.arxiv_2610_02983

theorem exists_small_rpow {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ δ → x^p ≤ ε := by
  refine ⟨min 1 (ε^p⁻¹),lt_min zero_lt_one (Real.rpow_pos_of_pos hε _),min_le_left _ _,?_⟩
  intro x hx hxδ
  exact (Real.le_rpow_inv_iff_of_pos hx hε.le hp).mp (hxδ.trans (min_le_right _ _))

/-- A scale rule controls a monomial whenever its exponent budget is valid. -/
theorem scale_monomial_le {x Q κ α p ν : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hν : 0 ≤ ν)
    (hp : α * ν ≤ p) (hscale : Q ≤ κ * x ^ (-α)) : x^p*Q^ν ≤ κ^ν := by
  have hh := Real.rpow_le_rpow hQ hscale hν
  rw [Real.mul_rpow hκ (Real.rpow_nonneg hx.le _),← Real.rpow_mul hx.le] at hh
  calc
    x^p*Q^ν ≤ x^p*(κ^ν*x^(-α*ν)) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.le _)
    _ = κ^ν*(x^p*x^(-α*ν)) := by ring
    _ = κ^ν*x^(p-α*ν) := by rw [← Real.rpow_add hx]; congr 2; ring
    _ ≤ κ^ν := mul_le_of_le_one_right (Real.rpow_nonneg hκ _)
      (Real.rpow_le_one hx.le hx1 (sub_nonneg.mpr hp))

end Papers.arxiv_2610_02983
