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

public import Papers.arxiv_2611_05981.SoftFieldUpdate
public import Papers.arxiv_2611_05981.SoftFieldBound
import Mathlib.Tactic.Linarith

/-!
# The paper's critical constant from the frozen boundary
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- The finite-depth iterates of the soft-field recursion, starting from
the zero measure. The parameter is the additive constant in the density. -/
@[expose] def fields (γ : ℝ) : ℕ → Law
  | 0 => frozen
  | r + 1 => update (exp (-γ)) (fields γ r)

theorem fields_regular (γ : ℝ) (r : ℕ) : Regular (fields γ r) := by
  induction r with
  | zero => exact frozen_regular
  | succ r ih => exact update_regular ih (exp_pos _).le

/-- Weighted mass of the iterate. -/
@[expose] def M (γ : ℝ) (r : ℕ) := (fields γ r).total

/-- Potential of the iterate. -/
@[expose] def H (γ : ℝ) (r : ℕ) := (fields γ r).h

/-- Equation defining the critical parameter in Section 4. -/
@[expose] def gammaStar : ℝ := critical M

theorem M_zero (γ : ℝ) : M γ 0 = 0 := frozen_zero

theorem M_step (γ : ℝ) (r : ℕ) : M γ (r + 1) = exp (H γ r - γ) := by
  rw [M, fields, update_mass (fields_regular γ r), ← exp_add, add_comm, sub_eq_add_neg, H]

theorem M_nonneg (γ : ℝ) (r : ℕ) : 0 ≤ M γ r :=
  tsum_nonneg (fields_regular γ r).nonneg

theorem H_bounds (γ : ℝ) (r : ℕ) : 1 / 2 * M γ r ≤ H γ r ∧ H γ r ≤ M γ r := by
  obtain ⟨h₁, h₂⟩ := (fields_regular γ r).h_bounds
  exact ⟨(mul_le_mul_of_nonneg_right half_le (M_nonneg γ r)).trans h₁, h₂⟩

theorem H_zero (γ : ℝ) : H γ 0 = 0 := by
  have h := H_bounds γ 0
  rw [M_zero, mul_zero] at h
  exact h.2.antisymm h.1

theorem gammaStar_bounds : 0 ≤ gammaStar ∧ gammaStar ≤ 1 :=
  critical_bounds M H M_zero M_step H_bounds

/-- A drift bound obtained by applying the tangent inequality at
the minimizer of `exp (c₀ x - γ) - x`. -/
theorem mass_drift (γ : ℝ) (r : ℕ) :
    r * (1 + log c₀ - γ) ≤ c₀ * M γ r := by
  induction r with
  | zero => simp only [Nat.cast_zero, M_zero, mul_zero, zero_mul, le_refl]
  | succ r ih =>
    have ht := add_one_le_exp (log c₀ + (H γ r - γ))
    rw [exp_add, exp_log c₀_pos, ← M_step] at ht
    have hh : c₀ * M γ r ≤ H γ r := (fields_regular γ r).h_bounds.1
    rw [Nat.cast_succ]
    linarith only [ih, ht, hh]

/-- This elementary lower estimate is weaker than the lower endpoint
`c₀` of Theorem 4.4. -/
theorem gammaStar_lower : 1 + log c₀ ≤ gammaStar := by
  have hu := bounded_of_one_le M H M_zero M_step H_bounds (γ := 1) le_rfl
  refine le_csInf (s := bounded M) ⟨1, hu⟩ ?_
  rintro γ ⟨C, hC⟩
  by_contra! h
  have hp := sub_pos.mpr h
  obtain ⟨r, hr⟩ := exists_nat_gt (c₀ * C / (1 + log c₀ - γ))
  exact ((div_lt_iff₀ hp).mp hr).not_ge ((mass_drift γ r).trans
    (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self r)) c₀_pos.le))

end

end

end Papers.arxiv_2611_05981.SoftField
