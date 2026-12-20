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

public import Papers.arxiv_2611_05981.WitnessProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform multiplicative loss for the zero rows and columns
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {q l : ℕ} {ρ N u ξ T : ℝ}

/-- Finite parameter range in the conditional witness count. -/
structure Shape (q l : ℕ) (ρ N u : ℝ) : Prop where
  size : 0 < N
  rate : 0 < ρ
  columns : 0 < l
  rows : q ≤ l
  cap : (l : ℝ) ≤ 3 * N
  ratio : u = l / N
  lower : 1 / 4 ≤ N * ρ
  upper : N * ρ ≤ 1 / 2

theorem Shape.positive (h : Shape q l ρ N u) : 0 < u := by
  rw [h.ratio]
  exact div_pos (Nat.cast_pos.mpr h.columns) h.size

theorem Shape.identity (h : Shape q l ρ N u) : l * (ρ / u) = N * ρ := by
  have hn := h.size
  have hl := h.columns
  rw [h.ratio]
  field_simp

theorem Shape.scale (h : Shape q l ρ N u) : l * ρ < u := by
  rw [← div_lt_one h.positive, mul_div_assoc, h.identity]
  linarith only [h.upper]

theorem Shape.rows_cost (h : Shape q l ρ N u) (hx : 0 ≤ ξ) :
    (exp u - 1 + ξ) ^ q ≤ (exp u - 1) ^ q * exp (ξ * N) := by
  have he : 0 < exp u - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h.positive)
  have hb : (q : ℝ) / (exp u - 1) ≤ N := by
    rw [div_le_iff₀ he]
    refine (Nat.cast_le.mpr h.rows).trans ?_
    have hp := (div_le_iff₀ h.size).mp
      (h.ratio.ge.trans (show u ≤ exp u - 1 by linarith only [add_one_le_exp u]))
    exact hp.trans_eq (mul_comm _ _)
  have hd : 1 + ξ / (exp u - 1) ≤ exp (ξ / (exp u - 1)) := by
    rw [add_comm]
    exact add_one_le_exp _
  rw [show exp u - 1 + ξ = (exp u - 1) * (1 + ξ / (exp u - 1)) by field_simp,
    mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (by positivity) hd _) ?_)
    (by positivity)
  rw [← exp_nat_mul, exp_le_exp, ← mul_div_assoc, mul_comm (q : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb hx

theorem Shape.columns_cost (h : Shape q l ρ N u) (hx : 0 ≤ ξ) (hy : ξ ≤ 1 / 2) :
    (1 - ξ) ^ ((l : ℝ) - u / ρ) ≤ exp (24 * ξ * N) := by
  have hl := sub_pos.mpr (show ξ < 1 by linarith)
  have ht : -(2 * ξ) ≤ log (1 - ξ) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hl)
    field_simp
    nlinarith only [hx, hy]
  have hv : u / ρ ≤ 12 * N := by
    rw [div_le_iff₀ h.rate]
    have hu := (div_le_iff₀ h.size).mpr h.cap
    linarith only [hu, h.ratio, h.lower]
  have hd : (l : ℝ) < u / ρ := (lt_div_iff₀ h.rate).mpr h.scale
  rw [rpow_def_of_pos hl, exp_le_exp]
  refine (mul_le_mul_of_nonpos_right ht (sub_nonpos.mpr hd.le)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hv hx, mul_nonneg hx (Nat.cast_nonneg (α := ℝ) l)]

theorem Shape.estimate (A B : Type) [Fintype A] [Fintype B]
    (h : Shape (Fintype.card A) (Fintype.card B) ρ N u) (hx : 0 < ξ) (hy : ξ ≤ 1 / 2) :
    matrix A B ρ ξ ≤ (exp u - 1) ^ Fintype.card A * coupon (Fintype.card B) (ρ / u) *
      exp (25 * ξ * N) := by
  have hu := h.positive
  have hp := h.rate
  have he : 0 < exp u - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hu)
  have hf := sub_pos.mpr (show ξ < 1 by linarith)
  have hc := coupon_pos (div_pos hp hu) (show Fintype.card B * (ρ / u) < 1 by
    rw [h.identity]
    linarith only [h.upper])
  have hs := mul_le_mul (h.rows_cost hx.le) (h.columns_cost hx.le hy)
    (rpow_nonneg hf.le _) (by positivity)
  refine (weighted_matrix A B hp hx (by linarith) h.scale).trans
    ((mul_le_mul_of_nonneg_right hs hc.le).trans_eq ?_)
  rw [mul_assoc _ (exp (ξ * N)) (exp _), ← exp_add,
    show ξ * N + 24 * ξ * N = 25 * ξ * N by ring, mul_right_comm]

theorem Shape.coupon_le (h : Shape q l ρ N u) :
    coupon l (ρ / u) ≤ exp (2 + log l + l * price (N * ρ)) := by
  have ht := div_pos h.rate h.positive
  have hb := h.identity.trans_le h.upper
  rw [← log_le_iff_le_exp (coupon_pos ht (lt_of_le_of_lt hb (by norm_num))), ← h.identity]
  exact log_coupon ht h.columns hb

end

end

end Papers.arxiv_2611_05981.Witness
