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

public import Papers.arxiv_2611_05981.WitnessColumns
import Mathlib.Tactic.FieldSimp

/-!
# The weighted matrix sum and its ordered expansion
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B : Type} [Fintype A] [Fintype B]
  {u t ξ ρ : ℝ} {j l r : ℕ}

/-- The two vectors of degrees of a matrix. -/
abbrev Degrees (A B : Type) := (A → ℕ) × (B → ℕ)

/-- Count the two endpoints of a single occurrence. -/
@[expose] def endpoints [DecidableEq A] [DecidableEq B] (i : A × B) : Degrees A B :=
  (tick i.1, tick i.2)

/-- Charge a factor of ξ for each zero row or zero column. -/
@[expose] def charge (ξ : ℝ) (d : Degrees A B) := penalty ξ d.1 * penalty ξ d.2

theorem charge_probe (hx : 0 ≤ ξ) (hy : ξ ≤ 1) :
    Probe (charge (A := A) (B := B) ξ) := by
  have h {D : Type} [Fintype D] (d : D → ℕ) : penalty ξ d ≤ 1 :=
    by rw [penalty_eq]; exact pow_le_one₀ hx hy
  exact ⟨fun d ↦ mul_nonneg ((penalty_probe hx hy).nonneg d.1)
    ((penalty_probe hx hy).nonneg d.2), 1, fun d ↦
      (mul_le_of_le_one_left ((penalty_probe hx hy).nonneg d.2) (h d.1)).trans (h d.2)⟩

/-- Matrix sum of Lemma 8.10 over all nonnegative integer entries. -/
@[expose] def matrix (A B : Type) [Fintype A] [Fintype B] (ρ ξ : ℝ) :=
  ∑' d : A × B → ℕ, factorial (fun _ ↦ ρ) d *
    ξ ^ ((missing (fun i ↦ ∑ j, d (i, j))).card + (missing (fun j ↦ ∑ i, d (i, j))).card)

variable [DecidableEq A] [DecidableEq B]

theorem read_endpoints (d : A × B → ℕ) :
    read endpoints d = ((fun i ↦ ∑ j, d (i, j)), fun j ↦ ∑ i, d (i, j)) := by
  apply Prod.ext
  · rw [read, Prod.fst_sum, Fintype.sum_prod_type]
    simp only [endpoints, Prod.smul_mk, ← sum_smul]
    exact read_tick _
  · rw [read, Prod.snd_sum, Fintype.sum_prod_type_right]
    simp only [endpoints, Prod.smul_mk, ← sum_smul]
    exact read_tick _

theorem series_matrix (hr : 0 ≤ ρ) (hx : 0 ≤ ξ) (hy : ξ ≤ 1) :
    series (fun _ : A × B ↦ ρ) endpoints (charge ξ) 0 = matrix A B ρ ξ := by
  rw [← (table_series (fun _ : A × B ↦ hr) endpoints (charge_probe hx hy) 0).tsum_eq, matrix]
  refine tsum_congr fun d ↦ ?_
  simp only [read_endpoints, zero_add, charge, penalty_eq, missing, pow_add]

theorem matrix_coeff (ρ ξ : ℝ) (j : ℕ) :
    coeff (fun _ : A × B ↦ ρ) endpoints (charge ξ) j 0 =
      ρ ^ j / j.factorial * (words A ξ j * words B ξ j) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin j) (fun _ ↦ A) (fun _ ↦ B)
  rw [coeff, applyShifts, tsum_fintype, ← e.symm.sum_comp, Fintype.sum_prod_type, words,
    words, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [tupleWeight_eq, prod_const, card_fin, shift, zero_add,
    charge, Prod.fst_sum, Prod.snd_sum, endpoints]
  rfl

theorem matrix_coefficient_bound (A B : Type) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (hu : 0 < u) (hr : 0 < ρ) (hx : 0 ≤ ξ)
    (hy : ξ ≤ 1) (j : ℕ) :
    coeff (fun _ : A × B ↦ ρ) endpoints (charge ξ) j 0 ≤
      (exp u - 1 + ξ) ^ Fintype.card A * ((ρ / u) ^ j * words B ξ j) := by
  rw [matrix_coeff]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (words_le A hu.le hx hy j)
    (mul_nonneg (by positivity) (words_nonneg _ hx _)))
  rw [div_pow]
  exact le_of_eq (by field_simp)

/-- Lemma 8.10. The proof uses the recurrence for incomplete words. -/
theorem weighted_matrix (A B : Type) [Fintype A] [Fintype B]
    (hr : 0 < ρ) (hx : 0 < ξ) (hy : ξ < 1) (hl : Fintype.card B * ρ < u) :
    matrix A B ρ ξ ≤ (exp u - 1 + ξ) ^ Fintype.card A *
      (1 - ξ) ^ ((Fintype.card B : ℝ) - u / ρ) * coupon (Fintype.card B) (ρ / u) := by
  classical
  have hu := (mul_nonneg (Nat.cast_nonneg _) hr.le).trans_lt hl
  have ht : Fintype.card B * (ρ / u) < 1 := by
    rw [← mul_div_assoc, div_lt_one hu]
    exact hl
  have hp := add_pos (sub_pos.mpr (one_lt_exp_iff.mpr hu)) hx
  rw [← series_matrix hr.le hx.le hy.le, mul_assoc, show u / ρ = 1 / (ρ / u) by field_simp]
  apply le_of_tendsto
    (series_coeff (fun _ : A × B ↦ hr.le) endpoints (charge_probe hx.le hy.le) 0).tendsto_sum_nat
  refine Filter.Eventually.of_forall fun j ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (columns_le B (div_pos hr hu) ht hx.le hy j)
    (pow_nonneg hp.le _))
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ matrix_coefficient_bound A B hu hr hx.le hy.le i

end

end

end Papers.arxiv_2611_05981.Witness
