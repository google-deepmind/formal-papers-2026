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

public import Papers.arxiv_2611_05981.Sampling
import PaperLib.Analysis.Convex.Maclaurin
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower tail for the remaining variables of a marked clause
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

variable {n k : ℕ} {A S : Finset (Fin n)}

/-- Penalize each occurrence of a good root by a factor of exp(-1). -/
@[expose] def penalty (A : Finset (Fin n)) (u : Fin n) : ℝ :=
  exp (if u ∈ A then -1 else 0)

theorem penalty_sum (ha : A ⊆ S) (hm : (S.card : ℝ) / 2 ≤ A.card) (hs : 0 < S.card) :
    (∑ u ∈ S, penalty A u) / S.card ≤ exp (-(3/10)) := by
  have he : exp (-1) ≤ 2/5 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]
  have hu (u : Fin n) : penalty A u = 1 + (if u ∈ A then exp (-1) - 1 else 0) := by
    by_cases h : u ∈ A <;> simp [penalty, h]
  rw [sum_congr rfl (fun u _ ↦ hu u), sum_add_distrib, sum_ite_mem,
    inter_eq_right.mpr ha, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs)]
  linarith only [hm, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) A.card)]

theorem penalty_prod (A T : Finset (Fin n)) :
    ∏ u ∈ T, penalty A u = exp (-((T ∩ A).card : ℝ)) := by
  simp only [penalty, ← exp_sum, sum_ite_mem, sum_const, nsmul_eq_mul, mul_neg, mul_one]

/-- The two specified endpoints have already been removed. -/
theorem few_roots (hk : 32 ≤ k) (hd : k - 2 ≤ S.card)
    (ha : A ⊆ S) (hm : (S.card : ℝ) / 2 ≤ A.card) :
    (#{T ∈ powersetCard (k - 2) S | ((T ∩ A).card : ℝ) < k / 32} : ℝ) ≤
      (S.card.choose (k - 2) : ℝ) * exp (-(k : ℝ) / 4) := by
  have hp : 0 < S.card := by omega
  have hw (u : Fin n) : 0 ≤ penalty A u := (exp_pos _).le
  have he := S.esymmSum_div_choose_le_avg_pow (k := k - 2) (by omega) hd (x := penalty A)
    (fun u _ ↦ hw u)
  have hf := he.trans (pow_le_pow_left₀
    (div_nonneg (sum_nonneg fun u _ ↦ hw u) (by positivity)) (penalty_sum ha hm hp) _)
  rw [esymmSum_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hd)), ← exp_nat_mul] at hf
  let R := powersetCard (k - 2) S
  let B := R.filter fun T ↦ ((T ∩ A).card : ℝ) < k / 32
  have hc : (B.card : ℝ) * exp (-(k : ℝ) / 32) ≤ ∑ T ∈ R, ∏ u ∈ T, penalty A u := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun T hT ↦ ?_) (sum_le_sum_of_subset_of_nonneg
      (show B ⊆ R from filter_subset _ _) (fun _ _ _ ↦ prod_nonneg fun u _ ↦ hw u))
    rw [penalty_prod, exp_le_exp]
    linarith only [(mem_filter.mp hT).2]
  change (B.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (exp_pos (-(k : ℝ) / 32))
  refine (hc.trans hf).trans ?_
  rw [mul_assoc, ← exp_add, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  have hl : (32 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hl]

end

end

end Papers.arxiv_2611_05981.Obstruction
