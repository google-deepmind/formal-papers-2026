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

public import Papers.arxiv_2611_05981.PlantPrefix
public import Papers.arxiv_2611_05981.ObstructionSample
import PaperLib.Analysis.Convex.Maclaurin

/-!
# Two partners in a large prescribed set
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}

open Obstruction

theorem wide_log (hk : Large k) : 16 * log k ^ 2 ≤ (k : ℝ) := by
  have he := add_one_le_exp (log k - (log (log k) + log (log k)))
  rw [exp_sub, exp_add, exp_log hk.kpos, exp_log hk.lpos] at he
  rw [sq]
  exact (le_div_iff₀ (mul_pos hk.lpos hk.lpos)).mp (by linarith only [he, hk.hl, hk.hbl])

theorem sparse_penalty (hi : 0 < i) (hs : 0 < S.card) (ha : A ⊆ S)
    (hm : 4 * (S.card : ℝ) ≤ i * A.card) :
    (∑ v ∈ S, penalty A v) / S.card ≤ exp (-(2 / (i : ℝ))) := by
  have he : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have hu (v : Fin n) : penalty A v = 1 + (if v ∈ A then exp (-1) - 1 else 0) := by
    by_cases h : v ∈ A <;> simp [penalty, h]
  rw [sum_congr rfl (fun v _ ↦ hu v), sum_add_distrib, sum_ite_mem,
    inter_eq_right.mpr ha, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs)]
  have hh : 2 / (i : ℝ) * S.card ≤ A.card / (2 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hm]
  linarith only [hh, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg A.card)]

theorem few_partners (hi : 0 < i) (hs : i ≤ S.card) (ha : A ⊆ S)
    (hm : 4 * (S.card : ℝ) ≤ i * A.card) :
    (#{T ∈ powersetCard i S | (T ∩ A).card ≤ 1} : ℝ) ≤ (S.card.choose i : ℝ) / 2 := by
  have hp := hi.trans_le hs
  have hw (v : Fin n) : 0 ≤ penalty A v := (exp_pos _).le
  have he := S.esymmSum_div_choose_le_avg_pow hi hs (x := penalty A) (fun v _ ↦ hw v)
  have hf := he.trans (pow_le_pow_left₀ (div_nonneg
    (sum_nonneg fun v _ ↦ hw v) (by positivity)) (sparse_penalty hi hp ha hm) _)
  rw [esymmSum_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hs)), ← exp_nat_mul,
    mul_neg, mul_div_cancel₀ _ (Nat.cast_pos.mpr hi).ne'] at hf
  let D := powersetCard i S
  let B := D.filter fun T ↦ (T ∩ A).card ≤ 1
  have hc : (B.card : ℝ) * exp (-1) ≤ ∑ T ∈ D, ∏ v ∈ T, penalty A v := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun T hT ↦ ?_) (sum_le_sum_of_subset_of_nonneg
      (show B ⊆ D from filter_subset _ _) (fun _ _ _ ↦ prod_nonneg fun v _ ↦ hw v))
    rw [penalty_prod, exp_le_exp, neg_le_neg_iff]
    exact_mod_cast (mem_filter.mp hT).2
  change (B.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (exp_pos (-1))
  refine (hc.trans hf).trans ?_
  rw [show (-2 : ℝ) = -1 + -1 by norm_num, exp_add]
  have hl : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  linarith only [mul_le_mul_of_nonneg_right hl
    (mul_nonneg (exp_pos (-1)).le (Nat.cast_nonneg (S.card.choose i)))]

/-- The absolute expansion threshold rₖ n in Lemma 8.14. -/
@[expose] def radius (k n : ℕ) := (n : ℝ) / log k ^ 2

theorem radius_pos (hk : Large k) (hn : k ≤ n) : 0 < radius k n :=
  div_pos (hk.kpos.trans_le (Nat.cast_le.mpr hn)) (pow_pos hk.lpos _)

theorem radius_lower (hk : Large k) (hn : k ≤ n) : 16 ≤ radius k n :=
  (le_div_iff₀ (pow_pos hk.lpos 2)).mpr ((wide_log hk).trans (Nat.cast_le.mpr hn))

theorem four_means (hk : Large k) (hn : k ≤ n) :
    4 * expectedUnforced k n ≤ radius k n := by
  have ht := (Witness.prefix_bounds hk hn).1
  have he : exp (-Witness.prefixRate k n) ≤ 1 / (k : ℝ) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hk.kpos ((exp_log hk.kpos).symm.trans_le (exp_le_exp.mpr ht))
  rw [Witness.mean_eq hk.hk hn, radius, le_div_iff₀ (pow_pos hk.lpos _)]
  have hl := mul_le_mul_of_nonneg_right he hk.kpos.le
  rw [one_div, inv_mul_cancel₀ hk.kpos.ne'] at hl
  have hs : 4 * log k ^ 2 ≤ (k : ℝ) := by linarith only [wide_log hk, sq_nonneg (log k)]
  have hh := mul_le_mul_of_nonneg_left hs (exp_pos (-Witness.prefixRate k n)).le
  linarith only [mul_le_mul_of_nonneg_left (hh.trans hl) (Nat.cast_nonneg n)]

theorem partner_range (hk : Large k) (hn : k ≤ n) (ha : radius k n ≤ A.card) (hv : v ∈ A) :
    4 * (↑(univ.erase v).card : ℝ) ≤ ↑(k - 1 : ℕ) * (↑(A.erase v).card : ℝ) := by
  have hl := (radius_lower hk hn).trans ha
  have hv' : 1 ≤ A.card := card_pos.mpr ⟨v, hv⟩
  have hw : (16 : ℝ) ≤ k := by exact_mod_cast Witness.large_width hk
  have he : 16 * (n : ℝ) ≤ k * (A.card : ℝ) := by
    linarith only [(div_le_iff₀ (pow_pos hk.lpos 2)).mp ha,
      mul_le_mul_of_nonneg_right (wide_log hk) (Nat.cast_nonneg A.card)]
  have ht := hk.hk
  rw [card_erase_of_mem (mem_univ v), card_fin, card_erase_of_mem hv,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub hv', Nat.cast_one]
  have hh := mul_le_mul (show (k : ℝ) / 2 ≤ k - 1 by linarith)
    (show (A.card : ℝ) / 2 ≤ A.card - 1 by linarith) (by positivity) (by linarith)
  linarith only [hh, he]

end

end

end Papers.arxiv_2611_05981.Planted
