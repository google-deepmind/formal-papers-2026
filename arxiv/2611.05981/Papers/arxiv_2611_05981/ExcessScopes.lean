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

public import Papers.arxiv_2611_05981.ExcessScore
public import Papers.arxiv_2611_05981.OverlapIdentity
public import Papers.arxiv_2611_05981.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Factorial moments of scope intersections
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}

theorem intersection_count (hj : j ≤ k) (U : Finset (Fin n)) :
    ∑ s : Scope n k, (((s.val ∩ U).card.choose j) : ℝ) =
      ((n - j).choose (k - j) : ℝ) * U.card.choose j := by
  have hh (S : Finset (Fin n)) : (powersetCard j S).filter (· ⊆ U) =
      powersetCard j (S ∩ U) := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have ht := Weighted.sum_scope_subsets (n := n) hj (fun B ↦ if B ⊆ U then 1 else 0)
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hh, card_powersetCard, univ_inter]
    using ht

theorem intersection_moment (hn : 0 < n) (hkn : k ≤ n) (hj : j ≤ k)
    (U : Finset (Fin n)) :
    (∑ s : Scope n k, (((s.val ∩ U).card.choose j) : ℝ)) / n.choose k ≤
      ((k : ℝ) * U.card / n) ^ j := by
  have ht : (n.choose k : ℝ) * k.choose j =
      (n.choose j : ℝ) * (n - j).choose (k - j) := by
    exact_mod_cast Nat.choose_mul (n := n) hj
  have hk := Nat.choose_pos hkn
  have hp := Nat.choose_pos (hj.trans hkn)
  rw [intersection_count hj]
  calc
    _ = (k.choose j : ℝ) * ((U.card.choose j : ℝ) / n.choose j) := by
      field_simp
      linear_combination -(U.card.choose j : ℝ) * ht
    _ ≤ (k : ℝ) ^ j * ((U.card : ℝ) / n) ^ j :=
      mul_le_mul (by exact_mod_cast Nat.choose_le_pow k j) (scopeInAgreementSet hn
        (hj.trans hkn) U) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

theorem hit_prob (hn : 0 < n) (hkn : k ≤ n) (j : ℕ) (U : Finset (Fin n)) :
    (#{s : Scope n k | (s.val ∩ U).card = j} : ℝ) / n.choose k ≤
      ((k : ℝ) * U.card / n) ^ j := by
  by_cases hj : j ≤ k
  · refine le_trans ?_ (intersection_moment hn hkn hj U)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sum_boole]
    refine sum_le_sum fun s _ ↦ ?_
    split
    · next he => simp [he]
    · positivity
  · have hs (s : Scope n k) : (s.val ∩ U).card ≠ j := by
      have he := card_le_card (inter_subset_left (s₁ := s.val) (s₂ := U))
      have hh := (mem_powersetCard.mp s.property).2
      omega
    simp only [hs, filter_false, card_empty, Nat.cast_zero, zero_div]
    positivity

end

end

end Papers.arxiv_2611_05981.Excess
