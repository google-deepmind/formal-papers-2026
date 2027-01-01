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

public import Papers.arxiv_2611_05981.ExcessScopes
public import Papers.arxiv_2611_05981.ObstructionSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moment of the contribution from scopes with two or more hits
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}

/-- The weight of a scope, set to zero when there is no excess incidence. -/
@[expose] def bump (U : Finset (Fin n)) (a : ℝ) (S : Finset (Fin n)) :=
  if 2 ≤ (S ∩ U).card then a ^ surplus U S else 0

theorem bump_nonneg (U : Finset (Fin n)) (ha : 0 ≤ a) (S : Finset (Fin n)) :
    0 ≤ bump U a S := ite_nonneg (pow_nonneg ha _) le_rfl

theorem bump_ge (U : Finset (Fin n)) (a : ℝ) (S : Finset (Fin n)) :
    a ^ surplus U S ≤ bump U a S + 1 := by
  by_cases h : 2 ≤ (S ∩ U).card
  · rw [bump, ite_eq_left h]
    exact le_add_of_nonneg_right zero_le_one
  · simp [bump, h, surplus, show (S ∩ U).card - 1 = 0 by omega]

theorem bump_eq (k : ℕ) (U : Finset (Fin n)) (a : ℝ) (s : Scope n k) :
    bump U a s.val = ∑ j ∈ range (k + 1),
      if (s.val ∩ U).card = j + 2 then a ^ (j + 1) else 0 := by
  have hc := card_le_card (inter_subset_left (s₁ := s.val) (s₂ := U))
  have hs := (mem_powersetCard.mp s.property).2
  by_cases h : 2 ≤ (s.val ∩ U).card
  · rw [sum_eq_single_of_mem ((s.val ∩ U).card - 2) (mem_range.mpr (by omega)), bump,
      ite_eq_left h, ite_eq_left (by omega : (s.val ∩ U).card = (s.val ∩ U).card - 2 + 2)]
    · exact congrArg (a ^ ·) (by unfold surplus; omega)
    · intro j _ hj
      exact ite_eq_right (by omega)
  · rw [bump, ite_eq_right h]
    exact (sum_eq_zero fun j _ ↦ ite_eq_right (by omega)).symm

theorem bump_sum (hn : 0 < n) (hkn : k ≤ n) (U : Finset (Fin n))
    (ha : 0 ≤ a) (hl : a * ((k : ℝ) * U.card / n) ≤ 1 / 2) :
    (∑ s : Scope n k, bump U a s.val) / (n.choose k : ℝ) ≤
      2 * a * ((k : ℝ) * U.card / n) ^ 2 := by
  let p := (k : ℝ) * U.card / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hg : ∑ j ∈ range (k + 1), (a * p) ^ j ≤ 2 := by
    simpa using geometric (B := 1) zero_le_one (mul_nonneg ha hp) (by rwa [one_mul]) k
  simp only [bump_eq k U a]
  rw [sum_comm, sum_div]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hg
    (show 0 ≤ a * p ^ 2 by positivity)) (le_of_eq (by unfold p; ring)))
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (hit_prob hn hkn (j + 2) U) (pow_nonneg ha _)).trans_eq ?_
  change p ^ (j + 2) * a ^ (j + 1) = _
  rw [pow_add, pow_succ, mul_pow]
  ring

end

end

end Papers.arxiv_2611_05981.Excess
