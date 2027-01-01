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

public import Papers.arxiv_2611_05981.RepairBlockedMark
public import Papers.arxiv_2611_05981.RepairForcingCount
public import Papers.arxiv_2611_05981.RepairForcingMoment
public import Papers.arxiv_2611_05981.EscapeIsolated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Many unforced variables in the isolated-root regime

At the lower density, the number of occurrences with a unique true literal
has mean at most one eighth of the number of variables. The probability
that more than half the variables are forced is exponentially small.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation Escape Connectivity

variable {n k m : ℕ}

theorem forcedVars_card_le (z : Assignment n) (S : Multiset (RandomClause n k)) :
    (forcedVars z S).card ≤ S.countP (forcesIn z univ) := by
  induction S using Multiset.induction_on with
  | empty =>
    have h : forcedVars z (0 : Multiset (RandomClause n k)) = ∅ := by ext; simp
    simp [h]
  | cons c S ih =>
    by_cases h : forcesIn z univ c
    · rw [Multiset.countP_cons_of_pos _ h]
      obtain ⟨i, _, hi⟩ := h
      refine (card_le_card ?_).trans ((card_insert_le i (forcedVars z S)).trans
        (Nat.succ_le_succ ih))
      intro j hj
      obtain ⟨d, hd, hf⟩ := mem_forcedVars.mp hj
      rcases Multiset.mem_cons.mp hd with rfl | hd
      · exact mem_insert.mpr (Or.inl (singleton_injective (hf.symm.trans hi)))
      · exact mem_insert.mpr (Or.inr (mem_forcedVars.mpr ⟨d, hd, hf⟩))
    · rw [Multiset.countP_cons_of_neg _ h]
      refine (card_le_card ?_).trans ih
      intro j hj
      obtain ⟨d, hd, hf⟩ := mem_forcedVars.mp hj
      rcases Multiset.mem_cons.mp hd with rfl | hd
      · exact (h ⟨j, mem_univ _, hf⟩).elim
      · exact mem_forcedVars.mpr ⟨d, hd, hf⟩

theorem isolated_forcing_density (hk : 4 ≤ k) (hkn : k ≤ n)
    (hm : (m : ℝ) / n ≤ isolatedDensity k) :
    m ≤ 2 ^ k * n ∧ (m : ℝ) * (k / (2 : ℝ) ^ k) ≤ (n : ℝ) / 8 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by positivity
  have hl : 4 * Real.log k ≤ (k : ℝ) ^ 2 := by
    linarith only [Real.log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hk' hp.le]
  rw [isolatedDensity, ite_eq_left (by omega)] at hm
  have h : (m : ℝ) / n ≤ 2 ^ k / (8 * (k : ℝ)) := by
    refine hm.trans ?_
    field_simp
    linarith only [hl]
  constructor
  · have he : (m : ℝ) / n ≤ 2 ^ k :=
      h.trans (div_le_self (by positivity) (by linarith only [hk']))
    exact_mod_cast (div_le_iff₀ hn).mp he
  · field_simp at h ⊢
    linarith only [h]

/-- Half the variables suffice as candidate singleton roots. -/
theorem forcedVars_tail (hk : 40 ≤ k) (hkn : k ≤ n) (hm : (m : ℝ) / n ≤ isolatedDensity k)
    (z : Assignment n) :
    poissonMass (clauseWeight hkn) (fun S ↦
      if (n : ℝ) / 2 < (forcedVars z S).card then 1 else 0) m ≤
      Real.exp (-10 * repairScale k ^ 8 * n) := by
  let g : RandomClause n k → ℝ := fun c ↦ if forcesIn z univ c then 1 else 0
  have he : (∑ c, clauseWeight hkn c * (Real.exp (g c) - 1)) =
      (∑ c, if forcesIn z univ c then clauseWeight hkn c else 0) * (Real.exp 1 - 1) := by
    rw [sum_mul]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h : forcesIn z univ c <;> simp [g, h]
  refine (poisson_exponential (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    m g ((n : ℝ) / 2) (fun S ↦ (n : ℝ) / 2 < (forcedVars z S).card) ?_).trans ?_
  · intro j d hd
    have ht := hd.le.trans (Nat.cast_le.mpr (forcedVars_card_le z (bag d)))
    rw [countP_bag] at ht
    simpa only [g, sum_boole] using ht
  apply Real.exp_monotone
  rw [he, ← mul_assoc]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf := forcesIn_mass (by omega) hkn z univ
  rw [card_fin, mul_div_cancel_right₀ _ hn.ne'] at hf
  have hh := (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg m)).trans
    (isolated_forcing_density (by omega) hkn hm).2
  have hu := mul_le_mul hh (show Real.exp 1 - 1 ≤ 2 by linarith [Real.exp_one_lt_three])
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)) (by positivity)
  obtain ⟨hp, hb, hr⟩ := repairScale_bounds (k := k) (by omega)
  have hs : repairScale k ^ 8 ≤ 1 / 40 := by
    refine (pow_le_of_le_one hp.le hr.le (by decide : 8 ≠ 0)).trans (hb.trans ?_)
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  linarith only [hu, mul_le_mul_of_nonneg_right hs hn.le]

end

end Papers.arxiv_2611_05981.LocalRepair
