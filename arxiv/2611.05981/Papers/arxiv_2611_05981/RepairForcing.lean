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

public import Papers.arxiv_2611_05981.RepairForcingCount
public import Papers.arxiv_2611_05981.RepairForcingRate
public import Papers.arxiv_2611_05981.RepairForcingMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Forcing counts in Lemma 7.11(ii)

Use the exponential mark of the forcing event for each fixed variable
set, then sum the resulting geometric weights over the powerset.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Augmentation ConnectEvents Spread Connectivity

variable {n k m : ℕ}

private theorem single_set (hk : 2 ≤ k) (hl : 10000 ≤ Real.log k) (hn : 0 < n)
    (hkn : k ≤ n) (hm : (m : ℝ) / n ≤ repairDensity k) (z : Assignment n)
    (B : Finset (Fin n)) (hb : repairScale k ^ 4 * n ≤ B.card) :
    poissonMass (clauseWeight hkn) (fun S ↦
      if Real.log k ^ 8 * B.card < ((forcedIn (drawFormula (indexed S)) (kept S z) z B).card : ℝ)
        then 1 else 0) m ≤
      Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ B.card := by
  let g : RandomClause n k → ℝ := fun c ↦ if forcesIn z B c then 1 else 0
  have he : (∑ c, clauseWeight hkn c * (Real.exp (g c) - 1)) =
      (∑ c, if forcesIn z B c then clauseWeight hkn c else 0) * (Real.exp 1 - 1) := by
    rw [sum_mul]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h : forcesIn z B c <;> simp [g, h]
  have hp := (repairScale_bounds hk).1
  refine (poisson_exponential (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    m g (Real.log k ^ 8 * B.card) (fun S ↦ Real.log k ^ 8 * B.card <
      ((forcedIn (drawFormula (indexed S)) (kept S z) z B).card : ℝ)) ?_).trans ?_
  · intro j d hd
    rw [card_forcedIn, countP_bag] at hd
    simpa only [g, sum_boole] using hd.le
  rw [he]
  have hmass := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (forcesIn_mass (by omega) hkn z B)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one))) (Nat.cast_nonneg m)
  refine (Real.exp_monotone ((sub_le_sub hmass le_rfl).trans
    (forcing_rate hk hl hn hm B.card))).trans ?_
  rw [Real.exp_add, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.exp_monotone (by linarith only [hb])) (by positivity)

/-- Sum the common geometric error bound over all variable sets. -/
theorem repair_sum_sets (hk : 2 ≤ k) (n : ℕ) :
    ∑ B ∈ (univ : Finset (Fin n)).powerset,
      Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ B.card ≤
      Real.exp (-10 * repairScale k ^ 8 * n) := by
  obtain ⟨hp, _, hr⟩ := repairScale_bounds hk
  have h := prod_one_add (f := fun _ : Fin n ↦ repairScale k ^ 4) univ
  simp only [prod_const, card_fin] at h
  rw [← mul_sum, ← h]
  have hpow := pow_le_pow_left₀ (by positivity)
    ((add_comm 1 _).le.trans (Real.add_one_le_exp (repairScale k ^ 4))) n
  refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_monotone
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le hr.le (show 4 ≤ 8 by decide)) (Nat.cast_nonneg n)]

/-- Lemma 7.11(ii), uniformly in the starting assignment. -/
theorem eventual_forcing :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ∀ z,
        poissonMass (clauseWeight hkn) (fun S ↦ if ∃ B : Finset (Fin n),
          repairScale k ^ 4 * n ≤ B.card ∧ B.card ≤ ⌈2 * repairScale k * n⌉₊ ∧
            Real.log k ^ 8 * B.card <
              ((forcedIn (drawFormula (indexed S)) (kept S z) z B).card : ℝ)
          then 1 else 0) m ≤ Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10000]
      with k hk hl
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro hkn m hm z
  let U := (univ : Finset (Fin n)).powerset.filter fun B ↦ repairScale k ^ 4 * n ≤ B.card
  refine (poisson_union (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn) m U
    (fun B S ↦ Real.log k ^ 8 * B.card <
      ((forcedIn (drawFormula (indexed S)) (kept S z) z B).card : ℝ))
    (fun S ↦ ∃ B : Finset (Fin n), repairScale k ^ 4 * n ≤ B.card ∧
      B.card ≤ ⌈2 * repairScale k * n⌉₊ ∧ Real.log k ^ 8 * B.card <
        ((forcedIn (drawFormula (indexed S)) (kept S z) z B).card : ℝ)) ?_).trans ?_
  · rintro S ⟨B, hb, _, hv⟩
    exact ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B), hb⟩, hv⟩
  refine (sum_le_sum (fun B hB ↦ single_set hk hl hn hkn hm z B (mem_filter.mp hB).2)).trans
    (le_trans ?_ (repair_sum_sets hk n))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)

end

end Papers.arxiv_2611_05981.LocalRepair
