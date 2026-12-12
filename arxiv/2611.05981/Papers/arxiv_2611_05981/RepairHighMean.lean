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

public import Papers.arxiv_2611_05981.RepairHighRate
import Papers.arxiv_2611_05981.ForwardForcingSmall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected number of roots near excessive one-true degrees

The deterministic degree charge is bounded by the fourth-power moment of
each degree. Independence evaluates this moment at fixed clause count,
and the Poisson generating function sums it over all clause counts.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset ForcingDrift Augmentation ProbabilityTheory ConnectEvents

variable {n k m r : ℕ}

private theorem high_cost (k r l : ℕ) :
    ((if k ^ 4 < l then (1 + k * l) * ballBound k (k ^ 4) (r + 1) else 0 : ℕ) : ℝ) ≤
      highFactor k r * 4 ^ l := by
  split
  · next h =>
    have hl : (l : ℝ) ≤ 2 ^ l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
    have hD := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.le
    have hl' : 1 + (k : ℝ) * l ≤ (1 + (k : ℝ)) * 2 ^ l := by
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ (by norm_num)) (mul_le_mul_of_nonneg_left hl (by positivity))
    push_cast
    rw [highFactor, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)) hD
      (by positivity) (by positivity)).trans_eq ?_
    ring
  · rw [Nat.cast_zero]
    exact mul_nonneg (highFactor_nonneg _ _) (by positivity)

private theorem charge (r : ℕ) (z : Assignment n) (S : Multiset (RandomClause n k)) :
    highTotal r z S ≤ ∑ u : Fin n, highFactor k r * 4 ^ S.countP (degreeMark z u) := by
  have hw : ∀ j, (drawFormula (indexed S) j).vars.card ≤ k := fun j ↦
    (mem_powersetCard.mp (indexed S j).1.property).2.le
  refine (Nat.cast_le.mpr (high_card hw (forcing (drawFormula (indexed S)) univ z)
    (r + 1) (k ^ 4))).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun u _ ↦ ?_
  rw [degree_count]
  exact high_cost k r _

private theorem fixed_degree (hkn : k ≤ n) (z : Assignment n) (u : Fin n) (j : ℕ) :
    (∑ d : FormulaDraw n k j,
      (∏ i, clauseWeight hkn (d i)) * 4 ^ (bag d).countP (degreeMark z u)) =
        degreePGF hkn z u ^ j := by
  have ht (d : FormulaDraw n k j) :
      (4 : ℝ) ^ (bag d).countP (degreeMark z u) =
        ∏ i, if degreeMark z u (d i) then 4 else 1 := by
    rw [countP_bag, ← prod_const, prod_filter]
  simp only [ht, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin j ↦ fun c ↦
    clauseWeight hkn c * (if degreeMark z u c then 4 else 1)), prod_const, card_fin]
  rfl

private theorem fixed_high (hkn : k ≤ n) (z : Assignment n) (j : ℕ) :
    fixedMass (clauseWeight hkn) (highTotal r z) j ≤
      ∑ u : Fin n, highFactor k r * degreePGF hkn z u ^ j := by
  have ht (d : FormulaDraw n k j) : 0 ≤ ∏ i, clauseWeight hkn (d i) :=
    prod_nonneg fun i _ ↦ (clauseWeight_pos hkn _).le
  refine (sum_le_sum (fun d _ ↦ mul_le_mul_of_nonneg_left (charge r z (bag d)) (ht d))).trans_eq ?_
  simp only [mul_sum, mul_left_comm (∏ i, clauseWeight hkn _) (highFactor k r)]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sum, fixed_degree]

private theorem pgf_sum (m : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j} * x ^ j)
      (Real.exp (m * (x - 1))) := by
  simpa only [← ForwardForcing.countMass_eq, NNReal.coe_natCast] using
    ForwardForcing.count_pgf (m : ℝ) x

/-- The high-degree cost in the Poissonized one-true formula, uniformly in
the dimension, assignment, density and all tested radii. -/
theorem high_mean (hk : Large k) (hkn : k ≤ n) (hm : (m : ℝ) / n ≤ repairDensity k)
    (z : Assignment n) {r : ℕ} (hr : (r : ℝ) ≤ 26 * Real.log k) :
    poissonMass (clauseWeight hkn) (highTotal r z) m ≤ n / 64 := by
  have hs := hasSum_sum (s := univ) fun u : Fin n ↦ fun _ ↦
    (pgf_sum m (degreePGF hkn z u)).mul_left (highFactor k r)
  have hle (j : ℕ) :
      (poissonMeasure m).real {j} * fixedMass (clauseWeight hkn) (highTotal r z) j ≤
        ∑ u : Fin n, highFactor k r * ((poissonMeasure m).real {j} * degreePGF hkn z u ^ j) := by
    simp only [mul_left_comm (highFactor k r) ((poissonMeasure m).real {j})]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (fixed_high hkn z j) (by positivity)
  have hp (j : ℕ) : 0 ≤
      (poissonMeasure m).real {j} * fixedMass (clauseWeight hkn) (highTotal r z) j :=
    mul_nonneg (by positivity) (sum_nonneg fun d _ ↦ mul_nonneg
      (prod_nonneg fun i _ ↦ (clauseWeight_pos hkn _).le) (Nat.cast_nonneg _))
  refine (hasSum_le hle (hs.summable.of_nonneg_of_le hp hle).hasSum hs).trans ?_
  refine (sum_le_sum (fun u _ ↦ high_budget hk hkn hm z u hr)).trans_eq ?_
  rw [sum_const, card_fin, nsmul_eq_mul]
  ring

end

end Papers.arxiv_2611_05981.LocalRepair
