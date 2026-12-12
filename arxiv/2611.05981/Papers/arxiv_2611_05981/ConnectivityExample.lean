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

public import Papers.arxiv_2611_05981.ConnectivityFlow
public import Papers.arxiv_2611_05981.EscapeWitnessKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A positive clause count for the hypotheses of the connectivity reduction

We use single flips at roots with no incident active clause. For Poisson
mean one, the empty draw alone gives enough expected flow. The finite-size
condition on the repair scale forces the initial set and the set of exceptional
clauses to be empty. This verifies consistency of the hypotheses independently
of the large-dimension estimates.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset Augmentation ConnectEvents Escape ProbabilityTheory Spread

variable {n k L : ℕ} {ρ : ℝ}

/-- Keep the walk endpoint as the repair target. -/
@[expose] def keepEndpoint : RepairRule n k := fun _ _ y W ↦ some (W, y)

/-- If both allowed cardinalities round down to zero, no exceptional clause
needs repair and the endpoint already satisfies the whole draw. -/
theorem repairs_empty_set (hp : 0 < ρ) (hr : ρ < 1) (hs : ρ ^ 2 * n < 1)
    (S : Multiset (RandomClause n k)) (z : Assignment n) {t : ℕ} (us : Schedule n t)
    (he : ((exceptionalClauses S z (endpoint z us S)).card : ℝ) ≤ ρ ^ 4 * n) :
    Repairs keepEndpoint ρ S z (endpoint z us S) := by
  have hz := endpoint_satisfies S z us
  have ht : Satisfies (drawFormula (indexed S)) univ (endpoint z us S) := by
    intro j _
    by_cases hj : j ∈ kept S z
    · exact hz j hj
    by_contra ha
    have hj' : j ∈ exceptionalClauses S z (endpoint z us S) := by
      refine mem_filter.mpr ⟨mem_univ _, hj, ?_⟩
      unfold drawFormula at ha
      rw [not_nonempty_iff_eq_empty.mp ha, card_empty]
      decide
    have h1 : 1 ≤ ((exceptionalClauses S z (endpoint z us S)).card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨j, hj'⟩)
    exact (not_le.mpr hs) (h1.trans (he.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hr.le (by decide : 2 ≤ 4))
        (Nat.cast_nonneg _))))
  intro W hw
  have hw' : W = ∅ := by
    by_contra h
    have h1 : 1 ≤ (W.card : ℝ) := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    linarith
  subst W
  refine ⟨∅, endpoint z us S, rfl, isGoodRepair_of_size ?_ hp hr ?_⟩
  · refine isRepair_of_progress hz le_rfl ht (agreesOutside_iff.mpr fun _ _ ↦ rfl) ?_
    intro J a _ ha hne
    exact (hne (funext fun i ↦ agreesOutside_iff.mp ha i (notMem_empty i))).elim
  · simp only [card_empty, Nat.cast_zero, mul_zero, zero_add]
    positivity

theorem no_repair_failure (hp : 0 < ρ) (hr : ρ < 1) (hs : ρ ^ 2 * n < 1)
    (t : ℕ) (reg : Set (Multiset (RandomClause n k))) (z : Assignment n)
    (S : Multiset (RandomClause n k)) :
    repairFailureRate t ρ reg keepEndpoint z S = 0 := by
  classical
  have h (us : Schedule n t) : ¬(S ∈ reg ∧
      ((exceptionalClauses S z (endpoint z us S)).card : ℝ) ≤ ρ ^ 4 * n ∧
      ¬Repairs keepEndpoint ρ S z (endpoint z us S)) :=
    fun hbad ↦ hbad.2.2 (repairs_empty_set hp hr hs S z us hbad.2.1)
  unfold endpoint at h
  simp only [repairFailureRate, scheduleRate, ite_eq_right (h _), sum_const_zero, zero_div]

/-- For Poisson mean one it suffices that the score is maximal on the
empty formula when the required fraction is at most one third. -/
theorem mean_one (hn : 0 < n) (hkn : k ≤ n) (hk : 4 * treeTolerance k ≤ 1 / 3)
    {g : Scores n k} (hg : MarkedScore L g) (h0 : ∀ z i, g 0 z i = 1) :
    ScoreMean hkn 1 g := by
  intro z
  have hn' : 0 < (n : ℝ) := by positivity
  have hf (S : Multiset (RandomClause n k)) : total g z S / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hg.bounds z S).1 hn'.le, (div_le_one hn').mpr (hg.bounds z S).2⟩
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have hw' := sum_clauseWeight hkn
  have ht := (poissonMass_summable hw hw' hf 1).le_tsum 0
    (fun j _ ↦ mul_nonneg (by positivity) (fixedMass_mem hw hw' hf j).1)
  have he : fixedMass (clauseWeight hkn) (fun S ↦ total g z S / n) 0 = 1 := by
    simp [fixedMass, bag, total, alive, h0, hn'.ne']
  rw [he, mul_one, poissonMeasure_real_singleton] at ht
  have hp : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
  apply (le_div_iff₀ hn').mp
  refine (hk.trans hp).trans ?_
  simp only [poissonMass, fixedMass, ← mul_div_assoc, ← sum_div, tsum_div_const,
    Nat.cast_one, NNReal.coe_one, pow_zero, Nat.factorial_zero, mul_one, div_one] at ht ⊢
  exact ht

private theorem log_bounds :
    1 / 16 ≤ Real.log (Real.log 3) ∧ Real.log (Real.log 3) ≤ 1 / 10 := by
  have hp : 0 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hi : (Real.log 3)⁻¹ ≤ 15 / 16 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith [Real.log_three_gt_d9]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp, Real.log_three_lt_d9]⟩

/-- One clause on three variables lies within both density bounds already
at a parameter of one half. This does not assert an asymptotic threshold. -/
theorem one_clause_density {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    1 / 3 ≤ connectivityDensity 3 γ ∧ 1 / 3 ≤ repairDensity 3 := by
  obtain ⟨hl, hu⟩ := log_bounds
  have hp : 0 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hq : 0 < Real.log (Real.log 3) := by linarith
  have h1 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have he : 3 / 4 ≤ Real.log (Real.log 3) ^ (1 / 16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (16 : ℕ) ≠ 0) (by positivity)
    rw [one_div, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_inv_natCast_pow
      hq.le (by decide)]
    exact le_trans (by norm_num) hl
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) he
  have ht : 6 * Real.log (Real.log 3) ^ 2 / Real.log 3 ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hq.le hu 2, pow_le_pow_left₀ zero_le_one h1 2]
  have hpos : 0 ≤ (Real.log (Real.log 3) + 1 / 2) / Real.log 3 := by positivity
  rw [connectivityDensity, repairDensity, ite_eq_left (by decide), ite_eq_left (by decide)]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem width_three_score : 4 * treeTolerance 3 ≤ 1 / 3 := by
  have hp : 0 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hu : Real.log 3 ≤ 11 / 10 := by linarith [Real.log_three_lt_d9]
  rw [treeTolerance, ite_eq_left (by decide)]
  norm_num only [Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ hp hu 10]

/-- A simultaneous witness of both inputs of the reduction, with a positive
clause count in both density ranges. The repair test holds for every schedule. -/
theorem flow_repair_witness {γ : ℝ} (hγ : 1 / 2 ≤ γ) (D T : ℕ) :
    1 / 3 ≤ connectivityDensity 3 γ ∧ 1 / 3 ≤ repairDensity 3 ∧
      FlowAndRepair (le_refl 3) 1 T D keepEndpoint := by
  obtain ⟨hc, hr⟩ := one_clause_density hγ
  refine ⟨hc, hr, ?_, ?_⟩
  · obtain ⟨K, hu, hd⟩ := isolated_updates (n := 3) (k := 3) D
    refine ⟨K, 1, isolated, hu, ?_, isolated_marked, hd,
      mean_one (by decide) _ width_three_score isolated_marked isolated_empty⟩
    exact Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by norm_num)) _)
  · intro _ z
    obtain ⟨hp, hb, hr⟩ := repairScale_bounds (k := 3) (by decide)
    have hs : repairScale 3 ^ 2 * (↑(3 : ℕ) : ℝ) < 1 := by
      have h := pow_le_pow_left₀ hp.le hb 2
      norm_num at h ⊢
      linarith
    simp [poissonMass, fixedMass, no_repair_failure hp hr hs, (Real.exp_pos _).le]

end

end Papers.arxiv_2611_05981.Connectivity
