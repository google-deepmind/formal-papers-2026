/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.CostedLoop

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Executing the zero-terminated reciprocal series (Algorithm 3)

Call the estimator, add the new product to the running sum, and stop on the first zero.
The distribution of the number of nonzero samples follows by unfolding this loop. The
conditional laws used in its analysis retain both counters on every sample, including
the final zero.
-/

public section

open Finset Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2608_08616

/-- Running partial sum `W_j` and running product `P_j` tracked across nonzero iterations of
**Algorithm 3 (`RecipEst`)**. -/
@[ext]
structure RecipPair where
  /-- Running partial sum `W_j = 1 + Y_1 + ... + Y_1 ... Y_j`. -/
  partialSum : ℝ
  /-- Running product `P_j = Y_1 ... Y_j`. -/
  prod : ℝ

/-- Iterated partial-sum/product distribution for `j` i.i.d. nonzero draws from `μ_nz`,
starting at `⟨1, 1⟩` with zero cost and charging one step per iteration. -/
@[expose] noncomputable def recipIterPMF (μ_nz : CostedPMF ℝ) : ℕ → CostedPMF RecipPair
  | 0 => costPure ⟨1, 1⟩
  | j + 1 =>
    costBind (recipIterPMF μ_nz j) fun wp =>
      costMap 1 (fun y => ⟨wp.partialSum + wp.prod * y, wp.prod * y⟩) μ_nz

/-- Conditional distribution of **Algorithm 3 (`RecipEst`)** given exactly `j` nonzero draws from
`μ_nz` followed by a terminating zero draw from `μ_z`. -/
@[expose] noncomputable def recipSeriesInner (μ_nz μ_z : CostedPMF ℝ) (j : ℕ) : CostedPMF ℝ :=
  costBind (recipIterPMF μ_nz j) fun wp =>
    costMap 1 (fun _ => wp.partialSum) μ_z

/-- One estimator invocation followed by a stop or a product and sum update. -/
@[expose] noncomputable def recipStep (μ : CostedPMF ℝ) (s : RecipPair) :
    CostedPMF (ℝ ⊕ RecipPair) :=
  costMap 1 (fun y => if y = 0 then Sum.inl s.partialSum
    else Sum.inr ⟨s.partialSum + s.prod * y, s.prod * y⟩) μ

/-- Algorithm 3. The state initially records the empty product and its contribution.
The only random input to each iteration is a fresh invocation of the supplied estimator. -/
@[expose] noncomputable def recipSeriesPMF (μ : CostedPMF ℝ) : CostedPMF ℝ :=
  loopPMF 1 (recipStep μ) ⟨1, 1⟩

/-- The chance of surviving the first n trials is the nth power of the nonzero probability. -/
lemma recipStep_running (μ : CostedPMF ℝ) (n : ℕ) (s : RecipPair) :
    loopRunning (recipStep μ) n s = ENNReal.ofReal (pmfNonzeroProb μ) ^ n := by
  induction n generalizing s with
  | zero => rw [loopRunning_zero, pow_zero]
  | succ n ih =>
    rw [loopRunning_succ, recipStep, costExp_costMap, zero_mul, zero_add, pow_succ]
    nth_rw 2 [pmfNonzeroProb_def]
    rw [← costExp_ite_eq_ofReal μ (fun y => y ≠ 0), ← costExp_zero_mul_left]
    refine costExp_congr _ _ _ fun y => ?_
    by_cases hy : y = 0 <;> simp [hy, ih]

theorem recipStep_terminates {μ : CostedPMF ℝ} (hτ : pmfNonzeroProb μ < 1) (s : RecipPair) :
    LoopTerminates (recipStep μ) s := by
  unfold LoopTerminates
  simp_rw [recipStep_running]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hτ)

/-- The first call terminates with probability one when every supported value is zero. -/
lemma recipSeriesPMF_stop {μ : CostedPMF ℝ} (hτ : pmfNonzeroProb μ < 1)
    (hz : ∀ y : CostedOutcome ℝ, y.val ≠ 0 → μ y = 0) :
    recipSeriesPMF μ = costMap 1 (fun _ => (1 : ℝ)) μ := by
  rw [recipSeriesPMF, loopPMF_unfold 1 (recipStep_terminates hτ), recipStep]
  refine Eq.trans ?_ (costBind_pure_right _)
  simp only [costBind, costMap, PMF.bind_map]
  refine PMF.ext fun z => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases he : y.val = 0
  · simp [Function.comp_apply, he]
  · rw [hz y he, zero_mul, zero_mul]

private lemma costBind_split {α β : Type*} (M : CostedPMF α) {K F G : α → CostedPMF β}
    {p q : ℝ≥0∞} (h : ∀ x z, K x z = p * F x z + q * G x z) (z : CostedOutcome β) :
    costBind M K z = p * costBind M F z + q * costBind M G z := by
  classical
  simp only [costBind, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun s => ?_
  simp only [addCost, PMF.map_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun y => ?_
  split
  · rw [h]; ring
  · simp

private lemma recipStep_split {μ μnz μz : CostedPMF ℝ} (hτ : pmfNonzeroProb μ < 1)
    (hn : ∀ y, ENNReal.ofReal (pmfNonzeroProb μ) * μnz y = if y.val ≠ 0 then μ y else 0)
    (hz : ∀ y, ENNReal.ofReal (1 - pmfNonzeroProb μ) * μz y = if y.val = 0 then μ y else 0)
    (s : RecipPair) (z : CostedOutcome ℝ) :
    loopPMF 1 (recipStep μ) s z =
      ENNReal.ofReal (1 - pmfNonzeroProb μ) * costMap 1 (fun _ => s.partialSum) μz z +
      ENNReal.ofReal (pmfNonzeroProb μ) *
        costBind (costMap 1 (fun y => ⟨s.partialSum + s.prod * y, s.prod * y⟩) μnz)
          (loopPMF 1 (recipStep μ)) z := by
  classical
  rw [loopPMF_unfold 1 (recipStep_terminates hτ) s, recipStep]
  nth_rw 1 [← costBind_pure_right (costMap 1 (fun _ => s.partialSum) μz)]
  simp only [costBind, costMap, PMF.bind_map, PMF.bind_apply, ← ENNReal.tsum_mul_left,
    ← tsum_add, Function.comp_apply]
  refine tsum_congr fun y => ?_
  rw [← mul_assoc, ← mul_assoc _ (μnz y), hn, hz]
  by_cases he : y.val = 0 <;> simp [he]

/-- Decompose the execution at its first zero. This identity holds for every joint
value/cost outcome, so no independence of the value and the cost is assumed. -/
theorem recipSeriesPMF_apply {μ μnz μz : CostedPMF ℝ} (hτ : pmfNonzeroProb μ < 1)
    (hn : ∀ y, ENNReal.ofReal (pmfNonzeroProb μ) * μnz y = if y.val ≠ 0 then μ y else 0)
    (hz : ∀ y, ENNReal.ofReal (1 - pmfNonzeroProb μ) * μz y = if y.val = 0 then μ y else 0)
    (z : CostedOutcome ℝ) :
    recipSeriesPMF μ z = ∑' j : ℕ, ENNReal.ofReal (pmfNonzeroProb μ ^ j *
      (1 - pmfNonzeroProb μ)) * recipSeriesInner μnz μz j z := by
  let τ := pmfNonzeroProb μ
  let p := ENNReal.ofReal τ
  let q := ENNReal.ofReal (1 - τ)
  let run := loopPMF 1 (recipStep μ)
  let tail := fun j => costBind (recipIterPMF μnz j) run
  let f := fun j => ENNReal.ofReal (τ ^ j * (1 - τ)) * recipSeriesInner μnz μz j z
  have hτ0 : 0 ≤ τ := pmfProb_nonneg μ _
  have hs (j : ℕ) : tail j z = q * recipSeriesInner μnz μz j z + p * tail (j + 1) z := by
    dsimp only [tail, recipSeriesInner]
    rw [recipIterPMF, costBind_assoc]
    exact costBind_split _ (recipStep_split hτ hn hz) z
  have hsum (n : ℕ) :
      (∑ j ∈ range n, f j) + p ^ n * tail n z = recipSeriesPMF μ z := by
    induction n with
    | zero =>
      simp only [range_zero, sum_empty, pow_zero, one_mul, zero_add, tail, recipIterPMF,
        costBind_pure_left, run, recipSeriesPMF]
    | succ n ih =>
      rw [sum_range_succ, ← ih, hs n, pow_succ]
      dsimp only [f, p, q]
      rw [ENNReal.ofReal_mul (pow_nonneg hτ0 n), ENNReal.ofReal_pow hτ0]
      ring
  have hlim : Tendsto (fun n => p ^ n * tail n z) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hτ))
      (fun _ => zero_le) fun n => ?_
    exact (mul_le_mul' le_rfl ((tail n).coe_le_one z)).trans_eq (mul_one _)
  have h := (ENNReal.tendsto_nat_tsum f).add hlim
  rw [add_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds (h.congr hsum)

end Papers.arxiv_2608_08616
