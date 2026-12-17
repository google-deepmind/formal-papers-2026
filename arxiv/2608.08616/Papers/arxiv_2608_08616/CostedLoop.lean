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

public import Papers.arxiv_2608_08616.CostedPMF

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Expected-Cost Calculus and Unbounded Loops for Cost-Tracked Procedures

This module provides the execution semantics used for the randomized loops of Section 6 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Expected-cost calculus (`costExp`)**: `costExp a b μ g` is the expectation in `ℝ≥0∞` of
   `a * queries + b * steps + g output` under a cost-tracked procedure `μ : CostedPMF α`. It is
   computed compositionally through `costPure`, `addCost`, `costMap`, and `costBind`, with no
   summability side conditions. Output laws (`a = b = 0`) and expected query/step counts
   (`(a, b) = (1, 0)` and `(0, 1)`) are the special cases used downstream.
2. **Unbounded loops (`loopPMF`)**: a loop body `step : σ → CostedPMF (ρ ⊕ σ)` either returns
   (`Sum.inl`) or continues in a new state (`Sum.inr`). `loopFuel step n s` runs at most `n`
   iterations, accumulating every query and step of every iteration, and `loopPMF` is the
   monotone limit of these finite executions.
3. **Proof rules**: expected cost is bounded by any supersolution of the one-iteration inequality
   (`costExp_loopPMF_le`), almost-sure termination follows from a finite ranking function
   (`loopTerminates_of_rank`), and output laws are the bounded fixed points of the one-iteration
   equation (`costExp_loopPMF_eq`).
4. **Rejection sampling (`rejectLoop`)**: repeating a trial until it succeeds yields the
   conditional law of a successful trial, at the expected cost of one trial divided by its success
   probability.
-/

public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_08616

/-! ### 1. Expected-Cost Calculus -/

section CostExp

variable {α β : Type*}

/-- Expectation in `ℝ≥0∞` of `a * queries + b * steps + g output` under `μ : CostedPMF α`. -/
@[expose] noncomputable def costExp (a b : ℝ≥0∞) (μ : CostedPMF α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : CostedOutcome α, μ z * (a * z.queries + b * z.steps + g z.val)

lemma costExp_def (a b : ℝ≥0∞) (μ : CostedPMF α) (g : α → ℝ≥0∞) :
    costExp a b μ g = ∑' z : CostedOutcome α, μ z * (a * z.queries + b * z.steps + g z.val) := rfl

lemma tsum_pure_mul (a : α) (f : α → ℝ≥0∞) : ∑' x, PMF.pure a x * f x = f a := by
  rw [tsum_eq_single a]
  · rw [PMF.pure_apply_self, one_mul]
  · intro x hx
    rw [PMF.pure_apply, ite_eq_right hx, zero_mul]

lemma tsum_bind_mul (μ : PMF α) (K : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' y, (μ.bind K) y * f y = ∑' x, μ x * ∑' y, K x y * f y := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun x => tsum_congr fun y => mul_assoc _ _ _

lemma tsum_map_mul (μ : PMF α) (h : α → β) (f : β → ℝ≥0∞) :
    ∑' y, (μ.map h) y * f y = ∑' x, μ x * f (h x) := by
  rw [← PMF.bind_pure_comp, tsum_bind_mul]
  exact tsum_congr fun x => by rw [Function.comp_apply, tsum_pure_mul]

/-- Sequential composition adds the work of all three calls in order. -/
lemma costBind_assoc {γ : Type*} (μ : CostedPMF α) (K : α → CostedPMF β)
    (L : β → CostedPMF γ) :
    costBind (costBind μ K) L = costBind μ (fun x => costBind (K x) L) := by
  simp only [costBind, addCost, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, Nat.add_assoc]

lemma costBind_pure_left (x : α) (K : α → CostedPMF β) :
    costBind (costPure x) K = K x := by
  rw [costBind, costPure, PMF.pure_bind, addCost]
  exact PMF.map_id _

lemma costBind_pure_right (μ : CostedPMF α) :
    costBind μ costPure = μ := by
  rw [costBind]
  refine Eq.trans ?_ (PMF.bind_pure μ)
  congr 1
  funext z
  simp only [costPure, addCost, PMF.pure_map, zero_add]

lemma costExp_costPure (a b : ℝ≥0∞) (x : α) (g : α → ℝ≥0∞) :
    costExp a b (costPure x) g = g x := by
  rw [costExp, costPure, tsum_pure_mul]
  simp only [Nat.cast_zero, mul_zero, zero_add]

lemma costExp_addCost (a b : ℝ≥0∞) (q t : ℕ) (μ : CostedPMF α) (g : α → ℝ≥0∞) :
    costExp a b (addCost q t μ) g = a * q + b * t + costExp a b μ g := by
  rw [costExp, addCost, tsum_map_mul, costExp]
  have h : ∀ z : CostedOutcome α,
      μ z * (a * ((z.queries + q : ℕ) : ℝ≥0∞) + b * ((z.steps + t : ℕ) : ℝ≥0∞) + g z.val) =
        μ z * (a * q + b * t) + μ z * (a * z.queries + b * z.steps + g z.val) := fun z => by
    push_cast; ring
  simp_rw [h]
  rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma costExp_costMap (a b : ℝ≥0∞) (t : ℕ) (f : α → β) (μ : CostedPMF α) (g : β → ℝ≥0∞) :
    costExp a b (costMap t f μ) g = b * t + costExp a b μ (fun x => g (f x)) := by
  rw [costExp, costMap, tsum_map_mul, costExp]
  have h : ∀ z : CostedOutcome α,
      μ z * (a * (z.queries : ℝ≥0∞) + b * ((z.steps + t : ℕ) : ℝ≥0∞) + g (f z.val)) =
        μ z * (b * t) + μ z * (a * z.queries + b * z.steps + g (f z.val)) := fun z => by
    push_cast; ring
  simp_rw [h]
  rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma costExp_costBind (a b : ℝ≥0∞) (μ : CostedPMF α) (K : α → CostedPMF β) (g : β → ℝ≥0∞) :
    costExp a b (costBind μ K) g = costExp a b μ (fun x => costExp a b (K x) g) := by
  rw [costExp, costBind, tsum_bind_mul, costExp]
  refine tsum_congr fun s => ?_
  congr 1
  exact costExp_addCost a b s.queries s.steps (K s.val) g

lemma costExp_mono (a b : ℝ≥0∞) (μ : CostedPMF α) {g h : α → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    costExp a b μ g ≤ costExp a b μ h :=
  tsum_le_tsum fun z => mul_le_mul_right (add_le_add le_rfl (hgh z.val)) _

lemma costExp_congr (a b : ℝ≥0∞) (μ : CostedPMF α) {g h : α → ℝ≥0∞} (hgh : ∀ x, g x = h x) :
    costExp a b μ g = costExp a b μ h := by
  rw [funext hgh]

/-- Separate the output functional from the query and step counts. -/
lemma costExp_add (a b : ℝ≥0∞) (μ : CostedPMF α) (g h : α → ℝ≥0∞) :
    costExp a b μ (fun x => g x + h x) = costExp a b μ g + costExp 0 0 μ h := by
  rw [costExp, costExp, costExp, ← tsum_add]
  exact tsum_congr fun z => by ring

lemma costExp_zero_mul_left (c : ℝ≥0∞) (μ : CostedPMF α) (g : α → ℝ≥0∞) :
    costExp 0 0 μ (fun x => c * g x) = c * costExp 0 0 μ g := by
  rw [costExp, costExp, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => by ring

lemma costExp_zero_const (c : ℝ≥0∞) (μ : CostedPMF α) : costExp 0 0 μ (fun _ => c) = c := by
  rw [costExp]
  simp only [zero_mul, zero_add]
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma costExp_const (a b : ℝ≥0∞) (μ : CostedPMF α) (c : ℝ≥0∞) :
    costExp a b μ (fun _ => c) = costExp a b μ (fun _ => 0) + c := by
  simpa only [zero_add, costExp_zero_const] using costExp_add a b μ (fun _ => 0) (fun _ => c)

/-- The weighted cost is linear in the query and step weights. -/
lemma costExp_eq_weighted (a b : ℝ≥0∞) (μ : CostedPMF α) (g : α → ℝ≥0∞) :
    costExp a b μ g =
      a * costExp 1 0 μ (fun _ => 0) + b * costExp 0 1 μ (fun _ => 0) + costExp 0 0 μ g := by
  rw [costExp, costExp, costExp, costExp, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← tsum_add, ← tsum_add]
  exact tsum_congr fun z => by ring

lemma costExp_tsum {ι : Type*} (μ : CostedPMF α) (g : ι → α → ℝ≥0∞) :
    costExp 0 0 μ (fun x => ∑' i, g i x) = ∑' i, costExp 0 0 μ (g i) := by
  simp only [costExp, zero_mul, zero_add]
  rw [tsum_comm]
  exact tsum_congr fun z => ENNReal.tsum_mul_left.symm

/-- Cost-tracked execution of a primitive random draw `μ : PMF α` charging `t` steps. -/
@[expose] noncomputable def costDraw (t : ℕ) (μ : PMF α) : CostedPMF α :=
  μ.map fun x => ⟨x, 0, t⟩

lemma costExp_costDraw (a b : ℝ≥0∞) (t : ℕ) (μ : PMF α) (g : α → ℝ≥0∞) :
    costExp a b (costDraw t μ) g = b * t + ∑' x, μ x * g x := by
  rw [costExp, costDraw, tsum_map_mul]
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- One fresh unbiased bit, charging one step. -/
@[expose] noncomputable def fairBit : CostedPMF Bool := costDraw 1 (uniformPMF Bool)

lemma costExp_fairBit (a b : ℝ≥0∞) (g : Bool → ℝ≥0∞) :
    costExp a b fairBit g = b + 2⁻¹ * (g true + g false) := by
  rw [fairBit, costExp_costDraw, Nat.cast_one, mul_one, tsum_bool]
  simp only [uniformPMF_apply, Fintype.card_bool, Nat.cast_ofNat]
  ring

/-! #### Bridges to real-valued probabilities and expected costs -/

lemma pmfProb_eq_costExp (μ : CostedPMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ (fun z => P z.val) = (costExp 0 0 μ (fun x => if P x then 1 else 0)).toReal := by
  rw [pmfProb_eq_pmfExp, pmfExp_def, costExp, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun z => ?_
    rw [ENNReal.toReal_mul]
    by_cases h : P z.val <;> simp [h]
  · intro z
    refine ENNReal.mul_ne_top (μ.apply_ne_top z) ?_
    split_ifs <;> simp

lemma costExp_ite_eq_ofReal (μ : CostedPMF α) (P : α → Prop) [DecidablePred P] :
    costExp 0 0 μ (fun x => if P x then 1 else 0) =
      ENNReal.ofReal (pmfProb μ (fun z => P z.val)) := by
  rw [pmfProb_eq_costExp, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc costExp 0 0 μ (fun x => if P x then 1 else 0)
      ≤ costExp 0 0 μ (fun _ => 1) := costExp_mono _ _ _ fun x => by split_ifs <;> simp
    _ = 1 := costExp_zero_const 1 μ

private lemma tsum_mul_natCast_toReal (μ : PMF α) (f : α → ℕ)
    (hne : ∑' z, μ z * (f z : ℝ≥0∞) ≠ ⊤) :
    Summable (fun z => (μ z).toReal * (f z : ℝ)) ∧
      pmfExp μ (fun z => (f z : ℝ)) = (∑' z, μ z * (f z : ℝ≥0∞)).toReal := by
  have hterm : ∀ z : α, (μ z * (f z : ℝ≥0∞)).toReal = (μ z).toReal * (f z : ℝ) := fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hs := ENNReal.summable_toReal hne
  simp_rw [hterm] at hs
  refine ⟨hs, ?_⟩
  rw [pmfExp_def, ENNReal.tsum_toReal_eq
    fun z => ENNReal.mul_ne_top (μ.apply_ne_top z) (ENNReal.natCast_ne_top (f z))]
  exact tsum_congr fun z => (hterm z).symm

/-- Embed the expectation of a summable natural cost into the nonnegative extended reals. -/
lemma tsum_mul_natCast_eq_ofReal (μ : PMF α) (f : α → ℕ)
    (hs : Summable (fun z => (μ z).toReal * (f z : ℝ))) :
    ∑' z, μ z * (f z : ℝ≥0∞) = ENNReal.ofReal (pmfExp μ (fun z => (f z : ℝ))) := by
  have heq : ∀ z : α, μ z * (f z : ℝ≥0∞) = ENNReal.ofReal ((μ z).toReal * (f z : ℝ)) :=
    fun z => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top z),
        ENNReal.ofReal_natCast]
  simp_rw [heq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs).symm

private lemma costExp_one_zero (μ : CostedPMF α) :
    costExp 1 0 μ (fun _ => 0) = ∑' z, μ z * (z.queries : ℝ≥0∞) :=
  tsum_congr fun z => by ring

private lemma costExp_zero_one (μ : CostedPMF α) :
    costExp 0 1 μ (fun _ => 0) = ∑' z, μ z * (z.steps : ℝ≥0∞) :=
  tsum_congr fun z => by ring

/-- Finite `ℝ≥0∞` expected query and step counts give `HasFiniteCost`. -/
lemma hasFiniteCost_of_costExp {μ : CostedPMF α} (hq : costExp 1 0 μ (fun _ => 0) ≠ ⊤)
    (ht : costExp 0 1 μ (fun _ => 0) ≠ ⊤) : HasFiniteCost μ := by
  rw [costExp_one_zero] at hq
  rw [costExp_zero_one] at ht
  exact ⟨(tsum_mul_natCast_toReal μ _ hq).1, (tsum_mul_natCast_toReal μ _ ht).1⟩

lemma HasFiniteCost.costExp_queries {μ : CostedPMF α} (h : HasFiniteCost μ) :
    costExp 1 0 μ (fun _ => 0) = ENNReal.ofReal (pmfExpQueries μ) := by
  rw [costExp_one_zero, pmfExpQueries_def, tsum_mul_natCast_eq_ofReal μ _ h.summable_queries]

lemma HasFiniteCost.costExp_steps {μ : CostedPMF α} (h : HasFiniteCost μ) :
    costExp 0 1 μ (fun _ => 0) = ENNReal.ofReal (pmfExpSteps μ) := by
  rw [costExp_zero_one, pmfExpSteps_def, tsum_mul_natCast_eq_ofReal μ _ h.summable_steps]

lemma pmfExpQueries_nonneg (μ : CostedPMF α) : 0 ≤ pmfExpQueries μ :=
  pmfExp_nonneg μ fun _ => Nat.cast_nonneg _

lemma pmfExpSteps_nonneg (μ : CostedPMF α) : 0 ≤ pmfExpSteps μ :=
  pmfExp_nonneg μ fun _ => Nat.cast_nonneg _

lemma pmfExpQueries_le_of_costExp_le {μ : CostedPMF α} {B : ℝ} (hB : 0 ≤ B)
    (h : costExp 1 0 μ (fun _ => 0) ≤ ENNReal.ofReal B) : pmfExpQueries μ ≤ B := by
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [costExp_one_zero] at h hne
  rw [pmfExpQueries_def, (tsum_mul_natCast_toReal μ _ hne).2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)

lemma pmfExpSteps_le_of_costExp_le {μ : CostedPMF α} {B : ℝ} (hB : 0 ≤ B)
    (h : costExp 0 1 μ (fun _ => 0) ≤ ENNReal.ofReal B) : pmfExpSteps μ ≤ B := by
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [costExp_zero_one] at h hne
  rw [pmfExpSteps_def, (tsum_mul_natCast_toReal μ _ hne).2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)

/-- Expected cost of a costed Boolean test followed by a branch-dependent functional. -/
lemma costExp_bool (a b : ℝ≥0∞) (μ : CostedPMF Bool) (g : Bool → ℝ≥0∞) :
    costExp a b μ g = costExp a b μ (fun _ => 0) +
      (ENNReal.ofReal (pmfProb μ (fun z => z.val = true)) * g true +
        ENNReal.ofReal (pmfProb μ (fun z => z.val = false)) * g false) := by
  have h : ∀ x : Bool, g x = 0 + (g true * (if x = true then 1 else 0) +
      g false * (if x = false then 1 else 0)) := fun x => by cases x <;> simp
  rw [costExp_congr a b μ h, costExp_add, costExp_add, costExp_zero_mul_left,
    costExp_zero_mul_left, costExp_ite_eq_ofReal, costExp_ite_eq_ofReal]
  ring

end CostExp

/-! ### 2. Unbounded Loops -/

section Loop

variable {σ ρ : Type*}

/-- Run the loop body `step` from state `s` for at most `n` iterations, accumulating the queries
and steps of every executed iteration. The output is `some r` if the loop returned `r` within
`n` iterations and `none` if it is still running. -/
@[expose] noncomputable def loopFuel (step : σ → CostedPMF (ρ ⊕ σ)) :
    ℕ → σ → CostedPMF (Option ρ)
  | 0, _ => costPure none
  | n + 1, s =>
    costBind (step s) fun
      | Sum.inl r => costPure (some r)
      | Sum.inr s' => loopFuel step n s'

/-- Probability that the loop body has not returned within `n` iterations from state `s`. -/
@[expose] noncomputable def loopRunning (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) (s : σ) : ℝ≥0∞ :=
  costExp 0 0 (loopFuel step n s) fun o => if o = none then 1 else 0

/-- Almost-sure termination of the loop from state `s`. -/
@[expose] def LoopTerminates (step : σ → CostedPMF (ρ ⊕ σ)) (s : σ) : Prop :=
  Tendsto (fun n => loopRunning step n s) atTop (𝓝 0)

/-- Weight of returning the outcome `z` within `n` iterations. -/
@[expose] noncomputable def loopWeight (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) (s : σ)
    (z : CostedOutcome ρ) : ℝ≥0∞ :=
  loopFuel step n s ⟨some z.val, z.queries, z.steps⟩

lemma tsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hf : ∀ i, Monotone fun n => f n i) : ∑' i, ⨆ n, f n i = ⨆ n, ∑' i, f n i := by
  simp_rw [tsum_eq_iSup_sum]
  rw [iSup_comm]
  exact iSup_congr fun t => ENNReal.finsetSum_iSup_of_monotone hf

private lemma tsum_outcome_some {f : CostedOutcome (Option ρ) → ℝ≥0∞}
    (hf : ∀ q t, f ⟨none, q, t⟩ = 0) :
    ∑' z : CostedOutcome ρ, f ⟨some z.val, z.queries, z.steps⟩ = ∑' z, f z := by
  refine Function.Injective.tsum_eq (f := f)
    (g := fun z : CostedOutcome ρ => ⟨some z.val, z.queries, z.steps⟩) ?_ ?_
  · rintro ⟨x, q, t⟩ ⟨x', q', t'⟩ h
    simpa only [CostedOutcome.mk.injEq, Option.some.injEq] using h
  · rintro ⟨_ | x, q, t⟩ hz
    · exact absurd (hf q t) hz
    · exact ⟨⟨x, q, t⟩, rfl⟩

lemma costExp_loopFuel_succ (a b : ℝ≥0∞) (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) (s : σ)
    (g : Option ρ → ℝ≥0∞) :
    costExp a b (loopFuel step (n + 1) s) g =
      costExp a b (step s)
        (Sum.elim (fun r => g (some r)) fun s' => costExp a b (loopFuel step n s') g) := by
  rw [loopFuel, costExp_costBind]
  refine costExp_congr _ _ _ fun x => ?_
  cases x with
  | inl r => exact costExp_costPure _ _ _ _
  | inr s' => rfl

lemma loopRunning_zero (step : σ → CostedPMF (ρ ⊕ σ)) (s : σ) : loopRunning step 0 s = 1 := by
  rw [loopRunning, loopFuel, costExp_costPure]
  simp only [↓reduceIte]

lemma loopRunning_succ (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) (s : σ) :
    loopRunning step (n + 1) s =
      costExp 0 0 (step s) (Sum.elim (fun _ => 0) (loopRunning step n)) := by
  rw [loopRunning, costExp_loopFuel_succ]
  refine costExp_congr _ _ _ fun x => ?_
  cases x with
  | inl r => simp only [Sum.elim_inl, reduceCtorEq, ↓reduceIte]
  | inr s' => rfl

/-- Running the loop body for one more iteration only adds returning executions. -/
private lemma loopFuel_tsum_mono (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) :
    ∀ (s : σ) (f : CostedOutcome (Option ρ) → ℝ≥0∞), (∀ q t, f ⟨none, q, t⟩ = 0) →
      ∑' z, loopFuel step n s z * f z ≤ ∑' z, loopFuel step (n + 1) s z * f z := by
  induction n with
  | zero =>
    intro s f hf
    rw [loopFuel, costPure, tsum_pure_mul, hf]
    exact zero_le
  | succ n ih =>
    intro s f hf
    rw [loopFuel, loopFuel, costBind, costBind, tsum_bind_mul, tsum_bind_mul]
    refine tsum_le_tsum fun w => mul_le_mul_right ?_ _
    rw [addCost, addCost, tsum_map_mul, tsum_map_mul]
    rcases hw : w.val with r | s'
    · exact le_rfl
    · exact ih s' _ fun q t => hf _ _

lemma loopWeight_mono (step : σ → CostedPMF (ρ ⊕ σ)) (s : σ) (z : CostedOutcome ρ) :
    Monotone fun n => loopWeight step n s z := by
  classical
  refine monotone_nat_of_le_succ fun n => ?_
  have h := loopFuel_tsum_mono step n s
    (fun w => if w = ⟨some z.val, z.queries, z.steps⟩ then 1 else 0)
    (fun q t => by simp only [CostedOutcome.mk.injEq, reduceCtorEq, false_and, ↓reduceIte])
  simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq] at h
  exact h

/-- Total weight of executions returning within `n` iterations, weighted by `f`. -/
lemma tsum_loopWeight_mul (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) (s : σ)
    (f : CostedOutcome ρ → ℝ≥0∞) :
    ∑' z, loopWeight step n s z * f z =
      ∑' z, loopFuel step n s z *
        (match z.val with
          | none => 0
          | some r => f ⟨r, z.queries, z.steps⟩) := by
  rw [← tsum_outcome_some fun q t => by simp only [mul_zero]]
  rfl

lemma tsum_loopWeight_add_running (step : σ → CostedPMF (ρ ⊕ σ)) (n : ℕ) (s : σ) :
    ∑' z, loopWeight step n s z + loopRunning step n s = 1 := by
  have h := tsum_loopWeight_mul step n s fun _ => 1
  simp only [mul_one] at h
  rw [h, loopRunning, costExp, ← tsum_add]
  refine (tsum_congr fun z => ?_).trans (loopFuel step n s).tsum_coe
  rcases hz : z.val with _ | r <;>
    simp only [zero_mul, zero_add, mul_zero, mul_one, reduceCtorEq, ↓reduceIte, add_zero]

private lemma loopRunning_antitone (step : σ → CostedPMF (ρ ⊕ σ)) (s : σ) :
    Antitone fun n => loopRunning step n s := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h1 := tsum_loopWeight_add_running step n s
  have h2 := tsum_loopWeight_add_running step (n + 1) s
  have hmono : ∑' z, loopWeight step n s z ≤ ∑' z, loopWeight step (n + 1) s z :=
    tsum_le_tsum fun z => loopWeight_mono step s z (Nat.le_succ n)
  have hne : ∑' z, loopWeight step n s z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
  refine (ENNReal.add_le_add_iff_left hne).mp ?_
  rw [h1, ← h2]
  exact add_le_add hmono le_rfl

private lemma tsum_iSup_loopWeight_add (step : σ → CostedPMF (ρ ⊕ σ)) (s : σ) :
    ∑' z, (⨆ n, loopWeight step n s z) + ⨅ n, loopRunning step n s = 1 := by
  have hmono : Monotone fun n => ∑' z, loopWeight step n s z := fun m n hmn =>
    tsum_le_tsum fun z => loopWeight_mono step s z hmn
  rw [tsum_iSup_of_monotone (loopWeight_mono step s)]
  have hlim := (tendsto_atTop_iSup hmono).add (tendsto_atTop_iInf (loopRunning_antitone step s))
  simp_rw [tsum_loopWeight_add_running] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

open scoped Classical in
/-- **Unbounded loop**: the limit of the finite executions `loopFuel step n s`. The outcome `z`
has probability `⨆ n, loopWeight step n s z`, where every executed iteration contributes its own
queries and steps. The probability `⨅ n, loopRunning step n s` of never returning is assigned to
the default outcome `⟨dflt, 0, 0⟩`; it is zero whenever `LoopTerminates step s` holds, which is
proved for every loop used in this development. -/
@[expose] noncomputable def loopPMF (dflt : ρ) (step : σ → CostedPMF (ρ ⊕ σ)) (s : σ) :
    CostedPMF ρ :=
  ⟨fun z => (⨆ n, loopWeight step n s z) +
      if z = ⟨dflt, 0, 0⟩ then ⨅ n, loopRunning step n s else 0, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_add, tsum_ite_eq]
    exact tsum_iSup_loopWeight_add step s⟩

lemma LoopTerminates.iInf_running {step : σ → CostedPMF (ρ ⊕ σ)} {s : σ}
    (h : LoopTerminates step s) : ⨅ n, loopRunning step n s = 0 :=
  tendsto_nhds_unique (tendsto_atTop_iInf (loopRunning_antitone step s)) h

private lemma costExp_loopPMF (a b : ℝ≥0∞) (dflt : ρ) {step : σ → CostedPMF (ρ ⊕ σ)} {s : σ}
    (hterm : LoopTerminates step s) (g : ρ → ℝ≥0∞) :
    costExp a b (loopPMF dflt step s) g =
      ⨆ n, ∑' z, loopWeight step n s z * (a * z.queries + b * z.steps + g z.val) := by
  classical
  rw [← tsum_iSup_of_monotone (f := fun n z => loopWeight step n s z *
    (a * z.queries + b * z.steps + g z.val))
    fun z m n hmn => mul_le_mul_left (loopWeight_mono step s z hmn) _]
  refine tsum_congr fun z => ?_
  rw [← ENNReal.iSup_mul]
  have h : loopPMF dflt step s z = (⨆ n, loopWeight step n s z) +
      if z = ⟨dflt, 0, 0⟩ then ⨅ n, loopRunning step n s else 0 := rfl
  rw [h, hterm.iInf_running, ite_self, add_zero]

private lemma tsum_loopWeight_le (a b : ℝ≥0∞) (step : σ → CostedPMF (ρ ⊕ σ)) (g : ρ → ℝ≥0∞)
    (n : ℕ) (s : σ) :
    ∑' z, loopWeight step n s z * (a * z.queries + b * z.steps + g z.val) ≤
      costExp a b (loopFuel step n s) fun o => o.elim 0 g := by
  rw [tsum_loopWeight_mul, costExp]
  refine tsum_le_tsum fun z => mul_le_mul_right ?_ _
  rcases z with ⟨_ | r, q, t⟩
  · exact zero_le
  · exact le_rfl

/-- **Expected-cost rule for loops**: if `G` dominates the cost of one iteration plus `G` at the
next state, then `G` bounds the expected cost of the whole loop. -/
theorem costExp_loopPMF_le (a b : ℝ≥0∞) (dflt : ρ) {step : σ → CostedPMF (ρ ⊕ σ)}
    {g : ρ → ℝ≥0∞} {G : σ → ℝ≥0∞} (hG : ∀ s, costExp a b (step s) (Sum.elim g G) ≤ G s) {s : σ}
    (hterm : LoopTerminates step s) :
    costExp a b (loopPMF dflt step s) g ≤ G s := by
  rw [costExp_loopPMF a b dflt hterm]
  refine iSup_le fun n => (tsum_loopWeight_le a b step g n s).trans ?_
  clear hterm
  induction n generalizing s with
  | zero =>
    rw [loopFuel, costExp_costPure]
    exact zero_le
  | succ n ih =>
    rw [costExp_loopFuel_succ]
    refine (costExp_mono _ _ _ fun x => ?_).trans (hG s)
    cases x with
    | inl r => exact le_rfl
    | inr s' => exact ih

/-- **Termination rule for loops**: a finite ranking function that decreases by at least `1` in
expectation over every iteration certifies almost-sure termination. -/
theorem loopTerminates_of_rank {step : σ → CostedPMF (ρ ⊕ σ)} {G : σ → ℝ≥0∞}
    (hG : ∀ s, 1 + costExp 0 0 (step s) (Sum.elim (fun _ => 0) G) ≤ G s) {s : σ}
    (hs : G s ≠ ⊤) : LoopTerminates step s := by
  have hbound : ∀ (n : ℕ) (s : σ), (n : ℝ≥0∞) * loopRunning step n s ≤ G s := by
    intro n
    induction n with
    | zero => intro s; rw [Nat.cast_zero, zero_mul]; exact zero_le
    | succ n ih =>
      intro s
      have hle : loopRunning step (n + 1) s ≤ 1 := by
        rw [← tsum_loopWeight_add_running step (n + 1) s]; exact le_add_self
      calc ((n + 1 : ℕ) : ℝ≥0∞) * loopRunning step (n + 1) s
          = loopRunning step (n + 1) s + n * loopRunning step (n + 1) s := by
            push_cast; ring
        _ ≤ 1 + costExp 0 0 (step s) (Sum.elim (fun _ => 0) G) := by
            refine add_le_add hle ?_
            rw [loopRunning_succ, ← costExp_zero_mul_left]
            refine costExp_mono _ _ _ fun x => ?_
            cases x with
            | inl r => simp only [Sum.elim_inl, mul_zero, le_refl]
            | inr s' => exact ih s'
        _ ≤ G s := hG s
  have hlim : Tendsto (fun n : ℕ => G s / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [ENNReal.div_top] using
      ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n)), mul_comm]
  exact hbound n s

/-- **Output-law rule for loops**: a bounded solution `G` of the one-iteration equation is the
expectation of the output functional `g` of an almost-surely terminating loop. -/
theorem costExp_loopPMF_eq (dflt : ρ) {step : σ → CostedPMF (ρ ⊕ σ)} {g : ρ → ℝ≥0∞}
    {G : σ → ℝ≥0∞} (hG : ∀ s, costExp 0 0 (step s) (Sum.elim g G) = G s) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hGM : ∀ s, G s ≤ M) {s : σ} (hterm : LoopTerminates step s) :
    costExp 0 0 (loopPMF dflt step s) g = G s := by
  refine le_antisymm (costExp_loopPMF_le 0 0 dflt (fun s => (hG s).le) hterm) ?_
  have hlow : ∀ (n : ℕ) (s : σ), G s ≤
      costExp 0 0 (loopFuel step n s) (fun o => o.elim 0 g) + M * loopRunning step n s := by
    intro n
    induction n with
    | zero =>
      intro s
      rw [loopRunning_zero, mul_one]
      exact (hGM s).trans le_add_self
    | succ n ih =>
      intro s
      rw [costExp_loopFuel_succ, loopRunning_succ, ← costExp_zero_mul_left, ← costExp_add, ← hG s]
      refine costExp_mono _ _ _ fun x => ?_
      cases x with
      | inl r => simp only [Sum.elim_inl, Option.elim_some, mul_zero, add_zero, le_refl]
      | inr s' => exact ih s'
  have hlim : Tendsto (fun n => costExp 0 0 (loopPMF dflt step s) g +
      M * loopRunning step n s) atTop (𝓝 (costExp 0 0 (loopPMF dflt step s) g + M * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hterm (Or.inr hM))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => (hlow n s).trans (add_le_add ?_ le_rfl)
  rw [costExp_loopPMF 0 0 dflt hterm]
  refine le_iSup_of_le n (le_of_eq ?_)
  rw [tsum_loopWeight_mul, costExp]
  refine tsum_congr fun z => ?_
  rcases z with ⟨_ | r, q, t⟩ <;> simp

/-! #### Rejection sampling -/

/-- **Rejection sampling**: run `trial` repeatedly until it succeeds, accumulating the queries and
steps of every attempt. -/
@[expose] noncomputable def rejectLoop (dflt : ρ) (trial : CostedPMF (Option ρ)) : CostedPMF ρ :=
  loopPMF dflt (fun _ : Unit => costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) trial) ()

/-- Success probability of one rejection-sampling trial. -/
@[expose] noncomputable def trialSuccess (trial : CostedPMF (Option ρ)) : ℝ≥0∞ :=
  costExp 0 0 trial fun o => o.elim 0 fun _ => 1

private lemma trialSuccess_add_fail (trial : CostedPMF (Option ρ)) :
    trialSuccess trial + costExp 0 0 trial (fun o => o.elim 1 fun _ => 0) = 1 := by
  rw [trialSuccess, ← costExp_add]
  refine (costExp_congr _ _ _ fun o => ?_).trans (costExp_zero_const 1 trial)
  cases o <;> simp only [Option.elim_none, Option.elim_some, zero_add, add_zero]

lemma trialSuccess_le_one (trial : CostedPMF (Option ρ)) : trialSuccess trial ≤ 1 :=
  trialSuccess_add_fail trial ▸ le_self_add

lemma costExp_trial_step (a b : ℝ≥0∞) (trial : CostedPMF (Option ρ)) (g : ρ → ℝ≥0∞)
    (c : ℝ≥0∞) :
    costExp a b (costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) trial)
        (Sum.elim g fun _ : Unit => c) =
      costExp a b trial (fun o => o.elim 0 g) +
        c * costExp 0 0 trial (fun o => o.elim 1 fun _ => 0) := by
  rw [costExp_costMap, Nat.cast_zero, mul_zero, zero_add, ← costExp_zero_mul_left, ← costExp_add]
  refine costExp_congr _ _ _ fun o => ?_
  cases o <;> simp

lemma trial_fixedPoint {trial : CostedPMF (Option ρ)} (hpos : trialSuccess trial ≠ 0)
    (e : ℝ≥0∞) :
    e + e / trialSuccess trial * costExp 0 0 trial (fun o => o.elim 1 fun _ => 0) =
      e / trialSuccess trial := by
  have hne : trialSuccess trial ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (trialSuccess_le_one trial)
  conv_rhs => rw [← mul_one (e / trialSuccess trial), ← trialSuccess_add_fail trial, mul_add,
    ENNReal.div_mul_cancel hpos hne]

lemma rejectLoop_terminates {trial : CostedPMF (Option ρ)} (hpos : trialSuccess trial ≠ 0) :
    LoopTerminates (fun _ : Unit => costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) trial) () := by
  refine loopTerminates_of_rank (G := fun _ => 1 / trialSuccess trial) (fun _ => le_of_eq ?_)
    (ENNReal.div_ne_top ENNReal.one_ne_top hpos)
  rw [costExp_trial_step]
  have h0 : costExp 0 0 trial (fun o => o.elim 0 fun _ => 0) = 0 :=
    (costExp_congr _ _ _ fun o => by cases o <;> rfl).trans (costExp_zero_const 0 trial)
  rw [h0, zero_add, trial_fixedPoint hpos]

/-- Rejection sampling outputs the law of one trial conditioned on success. -/
theorem costExp_rejectLoop_eq (dflt : ρ) {trial : CostedPMF (Option ρ)}
    (hpos : trialSuccess trial ≠ 0) {g : ρ → ℝ≥0∞} (hg : ∀ r, g r ≤ 1) :
    costExp 0 0 (rejectLoop dflt trial) g =
      costExp 0 0 trial (fun o => o.elim 0 g) / trialSuccess trial := by
  refine costExp_loopPMF_eq dflt (G := fun _ => costExp 0 0 trial (fun o => o.elim 0 g) /
    trialSuccess trial) (fun _ => ?_) ENNReal.one_ne_top (fun _ => ?_) (rejectLoop_terminates hpos)
  · rw [costExp_trial_step, trial_fixedPoint hpos]
  · refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    refine costExp_mono _ _ _ fun o => ?_
    cases o with
    | none => exact le_rfl
    | some r => exact hg r

/-- The expected cost of rejection sampling is at most the expected cost of one trial divided by
its success probability. -/
theorem costExp_rejectLoop_le (a b : ℝ≥0∞) (dflt : ρ) {trial : CostedPMF (Option ρ)}
    (hpos : trialSuccess trial ≠ 0) (g : ρ → ℝ≥0∞) :
    costExp a b (rejectLoop dflt trial) g ≤
      costExp a b trial (fun o => o.elim 0 g) / trialSuccess trial := by
  refine costExp_loopPMF_le a b dflt (G := fun _ => costExp a b trial (fun o => o.elim 0 g) /
    trialSuccess trial) (fun _ => ?_) (rejectLoop_terminates hpos)
  rw [costExp_trial_step, trial_fixedPoint hpos]

/-- Almost-sure termination permits unfolding the limit once, also for unbounded nonnegative
payoffs on the complete execution record. -/
private lemma loopPMF_tsum (dflt : ρ) {step : σ → CostedPMF (ρ ⊕ σ)}
    (ht : ∀ s, LoopTerminates step s) (s : σ) (f : CostedOutcome ρ → ℝ≥0∞) :
    ∑' z, loopPMF dflt step s z * f z =
      ∑' z, (costBind (step s) (Sum.elim costPure (loopPMF dflt step))) z * f z := by
  have hmono (s : σ) (f : CostedOutcome ρ → ℝ≥0∞) (z : CostedOutcome ρ) :
      Monotone fun n => loopWeight step n s z * f z :=
    fun _ _ h => mul_le_mul_left (loopWeight_mono step s z h) _
  have hsup (s : σ) (f : CostedOutcome ρ → ℝ≥0∞) :
      ∑' z, loopPMF dflt step s z * f z =
        ⨆ n, ∑' z, loopWeight step n s z * f z := by
    rw [← tsum_iSup_of_monotone (hmono s f)]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.iSup_mul]
    simp only [loopPMF, (ht s).iInf_running, ite_self, add_zero]
    rfl
  let u := fun n => ∑' z, loopWeight step n s z * f z
  have hu : (⨆ n, u n) = ⨆ n, u (n + 1) := by
    refine le_antisymm (iSup_le fun n => le_iSup_of_le n ?_)
      (iSup_le fun n => le_iSup u (n + 1))
    exact tsum_le_tsum fun z => hmono s f z (Nat.le_succ _)
  let w := fun n (z : CostedOutcome (ρ ⊕ σ)) =>
    z.val.elim (fun r => f ⟨r, z.queries, z.steps⟩) fun s' =>
      ∑' y, loopWeight step n s' y * f ⟨y.val, y.queries + z.queries, y.steps + z.steps⟩
  have hw (n : ℕ) : u (n + 1) = ∑' z, step s z * w n z := by
    unfold u
    rw [tsum_loopWeight_mul, loopFuel, costBind, tsum_bind_mul]
    refine tsum_congr fun z => ?_
    rw [addCost, tsum_map_mul]
    rcases z with ⟨r | s', q, t⟩
    · simp only [costPure, tsum_pure_mul, w, Sum.elim_inl, zero_add]
    · simp only [w, Sum.elim_inr, tsum_loopWeight_mul]
  rw [hsup, hu, costBind, tsum_bind_mul]
  simp_rw [hw]
  have hm : ∀ z, Monotone fun n => step s z * w n z := by
    intro z n m h
    refine mul_le_mul_right ?_ _
    cases hz : z.val with
    | inl r => simp only [w, hz, Sum.elim_inl, le_refl]
    | inr s' =>
      simp only [w, hz, Sum.elim_inr]
      exact tsum_le_tsum fun y => mul_le_mul_left (loopWeight_mono step s' y h) _
  rw [← tsum_iSup_of_monotone hm]
  refine tsum_congr fun z => ?_
  rw [← ENNReal.mul_iSup, addCost, tsum_map_mul]
  cases hz : z.val with
  | inl r => simp only [w, hz, Sum.elim_inl, costPure, tsum_pure_mul, zero_add, iSup_const]
  | inr s' => simp only [w, hz, Sum.elim_inr, hsup]

/-- Unfold an almost-surely terminating loop, retaining the full joint distribution of
the return value, queries and steps. -/
theorem loopPMF_unfold (dflt : ρ) {step : σ → CostedPMF (ρ ⊕ σ)}
    (ht : ∀ s, LoopTerminates step s) (s : σ) :
    loopPMF dflt step s = costBind (step s) (Sum.elim costPure (loopPMF dflt step)) := by
  classical
  refine PMF.ext fun z => ?_
  have h := loopPMF_tsum dflt ht s (fun y => if y = z then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, tsum_ite_eq] using h

/-- Exact renewal identity. The current trial can have arbitrary correlations between its
cost and its success or output. Its cost is paid once, even when it fails. -/
theorem costExp_rejectLoop (a b : ℝ≥0∞) (dflt : ρ) {trial : CostedPMF (Option ρ)}
    (hpos : trialSuccess trial ≠ 0) (g : ρ → ℝ≥0∞) :
    costExp a b (rejectLoop dflt trial) g =
      costExp a b trial (fun o => o.elim 0 g) / trialSuccess trial := by
  refine le_antisymm (costExp_rejectLoop_le a b dflt hpos g) ?_
  let step := fun _ : Unit => costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) trial
  let e := costExp a b (rejectLoop dflt trial) g
  have he : e = costExp a b trial (fun o => o.elim 0 g) +
      e * costExp 0 0 trial (fun o => o.elim 1 fun _ => 0) := by
    have h := loopPMF_tsum dflt (step := step) (fun _ => rejectLoop_terminates hpos) ()
      (fun z => a * z.queries + b * z.steps + g z.val)
    refine h.trans ?_
    rw [← costExp_def, costExp_costBind, ← costExp_trial_step]
    refine costExp_congr _ _ _ fun x => ?_
    cases x with
    | inl r => exact costExp_costPure _ _ _ _
    | inr u => rfl
  by_cases htop : e = ⊤
  · exact le_top.trans htop.ge
  refine ENNReal.div_le_of_le_mul ?_
  let p := costExp 0 0 trial (fun o => o.elim 1 fun _ => 0)
  have hp : p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((trialSuccess_add_fail trial) ▸ le_add_self)
  refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top htop hp)).mp ?_
  rw [← he, ← mul_add, trialSuccess_add_fail, mul_one]

end Loop

end Papers.arxiv_2608_08616
