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

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost-Tracked Discrete Distributions and Moment Calculus

This module provides the discrete cost-tracked distribution API
`CostedPMF α := PMF (CostedOutcome α)` used across Sections 5 and 6 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. Named outcome records (`CostedOutcome`), moment/cost bundles (`HasFiniteCost`,
   `HasFiniteMoments`, `CostedMomentsEq`, `CostedAvgMoments`), and definitional unfolding lemmas.
2. Expectation and probability algebra (`pmfExp_*`, `pmfProb_*`), support-finiteness summability
   helpers, discrete Markov (`pmf_markov`), and discrete Chebyshev (`pmf_chebyshev`).
3. Finite uniform (`uniformPMF`) and Bernoulli (`bernoulliPMF`) PMF helpers.
4. Monadic composition (`costPure`, `addCost`, `costMap`, `costBind`), tower-property lemmas
   (`pmfExp_map_nonneg`, `pmfExp_map_of_abs`, `pmfExp_bind_nonneg`, `pmfExp_bind_of_abs`),
   and independent products (`costMul`, `costProdList`).
5. Independent sums and i.i.d. batch averages (`costIidSum`, `costIidSum_moments`, `costIidAvg`,
   `costIidAvg_moments`) for Theorem 1.3.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Cost-Tracked Outcomes, PMFs, and Unfolding API -/

section CostedPMFDefs

/-- Outcome of a discrete cost-tracked procedure: output value, oracle query count, and time
step count. -/
@[ext]
structure CostedOutcome (α : Type*) where
  /-- Output value. -/
  val : α
  /-- Number of oracle queries charged. -/
  queries : ℕ
  /-- Number of computational steps charged. -/
  steps : ℕ
deriving DecidableEq

/-- A discrete randomized procedure outputting a `CostedOutcome α` (value, oracle queries, and
time steps). -/
abbrev CostedPMF (α : Type*) : Type _ :=
  PMF (CostedOutcome α)

/-- Pure zero-cost distribution returning `a`. -/
@[expose] noncomputable def costPure {α : Type*} (a : α) : CostedPMF α :=
  PMF.pure ⟨a, 0, 0⟩

/-- Add deterministic `(dq, dt)` oracle/time cost to a `CostedPMF`. -/
@[expose] noncomputable def addCost {α : Type*} (dq dt : ℕ) (μ : CostedPMF α) : CostedPMF α :=
  μ.map fun s => ⟨s.val, s.queries + dq, s.steps + dt⟩

/-- Map the output value of a `CostedPMF`, adding `dt` extra time steps. -/
@[expose] noncomputable def costMap {α β : Type*} (dt : ℕ) (f : α → β) (μ : CostedPMF α) :
    CostedPMF β :=
  μ.map fun s => ⟨f s.val, s.queries, s.steps + dt⟩

/-- Sequential independent composition of `CostedPMF`s, summing oracle queries and time steps. -/
@[expose] noncomputable def costBind {α β : Type*} (μ : CostedPMF α) (f : α → CostedPMF β) :
    CostedPMF β :=
  μ.bind fun s => addCost s.queries s.steps (f s.val)

/-- Real-valued expectation `∑' x, (μ x).toReal * f x` of a function `f` under a `PMF`. -/
@[expose] noncomputable def pmfExp {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' x : α, (μ x).toReal * f x

open scoped Classical in
/-- Event probability `Pr_{x ~ μ}[P x]` as a real number in `[0, 1]`. -/
@[expose] noncomputable def pmfProb {α : Type*} (μ : PMF α) (P : α → Prop) : ℝ :=
  pmfExp μ (fun x => if P x then (1 : ℝ) else 0)

/-- Real-valued mean `E[Y]` of a real-valued `CostedPMF`. -/
@[expose] noncomputable def pmfMean (μ : CostedPMF ℝ) : ℝ :=
  pmfExp μ (fun x => x.val)

/-- Second moment `E[Y^2]` of a real-valued `CostedPMF`. -/
@[expose] noncomputable def pmfSecondMoment (μ : CostedPMF ℝ) : ℝ :=
  pmfExp μ (fun x => x.val ^ 2)

/-- Nonzero output probability `τ = Pr[Y ≠ 0]`. -/
@[expose] noncomputable def pmfNonzeroProb (μ : CostedPMF ℝ) : ℝ :=
  pmfProb μ (fun x => x.val ≠ 0)

/-- Expected oracle queries `E[q]`. -/
@[expose] noncomputable def pmfExpQueries {α : Type*} (μ : CostedPMF α) : ℝ :=
  pmfExp μ (fun x => (x.queries : ℝ))

/-- Expected time steps `E[t]`. -/
@[expose] noncomputable def pmfExpSteps {α : Type*} (μ : CostedPMF α) : ℝ :=
  pmfExp μ (fun x => (x.steps : ℝ))

lemma costPure_def {α : Type*} (a : α) :
    costPure a = PMF.pure ⟨a, 0, 0⟩ := rfl

lemma addCost_def {α : Type*} (dq dt : ℕ) (μ : CostedPMF α) :
    addCost dq dt μ = μ.map (fun s => ⟨s.val, s.queries + dq, s.steps + dt⟩) := rfl

lemma costMap_def {α β : Type*} (dt : ℕ) (f : α → β) (μ : CostedPMF α) :
    costMap dt f μ = μ.map (fun s => ⟨f s.val, s.queries, s.steps + dt⟩) := rfl

lemma costBind_def {α β : Type*} (μ : CostedPMF α) (f : α → CostedPMF β) :
    costBind μ f = μ.bind (fun s => addCost s.queries s.steps (f s.val)) := rfl

lemma pmfExp_def {α : Type*} (μ : PMF α) (f : α → ℝ) :
    pmfExp μ f = ∑' x : α, (μ x).toReal * f x := rfl

open scoped Classical in
lemma pmfProb_def {α : Type*} (μ : PMF α) (P : α → Prop) :
    pmfProb μ P = pmfExp μ (fun x => if P x then (1 : ℝ) else 0) := rfl

lemma pmfMean_def (μ : CostedPMF ℝ) :
    pmfMean μ = pmfExp μ (fun x => x.val) := rfl

lemma pmfSecondMoment_def (μ : CostedPMF ℝ) :
    pmfSecondMoment μ = pmfExp μ (fun x => x.val ^ 2) := rfl

lemma pmfNonzeroProb_def (μ : CostedPMF ℝ) :
    pmfNonzeroProb μ = pmfProb μ (fun x => x.val ≠ 0) := rfl

lemma pmfExpQueries_def {α : Type*} (μ : CostedPMF α) :
    pmfExpQueries μ = pmfExp μ (fun x => (x.queries : ℝ)) := rfl

lemma pmfExpSteps_def {α : Type*} (μ : CostedPMF α) :
    pmfExpSteps μ = pmfExp μ (fun x => (x.steps : ℝ)) := rfl

/-- Bundle stating that `μ : CostedPMF α` has finite expected oracle queries and time steps. -/
structure HasFiniteCost {α : Type*} (μ : CostedPMF α) : Prop where
  /-- Finite expected oracle queries. -/
  summable_queries : Summable (fun x : CostedOutcome α => (μ x).toReal * (x.queries : ℝ))
  /-- Finite expected time steps. -/
  summable_steps : Summable (fun x : CostedOutcome α => (μ x).toReal * (x.steps : ℝ))

/-- Bundle stating that `μ : CostedPMF ℝ` has finite second moment and finite expected costs. -/
structure HasFiniteMoments (μ : CostedPMF ℝ) : Prop where
  /-- Finite second moment `∑' x, (μ x).toReal * x.val ^ 2`. -/
  summable_sq : Summable (fun x : CostedOutcome ℝ => (μ x).toReal * x.val ^ 2)
  /-- Finite expected oracle queries. -/
  summable_queries : Summable (fun x : CostedOutcome ℝ => (μ x).toReal * (x.queries : ℝ))
  /-- Finite expected time steps. -/
  summable_steps : Summable (fun x : CostedOutcome ℝ => (μ x).toReal * (x.steps : ℝ))

/-- Exact moment and expected-cost specification for a real-valued `CostedPMF`. -/
structure CostedMomentsEq (μ : CostedPMF ℝ) (m m2 q t : ℝ) : Prop where
  /-- Finite second moment and finite expected costs. -/
  finite : HasFiniteMoments μ
  /-- Exact mean `E[Y] = m`. -/
  mean : pmfMean μ = m
  /-- Exact second moment `E[Y^2] = m2`. -/
  secondMoment : pmfSecondMoment μ = m2
  /-- Exact expected oracle queries `E[q] = q`. -/
  expQueries : pmfExpQueries μ = q
  /-- Exact expected time steps `E[t] = t`. -/
  expSteps : pmfExpSteps μ = t

lemma HasFiniteMoments.toHasFiniteCost {μ : CostedPMF ℝ} (h : HasFiniteMoments μ) :
    HasFiniteCost μ :=
  ⟨h.summable_queries, h.summable_steps⟩

end CostedPMFDefs

/-! ### 2. Expectation, Probability, and Concentration Inequalities -/

section ExpectationAndConcentration

lemma pmf_toReal_summable {α : Type*} (μ : PMF α) : Summable (fun x : α => (μ x).toReal) :=
  ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)

lemma pmf_toReal_tsum {α : Type*} (μ : PMF α) : ∑' x : α, (μ x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => μ.apply_ne_top x), μ.tsum_coe, ENNReal.toReal_one]

lemma pmf_toReal_nonneg {α : Type*} (μ : PMF α) (x : α) : 0 ≤ (μ x).toReal :=
  ENNReal.toReal_nonneg

lemma pmf_toReal_le_one {α : Type*} (μ : PMF α) (x : α) : (μ x).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)).trans_eq ENNReal.toReal_one

lemma summable_of_finite_support' {α : Type*} {g : α → ℝ} {S : Set α}
    (hS : S.Finite) (hzero : ∀ x, x ∉ S → g x = 0) : Summable g :=
  summable_of_ne_finset_zero (s := hS.toFinset) fun x hx =>
    hzero x (by simpa [Set.Finite.mem_toFinset] using hx)

lemma summable_of_support_finite {α : Type*} {f : α → ℝ}
    (hf : (Function.support f).Finite) : Summable f :=
  summable_of_finite_support' hf fun _ hx => by
    rwa [Function.mem_support, not_not] at hx

lemma pmf_summable_of_finite_support {α : Type*} {μ : PMF α}
    (hsupp : μ.support.Finite) (f : α → ℝ) :
    Summable (fun x => (μ x).toReal * f x) :=
  summable_of_finite_support' hsupp fun x hx => by
    rw [PMF.mem_support_iff, not_not] at hx
    simp only [hx, ENNReal.toReal_zero, zero_mul]

lemma HasFiniteMoments.summable_abs {μ : CostedPMF ℝ} (h : HasFiniteMoments μ) :
    Summable (fun x : CostedOutcome ℝ => (μ x).toReal * |x.val|) := by
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun x => ?_) ((pmf_toReal_summable μ).add h.summable_sq)
  have h1 : |x.val| ≤ 1 + x.val ^ 2 := by
    rcases le_total 0 x.val with hx | hx
    · rw [abs_of_nonneg hx]; nlinarith
    · rw [abs_of_nonpos hx]; nlinarith
  have := mul_le_mul_of_nonneg_left h1 (pmf_toReal_nonneg μ x)
  linarith

lemma HasFiniteMoments.summable_val {μ : CostedPMF ℝ} (h : HasFiniteMoments μ) :
    Summable (fun x : CostedOutcome ℝ => (μ x).toReal * x.val) := by
  refine Summable.of_norm ?_
  have hnorm : ∀ x : CostedOutcome ℝ, ‖(μ x).toReal * x.val‖ = (μ x).toReal * |x.val| :=
    fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hnorm]
  exact h.summable_abs

lemma pmfExp_congr {α : Type*} (μ : PMF α) {f g : α → ℝ} (h : ∀ x, f x = g x) :
    pmfExp μ f = pmfExp μ g := by
  rw [pmfExp_def, pmfExp_def]
  exact tsum_congr fun x => by rw [h x]

lemma pmfExp_congr_support {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (h : ∀ x ∈ μ.support, f x = g x) :
    pmfExp μ f = pmfExp μ g := by
  rw [pmfExp_def, pmfExp_def]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp only [hx, ENNReal.toReal_zero, zero_mul]

lemma pmfExp_const {α : Type*} (μ : PMF α) (c : ℝ) :
    pmfExp μ (fun _ => c) = c := by
  rw [pmfExp_def, tsum_mul_right, pmf_toReal_tsum, one_mul]

lemma pmfExp_add {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : Summable (fun x => (μ x).toReal * f x))
    (hg : Summable (fun x => (μ x).toReal * g x)) :
    pmfExp μ (fun x => f x + g x) = pmfExp μ f + pmfExp μ g := by
  rw [pmfExp_def, pmfExp_def, pmfExp_def, ← hf.tsum_add hg]
  exact tsum_congr fun x => mul_add _ _ _

lemma pmfExp_sub {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : Summable (fun x => (μ x).toReal * f x))
    (hg : Summable (fun x => (μ x).toReal * g x)) :
    pmfExp μ (fun x => f x - g x) = pmfExp μ f - pmfExp μ g := by
  rw [pmfExp_def, pmfExp_def, pmfExp_def, ← hf.tsum_sub hg]
  exact tsum_congr fun x => mul_sub _ _ _

lemma pmfExp_mul_left {α : Type*} (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExp μ (fun x => c * f x) = c * pmfExp μ f := by
  rw [pmfExp_def, pmfExp_def, ← tsum_mul_left]
  exact tsum_congr fun x => by ring

lemma pmfExp_mul_right {α : Type*} (μ : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfExp μ (fun x => f x * c) = pmfExp μ f * c := by
  rw [pmfExp_def, pmfExp_def, ← tsum_mul_right]
  exact tsum_congr fun x => (mul_assoc _ _ _).symm

lemma pmfExp_nonneg {α : Type*} (μ : PMF α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ pmfExp μ f := by
  rw [pmfExp_def]
  exact tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hf x)

lemma pmfExp_mono {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : Summable (fun x => (μ x).toReal * f x))
    (hg : Summable (fun x => (μ x).toReal * g x))
    (hle : ∀ x, f x ≤ g x) :
    pmfExp μ f ≤ pmfExp μ g := by
  rw [pmfExp_def, pmfExp_def]
  exact hf.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg) hg

lemma pmfExp_le_of_support_le {α : Type*} (μ : PMF α) (f : α → ℝ) (B : ℝ)
    (hs : Summable (fun x => (μ x).toReal * f x)) (hle : ∀ x ∈ μ.support, f x ≤ B) :
    pmfExp μ f ≤ B := by
  rw [pmfExp_def]
  calc ∑' x, (μ x).toReal * f x
      ≤ ∑' x, (μ x).toReal * B := hs.tsum_le_tsum (fun x => by
        by_cases hx : x ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hle x hx) ENNReal.toReal_nonneg
        · rw [PMF.mem_support_iff, not_not] at hx
          simp only [hx, ENNReal.toReal_zero, zero_mul, le_refl])
        ((pmf_toReal_summable μ).mul_right B)
    _ = B := by rw [tsum_mul_right, pmf_toReal_tsum, one_mul]

lemma pmf_pure_summable {α : Type*} (a : α) (f : α → ℝ) :
    Summable (fun x => (PMF.pure a x).toReal * f x) :=
  summable_of_ne_finset_zero (s := {a}) fun x hx => by
    have hne : x ≠ a := by simpa [Finset.mem_singleton] using hx
    simp only [PMF.pure_apply, hne, ↓reduceIte, ENNReal.toReal_zero, zero_mul]

lemma pmfExp_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExp (PMF.pure a) f = f a := by
  rw [pmfExp_def, tsum_eq_single a]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro x hx
    simp only [PMF.pure_apply, hx, ↓reduceIte, ENNReal.toReal_zero, zero_mul]

lemma pmf_indicator_summable {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    Summable (fun x : α => (μ x).toReal * (if P x then (1 : ℝ) else 0)) := by
  refine Summable.of_nonneg_of_le
    (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    (fun x => ?_) (pmf_toReal_summable μ)
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact ENNReal.toReal_nonneg

lemma pmfProb_eq_pmfExp {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P = pmfExp μ (fun x => if P x then (1 : ℝ) else 0) := by
  classical
  rw [pmfProb_def]
  refine pmfExp_congr μ fun x => ?_
  by_cases hx : P x <;> simp only [hx, ↓reduceIte]

lemma pmfProb_congr {α : Type*} (μ : PMF α) {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    pmfProb μ P = pmfProb μ Q := by
  classical
  rw [pmfProb_def, pmfProb_def]
  exact pmfExp_congr μ fun x => by simp only [h x]

lemma pmfProb_mono {α : Type*} (μ : PMF α) {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    pmfProb μ P ≤ pmfProb μ Q := by
  classical
  rw [pmfProb_def, pmfProb_def]
  refine pmfExp_mono μ (pmf_indicator_summable μ P) (pmf_indicator_summable μ Q) fun x => ?_
  by_cases hP : P x
  · simp only [hP, h x hP, ↓reduceIte, le_refl]
  · simp only [hP, ↓reduceIte]; split_ifs <;> norm_num

lemma pmfProb_pure {α : Type*} (a : α) (P : α → Prop) [Decidable (P a)] :
    pmfProb (PMF.pure a) P = if P a then (1 : ℝ) else 0 := by
  classical
  rw [pmfProb_def, pmfExp_pure]
  by_cases h : P a <;> simp only [h, ↓reduceIte]

lemma pmfProb_nonneg {α : Type*} (μ : PMF α) (P : α → Prop) : 0 ≤ pmfProb μ P := by
  classical
  rw [pmfProb_def]
  exact pmfExp_nonneg μ fun _ => by split_ifs <;> norm_num

lemma pmfProb_le_one {α : Type*} (μ : PMF α) (P : α → Prop) : pmfProb μ P ≤ 1 := by
  classical
  calc pmfProb μ P
      = pmfExp μ (fun x => if P x then (1 : ℝ) else 0) := pmfProb_eq_pmfExp μ P
    _ ≤ pmfExp μ (fun _ => (1 : ℝ)) :=
        pmfExp_mono μ (pmf_indicator_summable μ P) ((pmf_toReal_summable μ).mul_right 1) fun _ => by
          split_ifs <;> norm_num
    _ = 1 := pmfExp_const μ 1

lemma pmfProb_compl {α : Type*} (μ : PMF α) (P : α → Prop) :
    pmfProb μ (fun x => ¬P x) = 1 - pmfProb μ P := by
  classical
  have hadd : pmfProb μ P + pmfProb μ (fun x => ¬P x) = 1 := by
    rw [pmfProb_eq_pmfExp μ P, pmfProb_eq_pmfExp μ (fun x => ¬P x),
      ← pmfExp_add μ (pmf_indicator_summable μ P) (pmf_indicator_summable μ (fun x => ¬P x))]
    calc pmfExp μ (fun x => (if P x then (1 : ℝ) else 0) + (if ¬P x then (1 : ℝ) else 0))
        = pmfExp μ (fun _ => (1 : ℝ)) :=
          pmfExp_congr μ fun x => by by_cases h : P x <;> simp [h]
      _ = 1 := pmfExp_const μ 1
  linarith

lemma pmfProb_union_le {α : Type*} (μ : PMF α) (P Q : α → Prop) :
    pmfProb μ (fun x => P x ∨ Q x) ≤ pmfProb μ P + pmfProb μ Q := by
  classical
  have hsP := pmf_indicator_summable μ P
  have hsQ := pmf_indicator_summable μ Q
  have hsPQ := pmf_indicator_summable μ (fun x => P x ∨ Q x)
  rw [pmfProb_eq_pmfExp μ (fun x => P x ∨ Q x), pmfProb_eq_pmfExp μ P, pmfProb_eq_pmfExp μ Q,
    ← pmfExp_add μ hsP hsQ]
  refine pmfExp_mono μ hsPQ ((hsP.add hsQ).congr fun x => (mul_add _ _ _).symm) fun x => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

/-- Discrete Markov's inequality for `PMF`. -/
theorem pmf_markov {α : Type*} (μ : PMF α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hsumm : Summable (fun x => (μ x).toReal * f x)) {a : ℝ} (ha : 0 < a) :
    pmfProb μ (fun x => a ≤ f x) ≤ pmfExp μ f / a := by
  classical
  rw [le_div_iff₀ ha, pmfProb_eq_pmfExp μ (fun x => a ≤ f x), ← pmfExp_mul_right]
  have hsP := pmf_indicator_summable μ (fun x => a ≤ f x)
  refine pmfExp_mono μ ((hsP.mul_right a).congr fun x => mul_assoc _ _ _) hsumm fun x => ?_
  by_cases h : a ≤ f x
  · simp only [h, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte, zero_mul]; exact hf x

/-- Discrete Chebyshev's inequality for `CostedPMF ℝ`. -/
theorem pmf_chebyshev (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ) {t : ℝ} (ht : 0 < t) :
    pmfProb μ (fun x => t ≤ |x.val - pmfMean μ|) ≤
      (pmfSecondMoment μ - (pmfMean μ) ^ 2) / t ^ 2 := by
  set m := pmfMean μ
  have hexp : ∀ x : CostedOutcome ℝ,
      (x.val - m) ^ 2 = x.val ^ 2 - (2 * m) * x.val + m ^ 2 := fun x => by ring
  have h2m : Summable (fun x : CostedOutcome ℝ => (μ x).toReal * ((2 * m) * x.val)) :=
    (hfin.summable_val.mul_left (2 * m)).congr fun x => by ring
  have hm2 : Summable (fun x : CostedOutcome ℝ => (μ x).toReal * m ^ 2) :=
    (pmf_toReal_summable μ).mul_right (m ^ 2)
  have hsub_summ : Summable (fun x : CostedOutcome ℝ =>
      (μ x).toReal * (x.val ^ 2 - (2 * m) * x.val)) :=
    (hfin.summable_sq.sub h2m).congr fun x => (mul_sub _ _ _).symm
  have hsq_summ : Summable (fun x : CostedOutcome ℝ => (μ x).toReal * (x.val - m) ^ 2) :=
    (hsub_summ.add hm2).congr fun x => by rw [hexp x, mul_add]
  have hvar_eq : pmfExp μ (fun x => (x.val - m) ^ 2) = pmfSecondMoment μ - m ^ 2 := by
    rw [pmfExp_congr μ hexp, pmfExp_add μ hsub_summ hm2, pmfExp_sub μ hfin.summable_sq h2m,
      pmfExp_mul_left, pmfExp_const, ← pmfSecondMoment_def, ← pmfMean_def]
    simp only [m]; ring
  have hmarkov := pmf_markov μ (f := fun x => (x.val - m) ^ 2) (fun _ => sq_nonneg _) hsq_summ
    (pow_pos ht 2)
  rw [hvar_eq] at hmarkov
  refine le_trans (le_of_eq (pmfProb_congr μ fun x => ?_)) hmarkov
  constructor
  · intro h; nlinarith [abs_nonneg (x.val - m), sq_abs (x.val - m)]
  · intro h
    have hsq : t ^ 2 ≤ |x.val - m| ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (x.val - m)]

end ExpectationAndConcentration

/-! ### 3. Finite Uniform and Bernoulli PMF Helpers -/

section FiniteUniformAndBernoulli

/-- Uniform distribution on a finite nonempty type `α`. -/
@[expose] noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  haveI : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)) := ⟨by
    rw [MeasureTheory.Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩
  (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)).toPMF

@[simp] lemma uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have _ : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)) := ⟨by
    rw [MeasureTheory.Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩
  rw [uniformPMF, MeasureTheory.Measure.toPMF_apply,
    MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
    Finset.card_univ]

lemma uniformPMF_toReal (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    (uniformPMF α x).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma pmfExp_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    pmfExp (uniformPMF α) f = (∑ x : α, f x) / (Fintype.card α : ℝ) := by
  rw [pmfExp_def, tsum_fintype]
  simp_rw [uniformPMF_toReal]
  rw [← Finset.mul_sum, div_eq_inv_mul]

lemma pmfProb_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    pmfProb (uniformPMF α) P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [pmfProb_eq_pmfExp, pmfExp_uniformOfFintype, Finset.sum_boole]

lemma pmfExp_bool (μ : PMF Bool) (f : Bool → ℝ) :
    pmfExp μ f = (μ true).toReal * f true + (μ false).toReal * f false := by
  rw [pmfExp_def, tsum_fintype, Fintype.sum_bool]

lemma pmfExp_uniformBool (f : Bool → ℝ) :
    pmfExp (uniformPMF Bool) f = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [pmfExp_bool, uniformPMF_toReal, uniformPMF_toReal, Fintype.card_bool]
  norm_num

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]` and
`false` with probability `1 - p`. -/
@[expose] noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩).toPMF

@[simp] lemma bernoulliPMF_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  rw [bernoulliPMF, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (MeasurableSet.singleton true) (Set.mem_singleton true) (by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal hp0).symm

@[simp] lemma bernoulliPMF_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  rw [bernoulliPMF, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (MeasurableSet.singleton false) (by simp) (Set.mem_singleton false)]
  exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)).symm

lemma bernoulliPMF_toReal_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  rw [bernoulliPMF_apply_true, ENNReal.toReal_ofReal hp0]

lemma bernoulliPMF_toReal_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  rw [bernoulliPMF_apply_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

lemma pmfExp_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    pmfExp (bernoulliPMF p hp0 hp1) f = p * f true + (1 - p) * f false := by
  rw [pmfExp_bool, bernoulliPMF_toReal_true, bernoulliPMF_toReal_false]

lemma pmfProb_bernoulli_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfProb (bernoulliPMF p hp0 hp1) (fun b => b = true) = p := by
  rw [pmfProb_eq_pmfExp, pmfExp_bernoulli]
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]

lemma pmfProb_bernoulli_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfProb (bernoulliPMF p hp0 hp1) (fun b => b = false) = 1 - p := by
  rw [pmfProb_eq_pmfExp, pmfExp_bernoulli]
  simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, zero_add]

end FiniteUniformAndBernoulli

/-! ### 4. Monadic Composition, Tower Properties, and Independent Products -/

section TowerAndProducts

private lemma max_add_max_neg (r : ℝ) : max r 0 + max (-r) 0 = |r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

private lemma max_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Nonneg `pmfExp` under `PMF.map` equals `pmfExp` of composition. -/
lemma pmfExp_map_nonneg {α β : Type*} (μ : PMF α) (g : α → β) {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) (hsumm : Summable (fun a => (μ a).toReal * f (g a))) :
    Summable (fun b => (μ.map g b).toReal * f b) ∧
    pmfExp (μ.map g) f = pmfExp μ (f ∘ g) := by
  have heq_enn : ∑' b : β, (μ.map g b) * ENNReal.ofReal (f b) =
      ∑' a : α, μ a * ENNReal.ofReal (f (g a)) := by
    simp only [PMF.map_apply]
    conv_lhs =>
      arg 1; ext b
      rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single (g a)]
    · simp only [↓reduceIte]
    · intro b hb; simp only [hb, ↓reduceIte, zero_mul]
  have hne_top : ∑' a : α, μ a * ENNReal.ofReal (f (g a)) ≠ ⊤ := by
    have h1 : ∑' a : α, μ a * ENNReal.ofReal (f (g a)) =
        ENNReal.ofReal (∑' a : α, (μ a).toReal * f (g a)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun a => mul_nonneg ENNReal.toReal_nonneg (hf (g a))) hsumm]
      refine tsum_congr fun a => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    rw [h1]; exact ENNReal.ofReal_ne_top
  have hne_top_b : ∑' b : β, (μ.map g b) * ENNReal.ofReal (f b) ≠ ⊤ := heq_enn ▸ hne_top
  have hsumm_b : Summable (fun b : β => (μ.map g b).toReal * f b) := by
    refine (ENNReal.summable_toReal hne_top_b).congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf b)]
  refine ⟨hsumm_b, ?_⟩
  rw [pmfExp_def, pmfExp_def]
  have hL : ∑' b : β, (μ.map g b).toReal * f b =
      (∑' b : β, (μ.map g b) * ENNReal.ofReal (f b)).toReal := by
    rw [ENNReal.tsum_toReal_eq
      (fun b => ENNReal.mul_ne_top ((μ.map g).apply_ne_top b) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf b)]
  have hR : ∑' a : α, (μ a).toReal * f (g a) =
      (∑' a : α, μ a * ENNReal.ofReal (f (g a))).toReal := by
    rw [ENNReal.tsum_toReal_eq
      (fun a => ENNReal.mul_ne_top (μ.apply_ne_top a) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf (g a))]
  rw [hL, heq_enn, ← hR]; rfl

/-- Signed `pmfExp` under `PMF.map` when `|f ∘ g|` has finite expectation. -/
lemma pmfExp_map_of_abs {α β : Type*} (μ : PMF α) (g : α → β) {f : β → ℝ}
    (habs : Summable (fun a => (μ a).toReal * |f (g a)|)) :
    Summable (fun b => (μ.map g b).toReal * |f b|) ∧
    pmfExp (μ.map g) f = pmfExp μ (f ∘ g) := by
  let fp : β → ℝ := fun b => max (f b) 0
  let fm : β → ℝ := fun b => max (-f b) 0
  have hsp : Summable (fun a => (μ a).toReal * fp (g a)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun _ => mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
        ENNReal.toReal_nonneg) habs
  have hsm : Summable (fun a => (μ a).toReal * fm (g a)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun _ => mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _))
        ENNReal.toReal_nonneg) habs
  obtain ⟨hsp_b, hep⟩ := pmfExp_map_nonneg μ g (f := fp) (fun _ => le_max_right _ _) hsp
  obtain ⟨hsm_b, hem⟩ := pmfExp_map_nonneg μ g (f := fm) (fun _ => le_max_right _ _) hsm
  have habs_b : Summable (fun b => (μ.map g b).toReal * |f b|) :=
    (hsp_b.add hsm_b).congr fun b => by
      dsimp only [fp, fm]
      rw [← mul_add, max_add_max_neg]
  refine ⟨habs_b, ?_⟩
  have hsub_b : pmfExp (μ.map g) f = pmfExp (μ.map g) fp - pmfExp (μ.map g) fm := by
    rw [← pmfExp_sub (μ.map g) hsp_b hsm_b]
    exact pmfExp_congr (μ.map g) fun b => (max_sub_max_neg (f b)).symm
  have hsub_a : pmfExp μ (f ∘ g) = pmfExp μ (fp ∘ g) - pmfExp μ (fm ∘ g) := by
    have h1 : pmfExp μ (f ∘ g) = pmfExp μ (fun a => fp (g a) - fm (g a)) :=
      pmfExp_congr μ fun a => (max_sub_max_neg (f (g a))).symm
    exact h1.trans (pmfExp_sub μ hsp hsm)
  rw [hsub_b, hep, hem, ← hsub_a]

/-- Nonneg `pmfExp` under `PMF.bind`:
tower property `E_{b ~ μ.bind f}[h b] = E_{a ~ μ}[E_{b ~ f a}[h b]]`. -/
lemma pmfExp_bind_nonneg {α β : Type*} (μ : PMF α) (f : α → PMF β) {h : β → ℝ}
    (hh : ∀ b, 0 ≤ h b)
    (hinner : ∀ a, Summable (fun b => (f a b).toReal * h b))
    (houter : Summable (fun a => (μ a).toReal * pmfExp (f a) h)) :
    Summable (fun b => (μ.bind f b).toReal * h b) ∧
    pmfExp (μ.bind f) h = pmfExp μ (fun a => pmfExp (f a) h) := by
  have heq_enn : ∑' b : β, (μ.bind f b) * ENNReal.ofReal (h b) =
      ∑' a : α, μ a * (∑' b : β, f a b * ENNReal.ofReal (h b)) := by
    simp only [PMF.bind_apply]
    conv_lhs =>
      arg 1; ext b
      rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun b => mul_assoc _ _ _
  have hinner_nn : ∀ a : α, 0 ≤ pmfExp (f a) h := fun a => pmfExp_nonneg (f a) hh
  have hinner_enn : ∀ a : α,
      ∑' b : β, f a b * ENNReal.ofReal (h b) = ENNReal.ofReal (pmfExp (f a) h) := fun a => by
    rw [pmfExp_def, ENNReal.ofReal_tsum_of_nonneg
      (fun b => mul_nonneg ENNReal.toReal_nonneg (hh b)) (hinner a)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((f a).apply_ne_top b)]
  have hne_top : ∑' a : α, μ a * (∑' b : β, f a b * ENNReal.ofReal (h b)) ≠ ⊤ := by
    simp_rw [hinner_enn]
    have h1 : ∑' a : α, μ a * ENNReal.ofReal (pmfExp (f a) h) =
        ENNReal.ofReal (∑' a : α, (μ a).toReal * pmfExp (f a) h) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun a => mul_nonneg ENNReal.toReal_nonneg (hinner_nn a)) houter]
      refine tsum_congr fun a => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    rw [h1]; exact ENNReal.ofReal_ne_top
  have hne_top_b : ∑' b : β, (μ.bind f b) * ENNReal.ofReal (h b) ≠ ⊤ := heq_enn ▸ hne_top
  have hsumm_b : Summable (fun b : β => (μ.bind f b).toReal * h b) := by
    refine (ENNReal.summable_toReal hne_top_b).congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh b)]
  refine ⟨hsumm_b, ?_⟩
  have hL : ∑' b : β, (μ.bind f b).toReal * h b =
      (∑' b : β, (μ.bind f b) * ENNReal.ofReal (h b)).toReal := by
    rw [ENNReal.tsum_toReal_eq
      (fun b => ENNReal.mul_ne_top ((μ.bind f).apply_ne_top b) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh b)]
  have hR : ∑' a : α, (μ a).toReal * pmfExp (f a) h =
      (∑' a : α, μ a * (∑' b : β, f a b * ENNReal.ofReal (h b))).toReal := by
    simp_rw [hinner_enn]
    rw [ENNReal.tsum_toReal_eq
      (fun a => ENNReal.mul_ne_top (μ.apply_ne_top a) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hinner_nn a)]
  rw [pmfExp_def, pmfExp_def, hL, heq_enn, ← hR]

/-- Signed `pmfExp` under `PMF.bind` when `|h|` has finite iterated expectation. -/
lemma pmfExp_bind_of_abs {α β : Type*} (μ : PMF α) (f : α → PMF β) {h : β → ℝ}
    (hinner : ∀ a, Summable (fun b => (f a b).toReal * |h b|))
    (houter : Summable (fun a => (μ a).toReal * pmfExp (f a) (fun b => |h b|))) :
    Summable (fun b => (μ.bind f b).toReal * |h b|) ∧
    pmfExp (μ.bind f) h = pmfExp μ (fun a => pmfExp (f a) h) := by
  let hp : β → ℝ := fun b => max (h b) 0
  let hm : β → ℝ := fun b => max (-h b) 0
  have hsp_in : ∀ a, Summable (fun b => (f a b).toReal * hp b) := fun a =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun _ => mul_le_mul_of_nonneg_left
        (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg) (hinner a)
  have hsm_in : ∀ a, Summable (fun b => (f a b).toReal * hm b) := fun a =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun _ => mul_le_mul_of_nonneg_left
        (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg) (hinner a)
  have hsp_out : Summable (fun a => (μ a).toReal * pmfExp (f a) hp) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (pmfExp_nonneg (f a) fun _ => le_max_right _ _))
      (fun a => mul_le_mul_of_nonneg_left
        (pmfExp_mono (f a) (hsp_in a) (hinner a) fun _ => max_le (le_abs_self _) (abs_nonneg _))
        ENNReal.toReal_nonneg) houter
  have hsm_out : Summable (fun a => (μ a).toReal * pmfExp (f a) hm) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (pmfExp_nonneg (f a) fun _ => le_max_right _ _))
      (fun a => mul_le_mul_of_nonneg_left
        (pmfExp_mono (f a) (hsm_in a) (hinner a) fun _ => max_le (neg_le_abs _) (abs_nonneg _))
        ENNReal.toReal_nonneg) houter
  obtain ⟨hsp_b, hep⟩ :=
    pmfExp_bind_nonneg μ f (h := hp) (fun _ => le_max_right _ _) hsp_in hsp_out
  obtain ⟨hsm_b, hem⟩ :=
    pmfExp_bind_nonneg μ f (h := hm) (fun _ => le_max_right _ _) hsm_in hsm_out
  have habs_b : Summable (fun b => (μ.bind f b).toReal * |h b|) :=
    (hsp_b.add hsm_b).congr fun b => by
      dsimp only [hp, hm]
      rw [← mul_add, max_add_max_neg]
  refine ⟨habs_b, ?_⟩
  have hL : pmfExp (μ.bind f) h = pmfExp (μ.bind f) hp - pmfExp (μ.bind f) hm := by
    rw [← pmfExp_sub (μ.bind f) hsp_b hsm_b]
    exact pmfExp_congr (μ.bind f) fun b => (max_sub_max_neg (h b)).symm
  have hR : pmfExp μ (fun a => pmfExp (f a) h) =
      pmfExp μ (fun a => pmfExp (f a) hp) - pmfExp μ (fun a => pmfExp (f a) hm) := by
    rw [← pmfExp_sub μ hsp_out hsm_out]
    refine pmfExp_congr μ fun a => ?_
    rw [← pmfExp_sub (f a) (hsp_in a) (hsm_in a)]
    exact pmfExp_congr (f a) fun b => (max_sub_max_neg (h b)).symm
  rw [hL, hep, hem, ← hR]

lemma pmfProb_map {α β : Type*} (μ : PMF α) (g : α → β) (P : β → Prop) :
    pmfProb (μ.map g) P = pmfProb μ (fun x => P (g x)) := by
  classical
  rw [pmfProb_eq_pmfExp (μ.map g) P, pmfProb_eq_pmfExp μ (fun x => P (g x))]
  exact (pmfExp_map_nonneg μ g (f := fun y => if P y then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
    (pmf_indicator_summable μ (fun x => P (g x)))).2

lemma pmfProb_bind {α β : Type*} (μ : PMF α) (f : α → PMF β) (P : β → Prop) :
    pmfProb (μ.bind f) P = pmfExp μ (fun a => pmfProb (f a) P) := by
  classical
  rw [pmfProb_eq_pmfExp (μ.bind f) P]
  have houter : Summable (fun a => (μ a).toReal * pmfProb (f a) P) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (pmf_toReal_nonneg μ a) (pmfProb_nonneg (f a) P))
      (fun a => mul_le_of_le_one_right (pmf_toReal_nonneg μ a) (pmfProb_le_one (f a) P))
      (pmf_toReal_summable μ)
  have hb := (pmfExp_bind_nonneg μ f (h := fun b => if P b then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
    (fun a => pmf_indicator_summable (f a) P)
    (by simpa only [← pmfProb_eq_pmfExp] using houter)).2
  rw [hb]
  exact pmfExp_congr μ fun a => (pmfProb_eq_pmfExp (f a) P).symm

lemma costPure_summable {α : Type*} (a : α) (f : CostedOutcome α → ℝ) :
    Summable (fun x => (costPure a x).toReal * f x) := by
  rw [costPure_def]
  exact pmf_pure_summable (CostedOutcome.mk a 0 0) f

lemma pmfExp_costPure {α : Type*} (a : α) (f : CostedOutcome α → ℝ) :
    pmfExp (costPure a) f = f ⟨a, 0, 0⟩ := by
  rw [costPure_def]
  exact pmfExp_pure ⟨a, 0, 0⟩ f

lemma pmfProb_costPure {α : Type*} (a : α) (P : CostedOutcome α → Prop)
    [Decidable (P ⟨a, 0, 0⟩)] :
    pmfProb (costPure a) P = if P ⟨a, 0, 0⟩ then (1 : ℝ) else 0 := by
  rw [costPure_def]
  exact pmfProb_pure ⟨a, 0, 0⟩ P

lemma costPure_hasFiniteCost {α : Type*} (a : α) : HasFiniteCost (costPure a) :=
  ⟨costPure_summable a _, costPure_summable a _⟩

lemma pmfExpQueries_costPure {α : Type*} (a : α) : pmfExpQueries (costPure a) = 0 := by
  rw [pmfExpQueries_def, pmfExp_costPure]
  exact Nat.cast_zero

lemma pmfExpSteps_costPure {α : Type*} (a : α) : pmfExpSteps (costPure a) = 0 := by
  rw [pmfExpSteps_def, pmfExp_costPure]
  exact Nat.cast_zero

lemma pmfProb_addCost {α : Type*} (dq dt : ℕ) (μ : CostedPMF α) (P : α → Prop) :
    pmfProb (addCost dq dt μ) (fun s => P s.val) = pmfProb μ (fun s => P s.val) := by
  rw [addCost_def, pmfProb_map]

lemma addCost_queries {α : Type*} (dq dt : ℕ) {μ : CostedPMF α}
    (hq : Summable (fun s => (μ s).toReal * (s.queries : ℝ))) :
    Summable (fun z => (addCost dq dt μ z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (addCost dq dt μ) = pmfExpQueries μ + (dq : ℝ) := by
  have hin : Summable (fun s => (μ s).toReal * ((s.queries + dq : ℕ) : ℝ)) :=
    (hq.add ((pmf_toReal_summable μ).mul_right (dq : ℝ))).congr fun s => by
      push_cast; ring
  have hm := pmfExp_map_nonneg μ (fun s => CostedOutcome.mk s.val (s.queries + dq) (s.steps + dt))
    (f := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _) hin
  refine ⟨hm.1, ?_⟩
  rw [pmfExpQueries_def, addCost_def, hm.2]
  have hcast : ∀ s : CostedOutcome α,
      ((fun z : CostedOutcome α => (z.queries : ℝ)) ∘
        (fun s => CostedOutcome.mk s.val (s.queries + dq) (s.steps + dt))) s =
        (s.queries : ℝ) + (dq : ℝ) :=
    fun s => by dsimp only [Function.comp_apply]; push_cast; rfl
  rw [pmfExp_congr μ hcast, pmfExp_add μ hq ((pmf_toReal_summable μ).mul_right (dq : ℝ)),
    pmfExp_const, ← pmfExpQueries_def]

lemma addCost_steps {α : Type*} (dq dt : ℕ) {μ : CostedPMF α}
    (ht : Summable (fun s => (μ s).toReal * (s.steps : ℝ))) :
    Summable (fun z => (addCost dq dt μ z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (addCost dq dt μ) = pmfExpSteps μ + (dt : ℝ) := by
  have hin : Summable (fun s => (μ s).toReal * ((s.steps + dt : ℕ) : ℝ)) :=
    (ht.add ((pmf_toReal_summable μ).mul_right (dt : ℝ))).congr fun s => by
      push_cast; ring
  have hm := pmfExp_map_nonneg μ (fun s => CostedOutcome.mk s.val (s.queries + dq) (s.steps + dt))
    (f := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _) hin
  refine ⟨hm.1, ?_⟩
  rw [pmfExpSteps_def, addCost_def, hm.2]
  have hcast : ∀ s : CostedOutcome α,
      ((fun z : CostedOutcome α => (z.steps : ℝ)) ∘
        (fun s => CostedOutcome.mk s.val (s.queries + dq) (s.steps + dt))) s =
        (s.steps : ℝ) + (dt : ℝ) :=
    fun s => by dsimp only [Function.comp_apply]; push_cast; rfl
  rw [pmfExp_congr μ hcast, pmfExp_add μ ht ((pmf_toReal_summable μ).mul_right (dt : ℝ)),
    pmfExp_const, ← pmfExpSteps_def]

lemma addCost_hasFiniteCost {α : Type*} (dq dt : ℕ) {μ : CostedPMF α} (h : HasFiniteCost μ) :
    HasFiniteCost (addCost dq dt μ) :=
  ⟨(addCost_queries dq dt h.summable_queries).1, (addCost_steps dq dt h.summable_steps).1⟩

lemma pmfProb_costMap {α β : Type*} (dt : ℕ) (f : α → β) (μ : CostedPMF α) (P : β → Prop) :
    pmfProb (costMap dt f μ) (fun s => P s.val) = pmfProb μ (fun s => P (f s.val)) := by
  rw [costMap_def, pmfProb_map]

lemma costMap_queries {α β : Type*} (dt : ℕ) (f : α → β) {μ : CostedPMF α}
    (hq : Summable (fun s => (μ s).toReal * (s.queries : ℝ))) :
    Summable (fun z => (costMap dt f μ z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (costMap dt f μ) = pmfExpQueries μ := by
  have hm := pmfExp_map_nonneg μ (fun s => CostedOutcome.mk (f s.val) s.queries (s.steps + dt))
    (f := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _) hq
  refine ⟨hm.1, ?_⟩
  rw [pmfExpQueries_def, costMap_def, hm.2, pmfExpQueries_def]
  rfl

lemma costMap_steps {α β : Type*} (dt : ℕ) (f : α → β) {μ : CostedPMF α}
    (ht : Summable (fun s => (μ s).toReal * (s.steps : ℝ))) :
    Summable (fun z => (costMap dt f μ z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (costMap dt f μ) = pmfExpSteps μ + (dt : ℝ) := by
  have hin : Summable (fun s => (μ s).toReal * ((s.steps + dt : ℕ) : ℝ)) :=
    (ht.add ((pmf_toReal_summable μ).mul_right (dt : ℝ))).congr fun s => by
      push_cast; ring
  have hm := pmfExp_map_nonneg μ (fun s => CostedOutcome.mk (f s.val) s.queries (s.steps + dt))
    (f := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _) hin
  refine ⟨hm.1, ?_⟩
  rw [pmfExpSteps_def, costMap_def, hm.2]
  have hcast : ∀ s : CostedOutcome α,
      ((fun z : CostedOutcome β => (z.steps : ℝ)) ∘
        (fun s => CostedOutcome.mk (f s.val) s.queries (s.steps + dt))) s =
        (s.steps : ℝ) + (dt : ℝ) :=
    fun s => by dsimp only [Function.comp_apply]; push_cast; rfl
  rw [pmfExp_congr μ hcast, pmfExp_add μ ht ((pmf_toReal_summable μ).mul_right (dt : ℝ)),
    pmfExp_const, ← pmfExpSteps_def]

lemma costMap_hasFiniteCost {α β : Type*} (dt : ℕ) (f : α → β) {μ : CostedPMF α}
    (h : HasFiniteCost μ) : HasFiniteCost (costMap dt f μ) :=
  ⟨(costMap_queries dt f h.summable_queries).1, (costMap_steps dt f h.summable_steps).1⟩

lemma pmfProb_costBind {α β : Type*} (μ : CostedPMF α) (f : α → CostedPMF β) (P : β → Prop) :
    pmfProb (costBind μ f) (fun z => P z.val) =
      pmfExp μ (fun s => pmfProb (f s.val) (fun z => P z.val)) := by
  rw [costBind_def, pmfProb_bind]
  exact pmfExp_congr μ fun s => pmfProb_addCost s.queries s.steps (f s.val) P

lemma costBind_queries {α β : Type*} (μ : CostedPMF α) (f : α → CostedPMF β)
    (hμq : Summable (fun s => (μ s).toReal * (s.queries : ℝ)))
    (hfq : ∀ a, Summable (fun z => (f a z).toReal * (z.queries : ℝ)))
    (hout : Summable (fun s => (μ s).toReal * pmfExpQueries (f s.val))) :
    Summable (fun z => (costBind μ f z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (costBind μ f) =
      pmfExpQueries μ + pmfExp μ (fun s => pmfExpQueries (f s.val)) := by
  have hinner : ∀ s : CostedOutcome α,
      Summable (fun z => (addCost s.queries s.steps (f s.val) z).toReal * (z.queries : ℝ)) ∧
      pmfExp (addCost s.queries s.steps (f s.val)) (fun z => (z.queries : ℝ)) =
        pmfExpQueries (f s.val) + (s.queries : ℝ) := fun s =>
    addCost_queries s.queries s.steps (hfq s.val)
  have houter : Summable (fun s : CostedOutcome α =>
      (μ s).toReal * pmfExp (addCost s.queries s.steps (f s.val)) (fun z => (z.queries : ℝ))) :=
    (hout.add hμq).congr fun s => by rw [(hinner s).2, mul_add]
  have hb := pmfExp_bind_nonneg μ (fun s => addCost s.queries s.steps (f s.val))
    (h := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (hinner s).1) houter
  refine ⟨hb.1, ?_⟩
  rw [pmfExpQueries_def, costBind_def, hb.2, pmfExp_congr μ (fun s => (hinner s).2),
    pmfExp_add μ hout hμq, ← pmfExpQueries_def, add_comm]

lemma costBind_steps {α β : Type*} (μ : CostedPMF α) (f : α → CostedPMF β)
    (hμt : Summable (fun s => (μ s).toReal * (s.steps : ℝ)))
    (hft : ∀ a, Summable (fun z => (f a z).toReal * (z.steps : ℝ)))
    (hout : Summable (fun s => (μ s).toReal * pmfExpSteps (f s.val))) :
    Summable (fun z => (costBind μ f z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (costBind μ f) =
      pmfExpSteps μ + pmfExp μ (fun s => pmfExpSteps (f s.val)) := by
  have hinner : ∀ s : CostedOutcome α,
      Summable (fun z => (addCost s.queries s.steps (f s.val) z).toReal * (z.steps : ℝ)) ∧
      pmfExp (addCost s.queries s.steps (f s.val)) (fun z => (z.steps : ℝ)) =
        pmfExpSteps (f s.val) + (s.steps : ℝ) := fun s =>
    addCost_steps s.queries s.steps (hft s.val)
  have houter : Summable (fun s : CostedOutcome α =>
      (μ s).toReal * pmfExp (addCost s.queries s.steps (f s.val)) (fun z => (z.steps : ℝ))) :=
    (hout.add hμt).congr fun s => by rw [(hinner s).2, mul_add]
  have hb := pmfExp_bind_nonneg μ (fun s => addCost s.queries s.steps (f s.val))
    (h := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (hinner s).1) houter
  refine ⟨hb.1, ?_⟩
  rw [pmfExpSteps_def, costBind_def, hb.2, pmfExp_congr μ (fun s => (hinner s).2),
    pmfExp_add μ hout hμt, ← pmfExpSteps_def, add_comm]

/-- Independent product of two real-valued `CostedPMF`s
(multiplying values, adding costs + `dt`). -/
@[expose] noncomputable def costMul (dt : ℕ) (μ₁ μ₂ : CostedPMF ℝ) : CostedPMF ℝ :=
  costBind μ₁ fun y₁ => costMap dt (fun y₂ => y₁ * y₂) μ₂

private def costMulStep (dt : ℕ) (x y : CostedOutcome ℝ) : CostedOutcome ℝ :=
  ⟨x.val * y.val, y.queries + x.queries, y.steps + dt + x.steps⟩

private lemma costMul_eq_bind_map (dt : ℕ) (μ₁ μ₂ : CostedPMF ℝ) :
    costMul dt μ₁ μ₂ = μ₁.bind (fun x => μ₂.map (costMulStep dt x)) := by
  rw [costMul, costBind_def]
  congr 1; funext x
  rw [addCost_def, costMap_def, PMF.map_comp]
  rfl

lemma costMul_mean (dt : ℕ) {μ₁ μ₂ : CostedPMF ℝ}
    (h₁ : HasFiniteMoments μ₁) (h₂ : HasFiniteMoments μ₂) :
    pmfMean (costMul dt μ₁ μ₂) = pmfMean μ₁ * pmfMean μ₂ := by
  have hinner_abs : ∀ x : CostedOutcome ℝ,
      Summable (fun y : CostedOutcome ℝ => (μ₂ y).toReal * |x.val * y.val|) := fun x =>
    (h₂.summable_abs.mul_left |x.val|).congr fun y => by rw [abs_mul]; ring
  have hinner_abs_val : ∀ x : CostedOutcome ℝ,
      pmfExp (μ₂.map (costMulStep dt x)) (fun z => |z.val|) =
        |x.val| * pmfExp μ₂ (fun y => |y.val|) := fun x => by
    rw [(pmfExp_map_nonneg μ₂ (costMulStep dt x) (f := fun z => |z.val|)
      (fun _ => abs_nonneg _) (hinner_abs x)).2]
    have hmul : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => |z.val|) ∘ costMulStep dt x) y = |x.val| * |y.val| :=
      fun y => by dsimp only [Function.comp_apply, costMulStep]; exact abs_mul _ _
    rw [pmfExp_congr μ₂ hmul, pmfExp_mul_left]
  have hinner_val : ∀ x : CostedOutcome ℝ,
      pmfExp (μ₂.map (costMulStep dt x)) (fun z => z.val) = x.val * pmfMean μ₂ := fun x => by
    rw [(pmfExp_map_of_abs μ₂ (costMulStep dt x) (f := fun z => z.val) (hinner_abs x)).2]
    have hmul : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => z.val) ∘ costMulStep dt x) y = x.val * y.val :=
      fun _ => rfl
    rw [pmfExp_congr μ₂ hmul, pmfExp_mul_left, ← pmfMean_def]
  have houter : Summable (fun x : CostedOutcome ℝ =>
      (μ₁ x).toReal * pmfExp (μ₂.map (costMulStep dt x)) (fun z => |z.val|)) :=
    (h₁.summable_abs.mul_right (pmfExp μ₂ (fun y => |y.val|))).congr fun x => by
      rw [hinner_abs_val x]; ring
  have hbind := pmfExp_bind_of_abs μ₁ (fun x => μ₂.map (costMulStep dt x))
    (h := fun z => z.val)
    (fun x => (pmfExp_map_of_abs μ₂ (costMulStep dt x) (f := fun z => z.val) (hinner_abs x)).1)
    houter
  rw [pmfMean_def, costMul_eq_bind_map, hbind.2, pmfExp_congr μ₁ hinner_val,
    pmfExp_mul_right, ← pmfMean_def]

lemma costMul_secondMoment (dt : ℕ) {μ₁ μ₂ : CostedPMF ℝ}
    (h₁ : HasFiniteMoments μ₁) (h₂ : HasFiniteMoments μ₂) :
    Summable (fun z => (costMul dt μ₁ μ₂ z).toReal * z.val ^ 2) ∧
    pmfSecondMoment (costMul dt μ₁ μ₂) = pmfSecondMoment μ₁ * pmfSecondMoment μ₂ := by
  have hinner_sq : ∀ x : CostedOutcome ℝ,
      Summable (fun y : CostedOutcome ℝ => (μ₂ y).toReal * (x.val * y.val) ^ 2) := fun x =>
    (h₂.summable_sq.mul_left (x.val ^ 2)).congr fun y => by ring
  have hinner_val : ∀ x : CostedOutcome ℝ,
      pmfExp (μ₂.map (costMulStep dt x)) (fun z => z.val ^ 2) =
        x.val ^ 2 * pmfSecondMoment μ₂ := fun x => by
    rw [(pmfExp_map_nonneg μ₂ (costMulStep dt x) (f := fun z => z.val ^ 2)
      (fun _ => sq_nonneg _) (hinner_sq x)).2]
    have hmul : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => z.val ^ 2) ∘ costMulStep dt x) y = x.val ^ 2 * y.val ^ 2 :=
      fun y => by dsimp only [Function.comp_apply, costMulStep]; ring
    rw [pmfExp_congr μ₂ hmul, pmfExp_mul_left, ← pmfSecondMoment_def]
  have houter : Summable (fun x : CostedOutcome ℝ =>
      (μ₁ x).toReal * pmfExp (μ₂.map (costMulStep dt x)) (fun z => z.val ^ 2)) :=
    (h₁.summable_sq.mul_right (pmfSecondMoment μ₂)).congr fun x => by
      rw [hinner_val x]; ring
  have hbind := pmfExp_bind_nonneg μ₁ (fun x => μ₂.map (costMulStep dt x))
    (h := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    (fun x => (pmfExp_map_nonneg μ₂ (costMulStep dt x) (f := fun z => z.val ^ 2)
      (fun _ => sq_nonneg _) (hinner_sq x)).1)
    houter
  rw [costMul_eq_bind_map]
  refine ⟨hbind.1, ?_⟩
  rw [pmfSecondMoment_def, hbind.2, pmfExp_congr μ₁ hinner_val,
    pmfExp_mul_right, ← pmfSecondMoment_def]

lemma costMul_queries (dt : ℕ) {μ₁ μ₂ : CostedPMF ℝ}
    (h₁ : HasFiniteMoments μ₁) (h₂ : HasFiniteMoments μ₂) :
    Summable (fun z => (costMul dt μ₁ μ₂ z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (costMul dt μ₁ μ₂) = pmfExpQueries μ₁ + pmfExpQueries μ₂ := by
  have hq₂ : ∀ y₁ : ℝ, pmfExpQueries (costMap dt (fun y₂ => y₁ * y₂) μ₂) = pmfExpQueries μ₂ :=
    fun y₁ => (costMap_queries dt (fun y₂ => y₁ * y₂) h₂.summable_queries).2
  have hb := costBind_queries μ₁ (fun y₁ => costMap dt (fun y₂ => y₁ * y₂) μ₂)
    h₁.summable_queries
    (fun y₁ => (costMap_queries dt (fun y₂ => y₁ * y₂) h₂.summable_queries).1)
    (((pmf_toReal_summable μ₁).mul_right (pmfExpQueries μ₂)).congr fun s => by rw [hq₂ s.val])
  refine ⟨hb.1, ?_⟩
  rw [costMul, hb.2, pmfExp_congr μ₁ (fun s => hq₂ s.val), pmfExp_const]

lemma costMul_steps (dt : ℕ) {μ₁ μ₂ : CostedPMF ℝ}
    (h₁ : HasFiniteMoments μ₁) (h₂ : HasFiniteMoments μ₂) :
    Summable (fun z => (costMul dt μ₁ μ₂ z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (costMul dt μ₁ μ₂) = pmfExpSteps μ₁ + pmfExpSteps μ₂ + (dt : ℝ) := by
  have ht₂ : ∀ y₁ : ℝ,
      pmfExpSteps (costMap dt (fun y₂ => y₁ * y₂) μ₂) = pmfExpSteps μ₂ + (dt : ℝ) :=
    fun y₁ => (costMap_steps dt (fun y₂ => y₁ * y₂) h₂.summable_steps).2
  have hb := costBind_steps μ₁ (fun y₁ => costMap dt (fun y₂ => y₁ * y₂) μ₂)
    h₁.summable_steps
    (fun y₁ => (costMap_steps dt (fun y₂ => y₁ * y₂) h₂.summable_steps).1)
    (((pmf_toReal_summable μ₁).mul_right (pmfExpSteps μ₂ + (dt : ℝ))).congr fun s => by
      rw [ht₂ s.val])
  refine ⟨hb.1, ?_⟩
  rw [costMul, hb.2, pmfExp_congr μ₁ (fun s => ht₂ s.val), pmfExp_const, add_assoc]

lemma costMul_moments (dt : ℕ) {μ₁ μ₂ : CostedPMF ℝ}
    (h₁ : HasFiniteMoments μ₁) (h₂ : HasFiniteMoments μ₂) :
    CostedMomentsEq (costMul dt μ₁ μ₂)
      (pmfMean μ₁ * pmfMean μ₂)
      (pmfSecondMoment μ₁ * pmfSecondMoment μ₂)
      (pmfExpQueries μ₁ + pmfExpQueries μ₂)
      (pmfExpSteps μ₁ + pmfExpSteps μ₂ + (dt : ℝ)) :=
  let hsq := costMul_secondMoment dt h₁ h₂
  let hq := costMul_queries dt h₁ h₂
  let ht := costMul_steps dt h₁ h₂
  ⟨⟨hsq.1, hq.1, ht.1⟩, costMul_mean dt h₁ h₂, hsq.2, hq.2, ht.2⟩

/-- Independent product of a list of `CostedPMF ℝ`s. -/
@[expose] noncomputable def costProdList (dt : ℕ) : List (CostedPMF ℝ) → CostedPMF ℝ
  | [] => costPure 1
  | μ :: tl => costMul dt μ (costProdList dt tl)

lemma costPure_moments (a : ℝ) :
    CostedMomentsEq (costPure a) a (a ^ 2) 0 0 :=
  ⟨⟨costPure_summable a _, costPure_summable a _, costPure_summable a _⟩,
    pmfExp_costPure a _, pmfExp_costPure a _, pmfExpQueries_costPure a, pmfExpSteps_costPure a⟩

lemma costProdList_moments (dt : ℕ) (L : List (CostedPMF ℝ))
    (hL : ∀ μ ∈ L, HasFiniteMoments μ) :
    CostedMomentsEq (costProdList dt L)
      (L.map pmfMean).prod
      (L.map pmfSecondMoment).prod
      (L.map pmfExpQueries).sum
      ((L.map pmfExpSteps).sum + (L.length : ℝ) * (dt : ℝ)) := by
  induction L with
  | nil =>
    have hp := costPure_moments 1
    refine ⟨hp.finite, ?_, ?_, ?_, ?_⟩
    · simp only [costProdList, List.map_nil, List.prod_nil, hp.mean]
    · simp only [costProdList, List.map_nil, List.prod_nil, hp.secondMoment, one_pow]
    · simp only [costProdList, List.map_nil, List.sum_nil, hp.expQueries]
    · simp only [costProdList, List.map_nil, List.sum_nil, List.length_nil, hp.expSteps,
        Nat.cast_zero, zero_mul, add_zero]
  | cons μ tl ih =>
    have hμ := hL μ List.mem_cons_self
    have htl := ih (fun ν hν => hL ν (List.mem_cons_of_mem μ hν))
    have hm := costMul_moments dt hμ htl.finite
    refine ⟨hm.finite, ?_, ?_, ?_, ?_⟩
    · simp only [costProdList, List.map_cons, List.prod_cons, hm.mean, htl.mean]
    · simp only [costProdList, List.map_cons, List.prod_cons, hm.secondMoment, htl.secondMoment]
    · simp only [costProdList, List.map_cons, List.sum_cons, hm.expQueries, htl.expQueries]
    · simp only [costProdList, List.map_cons, List.sum_cons, List.length_cons, hm.expSteps,
        htl.expSteps]
      push_cast; ring

end TowerAndProducts

/-! ### 5. Independent Sum and Batch Average (for Theorem 1.3) -/

section IidAverages

/-- Sum of `L` i.i.d. draws from `μ : CostedPMF ℝ`. -/
@[expose] noncomputable def costIidSum (μ : CostedPMF ℝ) : ℕ → CostedPMF ℝ
  | 0 => costPure 0
  | L + 1 =>
    costBind (costIidSum μ L) fun s =>
      costMap 1 (fun y => s + y) μ

/-- Average `L⁻¹ ∑_{j=1}^L Y_j` of `L` i.i.d. draws from `μ` (guarded by `L ≥ 1`). -/
@[expose] noncomputable def costIidAvg (μ : CostedPMF ℝ) (L : ℕ) : CostedPMF ℝ :=
  costMap 1 (fun s => s / (L : ℝ)) (costIidSum μ L)

/-- Moment, variance-reduction, and expected-cost identities for `costIidAvg μ L`. -/
structure CostedAvgMoments (μ : CostedPMF ℝ) (L : ℕ) : Prop where
  /-- Finite second moment and finite expected costs of the batch average. -/
  finite : HasFiniteMoments (costIidAvg μ L)
  /-- Unbiasedness: `E[Ȳ_L] = E[Y]`. -/
  mean : pmfMean (costIidAvg μ L) = pmfMean μ
  /-- Variance reduction by factor `1 / L`. -/
  variance : pmfSecondMoment (costIidAvg μ L) - (pmfMean μ) ^ 2 =
    (pmfSecondMoment μ - (pmfMean μ) ^ 2) / (L : ℝ)
  /-- Expected oracle queries scale linearly in `L`. -/
  expQueries : pmfExpQueries (costIidAvg μ L) = (L : ℝ) * pmfExpQueries μ
  /-- Expected time steps: `L` draws plus `L` additions and `1` final division. -/
  expSteps : pmfExpSteps (costIidAvg μ L) = (L : ℝ) * (pmfExpSteps μ + 1) + 1

private def costAddStep (s y : CostedOutcome ℝ) : CostedOutcome ℝ :=
  ⟨s.val + y.val, y.queries + s.queries, y.steps + 1 + s.steps⟩

private lemma costIidSum_succ_eq_bind_map (μ : CostedPMF ℝ) (k : ℕ) :
    costIidSum μ (k + 1) = (costIidSum μ k).bind (fun s => μ.map (costAddStep s)) := by
  rw [costIidSum, costBind_def]
  congr 1; funext s
  rw [addCost_def, costMap_def, PMF.map_comp]
  rfl

private lemma costIidSum_succ_mean {μ : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ) (hfk : HasFiniteMoments (costIidSum μ k)) :
    pmfMean (costIidSum μ (k + 1)) = pmfMean (costIidSum μ k) + pmfMean μ := by
  let ν := costIidSum μ k
  have habs_in : ∀ s : CostedOutcome ℝ,
      Summable (fun y : CostedOutcome ℝ => (μ y).toReal * |s.val + y.val|) := fun s =>
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun y => by have := abs_add_le s.val y.val; nlinarith [pmf_toReal_nonneg μ y])
      (((pmf_toReal_summable μ).mul_right |s.val|).add hfin.summable_abs)
  have habs_le : ∀ s : CostedOutcome ℝ,
      pmfExp (μ.map (costAddStep s)) (fun z => |z.val|) ≤
        |s.val| + pmfExp μ (fun y => |y.val|) := fun s => by
    rw [(pmfExp_map_nonneg μ (costAddStep s) (f := fun z => |z.val|)
      (fun _ => abs_nonneg _) (habs_in s)).2]
    have hsum := ((pmf_toReal_summable μ).mul_right |s.val|).add hfin.summable_abs
    calc pmfExp μ (fun y => |s.val + y.val|)
        ≤ pmfExp μ (fun y => |s.val| + |y.val|) :=
          pmfExp_mono μ (habs_in s) (hsum.congr fun y => (mul_add _ _ _).symm)
            fun y => abs_add_le s.val y.val
      _ = |s.val| + pmfExp μ (fun y => |y.val|) := by
          rw [pmfExp_add μ ((pmf_toReal_summable μ).mul_right _) hfin.summable_abs, pmfExp_const]
  have houter : Summable (fun s : CostedOutcome ℝ =>
      (ν s).toReal * pmfExp (μ.map (costAddStep s)) (fun z => |z.val|)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (pmf_toReal_nonneg ν s) (pmfExp_nonneg _ fun _ => abs_nonneg _))
      (fun s => by nlinarith [habs_le s, pmf_toReal_nonneg ν s])
      (hfk.summable_abs.add ((pmf_toReal_summable ν).mul_right (pmfExp μ (fun y => |y.val|))))
  have hval := pmfExp_bind_of_abs ν (fun s => μ.map (costAddStep s)) (h := fun z => z.val)
    (fun s => (pmfExp_map_of_abs μ (costAddStep s) (f := fun z => z.val) (habs_in s)).1)
    houter
  have hv : ∀ s : CostedOutcome ℝ,
      pmfExp (μ.map (costAddStep s)) (fun z => z.val) = s.val + pmfMean μ := fun s => by
    rw [(pmfExp_map_of_abs μ (costAddStep s) (f := fun z => z.val) (habs_in s)).2]
    have hadd : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => z.val) ∘ costAddStep s) y = s.val + y.val := fun _ => rfl
    rw [pmfExp_congr μ hadd, pmfExp_add μ ((pmf_toReal_summable μ).mul_right _) hfin.summable_val,
      pmfExp_const, ← pmfMean_def]
  rw [pmfMean_def, costIidSum_succ_eq_bind_map, hval.2, pmfExp_congr ν hv,
    pmfExp_add ν hfk.summable_val ((pmf_toReal_summable ν).mul_right _),
    pmfExp_const, ← pmfMean_def]

private lemma costIidSum_succ_secondMoment {μ : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ) (hfk : HasFiniteMoments (costIidSum μ k)) :
    Summable (fun z => (costIidSum μ (k + 1) z).toReal * z.val ^ 2) ∧
    pmfSecondMoment (costIidSum μ (k + 1)) =
      pmfSecondMoment (costIidSum μ k) + 2 * pmfMean (costIidSum μ k) * pmfMean μ +
        pmfSecondMoment μ := by
  let ν := costIidSum μ k
  have hsq_in : ∀ s : CostedOutcome ℝ,
      Summable (fun y : CostedOutcome ℝ => (μ y).toReal * (s.val + y.val) ^ 2) := fun s =>
    ((((pmf_toReal_summable μ).mul_right (s.val ^ 2)).add
      (hfin.summable_val.mul_left (2 * s.val))).add hfin.summable_sq).congr fun y => by ring
  have hsq_val : ∀ s : CostedOutcome ℝ,
      pmfExp (μ.map (costAddStep s)) (fun z => z.val ^ 2) =
        s.val ^ 2 + 2 * s.val * pmfMean μ + pmfSecondMoment μ := fun s => by
    rw [(pmfExp_map_nonneg μ (costAddStep s) (f := fun z => z.val ^ 2)
      (fun _ => sq_nonneg _) (hsq_in s)).2]
    have h2s : Summable (fun y : CostedOutcome ℝ => (μ y).toReal * ((2 * s.val) * y.val)) :=
      (hfin.summable_val.mul_left (2 * s.val)).congr fun y => by ring
    have h12 : Summable (fun y : CostedOutcome ℝ =>
        (μ y).toReal * (s.val ^ 2 + (2 * s.val) * y.val)) :=
      (((pmf_toReal_summable μ).mul_right _).add h2s).congr fun y => (mul_add _ _ _).symm
    have hexp : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => z.val ^ 2) ∘ costAddStep s) y =
          s.val ^ 2 + (2 * s.val) * y.val + y.val ^ 2 :=
      fun y => by dsimp only [Function.comp_apply, costAddStep]; ring
    rw [pmfExp_congr μ hexp, pmfExp_add μ h12 hfin.summable_sq,
      pmfExp_add μ ((pmf_toReal_summable μ).mul_right _) h2s,
      pmfExp_const, pmfExp_mul_left, ← pmfMean_def, ← pmfSecondMoment_def]
  have h2m : Summable (fun s : CostedOutcome ℝ => (ν s).toReal * (s.val * (2 * pmfMean μ))) :=
    (hfk.summable_val.mul_right (2 * pmfMean μ)).congr fun s => by ring
  have h12_out : Summable (fun s : CostedOutcome ℝ =>
      (ν s).toReal * (s.val ^ 2 + s.val * (2 * pmfMean μ))) :=
    (hfk.summable_sq.add h2m).congr fun s => (mul_add _ _ _).symm
  have houter : Summable (fun s : CostedOutcome ℝ =>
      (ν s).toReal * pmfExp (μ.map (costAddStep s)) (fun z => z.val ^ 2)) :=
    (h12_out.add ((pmf_toReal_summable ν).mul_right (pmfSecondMoment μ))).congr fun s => by
      rw [hsq_val s]; ring
  have hsq := pmfExp_bind_nonneg ν (fun s => μ.map (costAddStep s))
    (h := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    (fun s => (pmfExp_map_nonneg μ (costAddStep s) (f := fun z => z.val ^ 2)
      (fun _ => sq_nonneg _) (hsq_in s)).1)
    houter
  rw [costIidSum_succ_eq_bind_map]
  refine ⟨hsq.1, ?_⟩
  have houter_eq : ∀ s : CostedOutcome ℝ,
      pmfExp (μ.map (costAddStep s)) (fun z => z.val ^ 2) =
        s.val ^ 2 + s.val * (2 * pmfMean μ) + pmfSecondMoment μ :=
    fun s => by rw [hsq_val s]; ring
  rw [pmfSecondMoment_def, hsq.2, pmfExp_congr ν houter_eq,
    pmfExp_add ν h12_out ((pmf_toReal_summable ν).mul_right (pmfSecondMoment μ)),
    pmfExp_add ν hfk.summable_sq h2m, pmfExp_mul_right, pmfExp_const,
    ← pmfSecondMoment_def, ← pmfMean_def]
  ring

/-- Moment and cost identities for the `n`-fold i.i.d. sum `costIidSum μ n`. -/
theorem costIidSum_moments (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ) (n : ℕ) :
    CostedMomentsEq (costIidSum μ n)
      ((n : ℝ) * pmfMean μ)
      ((n : ℝ) * pmfSecondMoment μ + ((n : ℝ) * ((n : ℝ) - 1)) * (pmfMean μ) ^ 2)
      ((n : ℝ) * pmfExpQueries μ)
      ((n : ℝ) * (pmfExpSteps μ + 1)) := by
  induction n with
  | zero =>
    have hp := costPure_moments 0
    refine ⟨hp.finite, ?_, ?_, ?_, ?_⟩
    · simp only [costIidSum, hp.mean, Nat.cast_zero, zero_mul]
    · simp only [costIidSum, hp.secondMoment, Nat.cast_zero, zero_mul, zero_add, sq, mul_zero]
    · simp only [costIidSum, hp.expQueries, Nat.cast_zero, zero_mul]
    · simp only [costIidSum, hp.expSteps, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hsq := costIidSum_succ_secondMoment hfin ih.finite
    have hmean := costIidSum_succ_mean hfin ih.finite
    have hqμ : ∀ s : ℝ, pmfExpQueries (costMap 1 (fun y => s + y) μ) = pmfExpQueries μ :=
      fun s => (costMap_queries 1 (fun y => s + y) hfin.summable_queries).2
    have hq := costBind_queries (costIidSum μ k) (fun s => costMap 1 (fun y => s + y) μ)
      ih.finite.summable_queries
      (fun s => (costMap_queries 1 (fun y => s + y) hfin.summable_queries).1)
      (((pmf_toReal_summable _).mul_right (pmfExpQueries μ)).congr fun s => by rw [hqμ s.val])
    have htμ : ∀ s : ℝ, pmfExpSteps (costMap 1 (fun y => s + y) μ) = pmfExpSteps μ + 1 :=
      fun s => by
        simpa only [Nat.cast_one] using (costMap_steps 1 (fun y => s + y) hfin.summable_steps).2
    have ht := costBind_steps (costIidSum μ k) (fun s => costMap 1 (fun y => s + y) μ)
      ih.finite.summable_steps
      (fun s => (costMap_steps 1 (fun y => s + y) hfin.summable_steps).1)
      (((pmf_toReal_summable _).mul_right (pmfExpSteps μ + 1)).congr fun s => by rw [htμ s.val])
    refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [hmean, ih.mean]; push_cast; ring
    · rw [hsq.2, ih.secondMoment, ih.mean]; push_cast; ring
    · rw [costIidSum, hq.2, pmfExp_congr (costIidSum μ k) (fun s => hqμ s.val), pmfExp_const,
        ih.expQueries]
      push_cast; ring
    · rw [costIidSum, ht.2, pmfExp_congr (costIidSum μ k) (fun s => htμ s.val), pmfExp_const,
        ih.expSteps]
      push_cast; ring

/-- Variance and cost identities for `costIidAvg μ L` (`L ≥ 1`). -/
theorem costIidAvg_moments (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ)
    {L : ℕ} (hL : 1 ≤ L) : CostedAvgMoments μ L := by
  have hs := costIidSum_moments μ hfin L
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let avgMap (s : CostedOutcome ℝ) : CostedOutcome ℝ := ⟨s.val / (L : ℝ), s.queries, s.steps + 1⟩
  have havg : costIidAvg μ L = (costIidSum μ L).map avgMap := rfl
  have hsq := pmfExp_map_nonneg (costIidSum μ L) avgMap
    (f := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    ((hs.finite.summable_sq.mul_left (((L : ℝ) ^ 2)⁻¹)).congr fun x => by ring)
  have hval := pmfExp_map_of_abs (costIidSum μ L) avgMap (f := fun z => z.val)
    ((hs.finite.summable_abs.mul_left ((L : ℝ)⁻¹)).congr fun x => by
      rw [abs_div, abs_of_pos hLpos]; ring)
  have hq := costMap_queries 1 (fun s => s / (L : ℝ)) hs.finite.summable_queries
  have ht := costMap_steps 1 (fun s => s / (L : ℝ)) hs.finite.summable_steps
  refine ⟨⟨havg ▸ hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
  · have hdiv : ∀ x : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => z.val) ∘ avgMap) x = x.val * (L : ℝ)⁻¹ :=
      fun x => by dsimp only [Function.comp_apply, avgMap]; exact div_eq_mul_inv _ _
    rw [pmfMean_def, havg, hval.2, pmfExp_congr (costIidSum μ L) hdiv,
      pmfExp_mul_right, ← pmfMean_def, hs.mean]
    field_simp [hLne]
  · have hdiv2 : ∀ x : CostedOutcome ℝ,
        ((fun z : CostedOutcome ℝ => z.val ^ 2) ∘ avgMap) x = x.val ^ 2 * ((L : ℝ) ^ 2)⁻¹ :=
      fun x => by dsimp only [Function.comp_apply, avgMap]; ring
    rw [pmfSecondMoment_def, havg, hsq.2, pmfExp_congr (costIidSum μ L) hdiv2,
      pmfExp_mul_right, ← pmfSecondMoment_def, hs.secondMoment]
    field_simp [hLne]; ring
  · rw [costIidAvg, hq.2, hs.expQueries]
  · rw [costIidAvg, ht.2, hs.expSteps, Nat.cast_one]

end IidAverages

end Papers.arxiv_2608_08616
