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

public import Papers.arxiv_2608_08616.TreeWeights

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Section 6.2 (Core): Countable Loop Combinator and Local Coordinate-Patching Transports

This module provides the core Markov-chain and coordinate-patching infrastructure for
**Algorithm 4** (`Update`, **Lemma 6.2** `lem:samp-insert-erase-completed`) and
**Theorem 1.4** (`thm:fpaus-sampling-LLL`) of Hongyang Liu, Chunyang Wang, Yitong Yin,
Yiyao Zhang, and Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Countable loop combinator (`iterLoopPMF`)**: turns any costed one-pass step kernel
   `step : α → CostedPMF (α ⊕ α)` and initial law `μ₀ : PMF α` with vanishing continuation
   mass into a genuine `CostedPMF α`, proving exact output marginal `∑' j, loopRetLaw j y`
   (`iterLoopPMF_marginal`) and Wald's upper bound (`iterLoopPMF_exp_cost_le`).
2. **Coordinate-patching transports (`patchAssign`, `localUnifRedrawPMF`, `localCondDrawPMF`)**:
   proves exact reverse transport `ν_T → μ_{𝒟_0^T}` (`LocalUnifRedrawSpec`,
   `localUnifRedrawPMF_spec`) and forward transport `μ_{𝒟_0^T} → ν_T` (`LocalCondDrawSpec`,
   `localCondDrawPMF_spec`) via the scope-swapping involution `patchSwap` and reusable event
   dependency lemmas (`dependsOnlyOn_treeEvent`, `dependsOnlyOn_solSet_nbrTwoBase_compl`).
   **Modeling disclosure:** `localCondDrawPMF` does **not** simulate the local rejection-sampling
   loop of Algorithm 4 (Lines 11–12) on a constraint oracle. Instead, whenever `ℰ_T` is nonempty,
   it independently couples the exact closed-form conditional uniform distribution on `ℰ_T`
   (patched onto `vbl(T ∪ free^(1)(T))`) with a two-point cost surrogate (built via `bernoulliPMF`
   on `{⌊q_exp⌋, ⌊q_exp⌋ + 1}`) whose mean matches the expected rejection-sampling oracle call
   count `q_exp = (∑_{c ∈ T} p_c⁻¹ + |free^(1)(T)|) * (∏_{c ∈ T} p_c) / ℙ[ℰ_T]` (the product of
   the per-attempt cost and the expected rejection-sampling trial count
   `1 / (1 - p_reject) = (∏_{c ∈ T} p_c) / ℙ[ℰ_T]`), charging `(maxWidth + 1) * q + 1` steps.
-/

public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2608_08616

private lemma ennreal_tsum_sum {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    ∑' i, f i = (∑' a, f (.inl a)) + (∑' b, f (.inr b)) :=
  CompleteLattice.summable.tsum_sum CompleteLattice.summable

private lemma ennreal_tsum_option {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq f, ennreal_tsum_sum,
    tsum_eq_single PUnit.unit (by rintro ⟨⟩ h; exact (h rfl).elim), add_comm]
  rfl

private def costedOutcomeEquiv (α : Type*) : CostedOutcome α ≃ α × ℕ × ℕ where
  toFun s := (s.val, s.queries, s.steps)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma ennreal_tsum_costedOutcome {α : Type*} (f : CostedOutcome α → ℝ≥0∞) :
    ∑' s : CostedOutcome α, f s = ∑' a : α, ∑' p : ℕ × ℕ, f ⟨a, p.1, p.2⟩ := by
  rw [← (costedOutcomeEquiv α).symm.tsum_eq f, tsum_prod']
  rfl

/-! ### 1. Countable Loop Combinator (`iterLoopPMF`) -/

section IterLoop

/-- Iterate a cost-tracked step kernel `step : α → CostedPMF (α ⊕ α)` for `j` passes:
`none` means already returned before pass `j`; `some ⟨x, q, t⟩` means continuing at pass `j`
in state `x` with accumulated oracle queries `q` and time steps `t`. -/
@[expose] noncomputable def loopContPMF {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) : ℕ → PMF (Option (CostedOutcome α))
  | 0 => μ₀.map fun x => some ⟨x, 0, 0⟩
  | j + 1 =>
    (loopContPMF step μ₀ j).bind fun st =>
      match st with
      | none => PMF.pure none
      | some s =>
        (step s.val).map fun w =>
          match w.val with
          | Sum.inl _ => none
          | Sum.inr x' => some ⟨x', s.queries + w.queries, s.steps + w.steps⟩

open scoped Classical in
/-- Sub-probability weight of returning `z : CostedOutcome α` at exact pass `j`. -/
@[expose] noncomputable def loopRetWeight {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) (z : CostedOutcome α) : ℝ≥0∞ :=
  ∑' st : Option (CostedOutcome α),
    loopContPMF step μ₀ j st *
      match st with
      | none => 0
      | some s =>
        ∑' w : CostedOutcome (α ⊕ α),
          step s.val w *
            match w.val with
            | Sum.inl y =>
              if CostedOutcome.mk y (s.queries + w.queries) (s.steps + w.steps) = z then 1 else 0
            | Sum.inr _ => 0

/-- State marginal of continuing paths at pass `j`. -/
@[expose] noncomputable def loopContLaw {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) (x : α) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, loopContPMF step μ₀ j (some ⟨x, p.1, p.2⟩)

/-- State marginal of paths returning at pass `j`. -/
@[expose] noncomputable def loopRetLaw {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) (y : α) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, loopRetWeight step μ₀ j ⟨y, p.1, p.2⟩

/-- Total mass still continuing at pass `j`. -/
@[expose] noncomputable def loopContMass {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) : ℝ≥0∞ :=
  ∑' s : CostedOutcome α, loopContPMF step μ₀ j (some s)

/-- Returning probability `P(step x = inl y)` in `ℝ≥0∞`. -/
@[expose] noncomputable def stepRetProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x y : α) :
    ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, step x ⟨Sum.inl y, p.1, p.2⟩

/-- Continuing probability `P(step x = inr x')` in `ℝ≥0∞`. -/
@[expose] noncomputable def stepContProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x x' : α) :
    ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, step x ⟨Sum.inr x', p.1, p.2⟩

lemma loopContMass_eq_tsum_law {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) :
    loopContMass step μ₀ j = ∑' x : α, loopContLaw step μ₀ j x := by
  unfold loopContMass loopContLaw
  exact ennreal_tsum_costedOutcome _

lemma loopContLaw_zero {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (x : α) :
    loopContLaw step μ₀ 0 x = μ₀ x := by
  unfold loopContLaw loopContPMF
  rw [tsum_eq_single (0, 0)]
  · rw [PMF.map_apply, tsum_eq_single x]
    · simp only [↓reduceIte]
    · intro a ha
      have hne : ¬(some (CostedOutcome.mk x 0 0) = some (CostedOutcome.mk a 0 0)) := fun h => by
        injection h with h1; injection h1 with h2
        exact ha h2.symm
      simp only [hne, ↓reduceIte]
  · rintro ⟨q, t⟩ hne
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro a
    have hne' : ¬(some (CostedOutcome.mk x q t) = some (CostedOutcome.mk a 0 0)) := fun h => by
      injection h with h1; injection h1 with _ hq ht
      exact hne (Prod.ext hq ht)
    simp only [hne', ↓reduceIte]

lemma loopContMass_zero {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) :
    loopContMass step μ₀ 0 = 1 := by
  rw [loopContMass_eq_tsum_law]
  simp_rw [loopContLaw_zero]
  exact μ₀.tsum_coe

open scoped Classical in
private lemma loopContLaw_succ_inner {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (x x' : α) (pq : ℕ × ℕ) (w : CostedOutcome (α ⊕ α)) :
    (∑' p : ℕ × ℕ,
      if (match w.val with
          | Sum.inl _ => none
          | Sum.inr y => some (CostedOutcome.mk y (pq.1 + w.queries) (pq.2 + w.steps))) =
          some (CostedOutcome.mk x' p.1 p.2) then step x w else 0) =
    match w.val with
    | Sum.inl _ => 0
    | Sum.inr y => if y = x' then step x w else 0 := by
  rcases w with ⟨res, dq, dt⟩
  cases res with
  | inl _ => simp only [reduceCtorEq, ↓reduceIte, tsum_zero]
  | inr y =>
    by_cases hy : y = x'
    · subst hy
      simp only [↓reduceIte]
      rw [tsum_eq_single (pq.1 + dq, pq.2 + dt)]
      · simp only [↓reduceIte]
      · rintro ⟨a, b⟩ hne
        have hne' : ¬(some (CostedOutcome.mk y (pq.1 + dq) (pq.2 + dt)) =
            some (CostedOutcome.mk y a b)) := fun h => by
          injection h with h1; injection h1 with _ hq ht
          exact hne (Prod.ext hq.symm ht.symm)
        simp only [hne', ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      rintro ⟨a, b⟩
      have hne' : ¬(some (CostedOutcome.mk y (pq.1 + dq) (pq.2 + dt)) =
          some (CostedOutcome.mk x' a b)) := fun h => by
        injection h with h1; injection h1 with h2
        exact hy h2
      simp only [hne', ↓reduceIte]

lemma loopContLaw_succ {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) (x' : α) :
    loopContLaw step μ₀ (j + 1) x' =
      ∑' x : α, loopContLaw step μ₀ j x * stepContProb step x x' := by
  classical
  unfold loopContLaw
  have hexpand : ∀ p : ℕ × ℕ,
      loopContPMF step μ₀ (j + 1) (some ⟨x', p.1, p.2⟩) =
      ∑' x : α, ∑' pq : ℕ × ℕ, loopContPMF step μ₀ j (some ⟨x, pq.1, pq.2⟩) *
        ∑' w : CostedOutcome (α ⊕ α),
          if (match w.val with
              | Sum.inl _ => none
              | Sum.inr y => some (CostedOutcome.mk y (pq.1 + w.queries) (pq.2 + w.steps))) =
              some ⟨x', p.1, p.2⟩ then step x w else 0 := fun p => by
    simp only [loopContPMF, PMF.bind_apply]
    rw [ennreal_tsum_option]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
    rw [ennreal_tsum_costedOutcome]
    refine tsum_congr fun x => tsum_congr fun pq => ?_
    congr 1
    rw [PMF.map_apply]
    refine tsum_congr fun w => ?_
    simp only [eq_comm]
  simp_rw [hexpand]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun pq => ?_
  congr 1
  rw [tsum_comm]
  simp_rw [loopContLaw_succ_inner]
  rw [ennreal_tsum_costedOutcome, ennreal_tsum_sum]
  simp only [tsum_zero, zero_add]
  rw [tsum_eq_single x']
  · simp only [↓reduceIte, stepContProb]
  · intro y hy; simp only [hy, ↓reduceIte, tsum_zero]

open scoped Classical in
private lemma loopRetLaw_eq_inner {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (x y : α) (pq : ℕ × ℕ) (w : CostedOutcome (α ⊕ α)) :
    (∑' p : ℕ × ℕ, step x w *
      match w.val with
      | Sum.inl y' =>
        if CostedOutcome.mk y' (pq.1 + w.queries) (pq.2 + w.steps) = ⟨y, p.1, p.2⟩ then 1 else 0
      | Sum.inr _ => 0) =
    match w.val with
    | Sum.inl y' => if y' = y then step x w else 0
    | Sum.inr _ => 0 := by
  rcases w with ⟨res, dq, dt⟩
  cases res with
  | inr _ => simp only [mul_zero, tsum_zero]
  | inl y' =>
    by_cases hy : y' = y
    · subst hy
      simp only [↓reduceIte]
      rw [tsum_eq_single (pq.1 + dq, pq.2 + dt)]
      · simp only [↓reduceIte, mul_one]
      · rintro ⟨a, b⟩ hne
        have hne' : ¬(CostedOutcome.mk y' (pq.1 + dq) (pq.2 + dt) = ⟨y', a, b⟩) := fun h => by
          injection h with _ hq ht
          exact hne (Prod.ext hq.symm ht.symm)
        simp only [hne', ↓reduceIte, mul_zero]
    · simp only [hy, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      rintro ⟨a, b⟩
      have hne' : ¬(CostedOutcome.mk y' (pq.1 + dq) (pq.2 + dt) = ⟨y, a, b⟩) := fun h => by
        injection h with h1
        exact hy h1
      simp only [hne', ↓reduceIte, mul_zero]

lemma loopRetLaw_eq {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) (y : α) :
    loopRetLaw step μ₀ j y =
      ∑' x : α, loopContLaw step μ₀ j x * stepRetProb step x y := by
  classical
  unfold loopRetLaw loopRetWeight loopContLaw
  have hexpand : ∀ p : ℕ × ℕ,
      ∑' st : Option (CostedOutcome α), loopContPMF step μ₀ j st *
        (match st with
        | none => 0
        | some s =>
          ∑' w : CostedOutcome (α ⊕ α), step s.val w *
            match w.val with
            | Sum.inl y' =>
              if CostedOutcome.mk y' (s.queries + w.queries) (s.steps + w.steps) =
                ⟨y, p.1, p.2⟩ then 1 else 0
            | Sum.inr _ => 0) =
      ∑' x : α, ∑' pq : ℕ × ℕ, loopContPMF step μ₀ j (some ⟨x, pq.1, pq.2⟩) *
        ∑' w : CostedOutcome (α ⊕ α), step x w *
          match w.val with
          | Sum.inl y' =>
            if CostedOutcome.mk y' (pq.1 + w.queries) (pq.2 + w.steps) =
              ⟨y, p.1, p.2⟩ then 1 else 0
          | Sum.inr _ => 0 := fun p => by
    rw [ennreal_tsum_option, mul_zero, zero_add, ennreal_tsum_costedOutcome]
  simp_rw [hexpand]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun pq => ?_
  congr 1
  rw [tsum_comm]
  simp_rw [loopRetLaw_eq_inner]
  rw [ennreal_tsum_costedOutcome, ennreal_tsum_sum]
  simp only [tsum_zero, add_zero]
  rw [tsum_eq_single y]
  · simp only [↓reduceIte, stepRetProb]
  · intro y' hy'; simp only [hy', ↓reduceIte, tsum_zero]

private lemma loopRetWeight_tsum_cost {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (c : ℕ × ℕ → ℝ≥0∞) (j : ℕ) :
    ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z * c (z.queries, z.steps) =
      ∑' s : CostedOutcome α, loopContPMF step μ₀ j (some s) *
        ∑' w : CostedOutcome (α ⊕ α),
          step s.val w * match w.val with
            | Sum.inl _ => c (s.queries + w.queries, s.steps + w.steps)
            | Sum.inr _ => 0 := by
  classical
  unfold loopRetWeight
  simp_rw [ennreal_tsum_option, mul_zero, zero_add, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun s => ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun w => ?_
  rcases w with ⟨res, dq, dt⟩
  cases res with
  | inr _ => simp only [mul_zero, zero_mul, tsum_zero]
  | inl y =>
    rw [tsum_eq_single ⟨y, s.queries + dq, s.steps + dt⟩]
    · simp only [↓reduceIte, mul_one]
    · intro z hz; simp only [Ne.symm hz, ↓reduceIte, zero_mul, mul_zero]

private lemma loopContPMF_succ_tsum_cost {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (c : ℕ × ℕ → ℝ≥0∞) (j : ℕ) :
    ∑' s : CostedOutcome α, loopContPMF step μ₀ (j + 1) (some s) * c (s.queries, s.steps) =
      ∑' s : CostedOutcome α, loopContPMF step μ₀ j (some s) *
        ∑' w : CostedOutcome (α ⊕ α),
          step s.val w * match w.val with
            | Sum.inl _ => 0
            | Sum.inr _ => c (s.queries + w.queries, s.steps + w.steps) := by
  classical
  have hstep : ∀ z : CostedOutcome α,
      loopContPMF step μ₀ (j + 1) (some z) * c (z.queries, z.steps) =
      ∑' s : CostedOutcome α, loopContPMF step μ₀ j (some s) *
        ∑' w : CostedOutcome (α ⊕ α),
          step s.val w *
            match w.val with
            | Sum.inl _ => 0
            | Sum.inr y =>
              if CostedOutcome.mk y (s.queries + w.queries) (s.steps + w.steps) = z then
                c (z.queries, z.steps)
              else 0 := fun z => by
    simp only [loopContPMF, PMF.bind_apply]
    rw [ennreal_tsum_option]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun s => ?_
    rw [mul_assoc]; congr 1
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ⟨res, dq, dt⟩ => ?_
    cases res with
    | inl _ => simp only [reduceCtorEq, ↓reduceIte, zero_mul, mul_zero]
    | inr y =>
      by_cases h : CostedOutcome.mk y (s.queries + dq) (s.steps + dt) = z
      · simp only [h, ↓reduceIte]
      · have h' : ¬(some z = some (CostedOutcome.mk y (s.queries + dq) (s.steps + dt))) :=
          fun he => h (Option.some.inj he).symm
        simp only [h, h', ↓reduceIte, zero_mul, mul_zero]
  simp_rw [hstep]
  rw [tsum_comm]
  refine tsum_congr fun s => ?_
  rw [ENNReal.tsum_mul_left]; congr 1
  rw [tsum_comm]
  refine tsum_congr fun ⟨res, dq, dt⟩ => ?_
  cases res with
  | inl _ => simp only [mul_zero, tsum_zero]
  | inr y =>
    rw [tsum_eq_single ⟨y, s.queries + dq, s.steps + dt⟩]
    · simp only [↓reduceIte]
    · intro z hz; simp only [Ne.symm hz, ↓reduceIte, mul_zero]

/-- Exact per-pass conservation of probability mass and additive cost in `ℝ≥0∞`. -/
lemma loop_cost_conservation {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (c : ℕ × ℕ → ℝ≥0∞)
    (hc_add : ∀ p₁ p₂, c (p₁.1 + p₂.1, p₁.2 + p₂.2) = c p₁ + c p₂) (j : ℕ) :
    (∑' z : CostedOutcome α, loopRetWeight step μ₀ j z * c (z.queries, z.steps)) +
      (∑' s : CostedOutcome α, loopContPMF step μ₀ (j + 1) (some s) * c (s.queries, s.steps)) =
    (∑' s : CostedOutcome α, loopContPMF step μ₀ j (some s) * c (s.queries, s.steps)) +
      ∑' x : α, loopContLaw step μ₀ j x *
        ∑' w : CostedOutcome (α ⊕ α), step x w * c (w.queries, w.steps) := by
  rw [loopRetWeight_tsum_cost, loopContPMF_succ_tsum_cost, ← tsum_add]
  have hcomb : ∀ s : CostedOutcome α,
      loopContPMF step μ₀ j (some s) *
        (∑' w : CostedOutcome (α ⊕ α), step s.val w *
          match w.val with
          | Sum.inl _ => c (s.queries + w.queries, s.steps + w.steps)
          | Sum.inr _ => 0) +
      loopContPMF step μ₀ j (some s) *
        (∑' w : CostedOutcome (α ⊕ α), step s.val w *
          match w.val with
          | Sum.inl _ => 0
          | Sum.inr _ => c (s.queries + w.queries, s.steps + w.steps)) =
      loopContPMF step μ₀ j (some s) * c (s.queries, s.steps) +
      loopContPMF step μ₀ j (some s) *
        ∑' w : CostedOutcome (α ⊕ α), step s.val w * c (w.queries, w.steps) := fun s => by
    rw [← mul_add, ← tsum_add]
    have hinner : ∀ w : CostedOutcome (α ⊕ α),
        step s.val w * (match w.val with
          | Sum.inl _ => c (s.queries + w.queries, s.steps + w.steps)
          | Sum.inr _ => 0) +
        step s.val w * (match w.val with
          | Sum.inl _ => 0
          | Sum.inr _ => c (s.queries + w.queries, s.steps + w.steps)) =
        step s.val w * c (s.queries, s.steps) +
          step s.val w * c (w.queries, w.steps) := fun w => by
      cases w.val with
      | inl _ =>
        simp only [mul_zero, add_zero, hc_add (s.queries, s.steps) (w.queries, w.steps), mul_add]
      | inr _ =>
        simp only [mul_zero, zero_add, hc_add (s.queries, s.steps) (w.queries, w.steps), mul_add]
    simp_rw [hinner]
    rw [tsum_add, ENNReal.tsum_mul_right, (step s.val).tsum_coe, one_mul, mul_add]
  simp_rw [hcomb]
  rw [tsum_add]
  congr 1
  rw [ennreal_tsum_costedOutcome]
  refine tsum_congr fun x => ?_
  dsimp only
  rw [ENNReal.tsum_mul_right]
  rfl

lemma loop_mass_conservation {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) :
    (∑' z : CostedOutcome α, loopRetWeight step μ₀ j z) + loopContMass step μ₀ (j + 1) =
      loopContMass step μ₀ j := by
  have hret : ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z =
      ∑' x : α, loopContLaw step μ₀ j x * ∑' y : α, stepRetProb step x y := by
    rw [ennreal_tsum_costedOutcome]
    simp_rw [show ∀ y : α, (∑' p : ℕ × ℕ, loopRetWeight step μ₀ j ⟨y, p.1, p.2⟩) =
      loopRetLaw step μ₀ j y from fun _ => rfl, loopRetLaw_eq]
    rw [tsum_comm]
    refine tsum_congr fun x => ENNReal.tsum_mul_left
  have hcont : loopContMass step μ₀ (j + 1) =
      ∑' x : α, loopContLaw step μ₀ j x * ∑' x' : α, stepContProb step x x' := by
    rw [loopContMass_eq_tsum_law]
    simp_rw [loopContLaw_succ]
    rw [tsum_comm]
    refine tsum_congr fun x => ENNReal.tsum_mul_left
  rw [hret, hcont, loopContMass_eq_tsum_law, ← tsum_add]
  refine tsum_congr fun x => ?_
  rw [← mul_add]
  have hsum1 : (∑' y : α, stepRetProb step x y) + (∑' x' : α, stepContProb step x x') = 1 := by
    unfold stepRetProb stepContProb
    rw [← ennreal_tsum_sum (fun r : α ⊕ α => ∑' p : ℕ × ℕ, step x ⟨r, p.1, p.2⟩),
      ← ennreal_tsum_costedOutcome, (step x).tsum_coe]
  rw [hsum1, mul_one]

lemma loop_mass_sum_range {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z) +
      loopContMass step μ₀ N = 1 := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, loopContMass_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, loop_mass_conservation, ih]

/-- **Countable loop combinator (`iterLoopPMF`)**: given a step kernel
`step : α → CostedPMF (α ⊕ α)` and initial law `μ₀` whose continuation mass vanishes
(`Tendsto (loopContMass step μ₀) atTop (𝓝 0)`), returns the genuine `CostedPMF α` summing
returning weights over all passes `j : ℕ`. -/
@[expose] noncomputable def iterLoopPMF {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0)) : CostedPMF α :=
  ⟨fun z => ∑' j : ℕ, loopRetWeight step μ₀ j z, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_comm]
    have htsum : Tendsto (fun N => ∑ j ∈ Finset.range N, ∑' z, loopRetWeight step μ₀ j z)
        atTop (𝓝 (∑' j, ∑' z, loopRetWeight step μ₀ j z)) :=
      CompleteLattice.summable.hasSum.tendsto_sum_nat
    have hadd := htsum.add hterm
    simp_rw [loop_mass_sum_range] at hadd
    rw [add_zero] at hadd
    exact tendsto_nhds_unique hadd tendsto_const_nhds⟩

lemma iterLoopPMF_apply {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0)) (z : CostedOutcome α) :
    iterLoopPMF step μ₀ hterm z = ∑' j : ℕ, loopRetWeight step μ₀ j z := rfl

/-- Exact state marginal of `iterLoopPMF`:
`∑' p, iterLoopPMF ⟨y, p.1, p.2⟩ = ∑' j, loopRetLaw j y`. -/
theorem iterLoopPMF_marginal {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0)) (y : α) :
    ∑' p : ℕ × ℕ, iterLoopPMF step μ₀ hterm ⟨y, p.1, p.2⟩ =
      ∑' j : ℕ, loopRetLaw step μ₀ j y := by
  unfold iterLoopPMF loopRetLaw
  exact tsum_comm

/-- **Wald's cost upper bound for `iterLoopPMF`** in `ℝ≥0∞`:
for any additive cost `c : ℕ × ℕ → ℝ≥0∞` with `c (0, 0) = 0`,
`∑' z, iterLoopPMF z * c (z.queries, z.steps) ≤
  ∑' j, ∑' x, loopContLaw j x * ∑' w, step x w * c (w.queries, w.steps)`. -/
theorem iterLoopPMF_exp_cost_le {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (c : ℕ × ℕ → ℝ≥0∞) (hc0 : c (0, 0) = 0)
    (hc_add : ∀ p₁ p₂, c (p₁.1 + p₂.1, p₁.2 + p₂.2) = c p₁ + c p₂) :
    ∑' z : CostedOutcome α, iterLoopPMF step μ₀ hterm z * c (z.queries, z.steps) ≤
      ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
        ∑' w : CostedOutcome (α ⊕ α), step x w * c (w.queries, w.steps) := by
  classical
  have hLHS : ∑' z : CostedOutcome α, iterLoopPMF step μ₀ hterm z * c (z.queries, z.steps) =
      ∑' j : ℕ, ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z * c (z.queries, z.steps) := by
    simp_rw [iterLoopPMF_apply, ← ENNReal.tsum_mul_right]
    exact tsum_comm
  rw [hLHS]
  have hA0 : ∑' s : CostedOutcome α,
      loopContPMF step μ₀ 0 (some s) * c (s.queries, s.steps) = 0 := by
    rw [tsum_eq_zero_iff]
    rintro ⟨x, q, t⟩
    by_cases h0 : (q, t) = (0, 0)
    · rw [h0, hc0, mul_zero]
    · have hz : loopContPMF step μ₀ 0 (some ⟨x, q, t⟩) = 0 := by
        simp only [loopContPMF, PMF.map_apply]
        rw [tsum_eq_zero_iff]
        intro a
        have hne' : ¬(some (CostedOutcome.mk x q t) = some (CostedOutcome.mk a 0 0)) := fun h => by
          injection h with h1; injection h1 with _ hq ht
          exact h0 (Prod.ext hq ht)
        simp only [hne', ↓reduceIte]
      rw [hz, zero_mul]
  have hrange : ∀ N : ℕ,
      (∑ j ∈ Finset.range N,
          ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z * c (z.queries, z.steps)) +
        (∑' s : CostedOutcome α, loopContPMF step μ₀ N (some s) * c (s.queries, s.steps)) =
      ∑ j ∈ Finset.range N, ∑' x : α, loopContLaw step μ₀ j x *
        ∑' w : CostedOutcome (α ⊕ α), step x w * c (w.queries, w.steps) := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, hA0]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
        loop_cost_conservation step μ₀ c hc_add k, ← add_assoc, ih]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  calc ∑ j ∈ Finset.range N,
          ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z * c (z.queries, z.steps)
      ≤ (∑ j ∈ Finset.range N,
          ∑' z : CostedOutcome α, loopRetWeight step μ₀ j z * c (z.queries, z.steps)) +
          (∑' s : CostedOutcome α, loopContPMF step μ₀ N (some s) * c (s.queries, s.steps)) :=
        le_self_add
    _ = ∑ j ∈ Finset.range N, ∑' x : α, loopContLaw step μ₀ j x *
          ∑' w : CostedOutcome (α ⊕ α), step x w * c (w.queries, w.steps) := hrange N
    _ ≤ ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
          ∑' w : CostedOutcome (α ⊕ α), step x w * c (w.queries, w.steps) :=
        sum_le_tsum (Finset.range N)

/-- Convert an `ℝ≥0∞` expectation bound `∑' z, μ z * (f z : ℝ≥0∞) ≤ ENNReal.ofReal B` into
real `Summable` and `pmfExp μ (fun z => (f z : ℝ)) ≤ B`. -/
lemma summable_toReal_of_tsum_ennreal_le {α : Type*} (μ : PMF α) (f : α → ℕ) {B : ℝ}
    (hB0 : 0 ≤ B) (hle : ∑' z : α, μ z * (f z : ℝ≥0∞) ≤ ENNReal.ofReal B) :
    Summable (fun z : α => (μ z).toReal * (f z : ℝ)) ∧
    pmfExp μ (fun z => (f z : ℝ)) ≤ B := by
  have hne : ∑' z : α, μ z * (f z : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hterm : ∀ z : α, (μ z * (f z : ℝ≥0∞)).toReal = (μ z).toReal * (f z : ℝ) := fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hs := ENNReal.summable_toReal hne
  simp_rw [hterm] at hs
  refine ⟨hs, ?_⟩
  rw [pmfExp_def]
  simp_rw [← hterm]
  rw [← ENNReal.tsum_toReal_eq
    (fun z => ENNReal.mul_ne_top (μ.apply_ne_top z) (ENNReal.natCast_ne_top (f z)))]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB0)

/-- Bridge in the reverse direction: for `Summable`, the `ℝ≥0∞` sum equals
`ENNReal.ofReal (pmfExp ...)`. -/
lemma tsum_ennreal_eq_ofReal_pmfExp {α : Type*} (μ : PMF α) (f : α → ℕ)
    (hs : Summable (fun z : α => (μ z).toReal * (f z : ℝ))) :
    ∑' z : α, μ z * (f z : ℝ≥0∞) = ENNReal.ofReal (pmfExp μ (fun z => (f z : ℝ))) := by
  have heq : ∀ z : α, μ z * (f z : ℝ≥0∞) = ENNReal.ofReal ((μ z).toReal * (f z : ℝ)) :=
    fun z => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top z),
        ENNReal.ofReal_natCast]
  simp_rw [heq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs).symm

end IterLoop

/-! ### 2. Coordinate-Patching Local Transports (`localCondDrawPMF`, `localUnifRedrawPMF`) -/

section PatchCore

variable {V : Type*} {Q : V → Type*} [DecidableEq V]

/-- Replace coordinates on `W ⊆ V` with `σ` and keep `X` outside `W`. -/
@[expose] def patchAssign (W : Finset V) (σ X : Assignment V Q) : Assignment V Q :=
  fun v => if v ∈ W then σ v else X v

/-- Involution swapping coordinates on `W` between `σ` and `X`. -/
@[expose] def patchSwap (W : Finset V) (p : Assignment V Q × Assignment V Q) :
    Assignment V Q × Assignment V Q :=
  (fun v => if v ∈ W then p.2 v else p.1 v, patchAssign W p.1 p.2)

lemma patchSwap_involutive (W : Finset V) : Function.Involutive (patchSwap (Q := Q) W) := by
  rintro ⟨σ, X⟩
  refine Prod.ext ?_ ?_ <;> (ext v; dsimp only [patchSwap, patchAssign]; split_ifs <;> rfl)

end PatchCore

section PatchTransport

variable {V : Type*} {Q : V → Type*}
  [Fintype V] [DecidableEq V] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]

private lemma card_inter_mul_univ_eq [∀ v, Fintype (Q v)] {W : Finset V}
    {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W)) :
    ((A ∩ B).card : ℝ) * (Fintype.card (Assignment V Q) : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
  have hind := uniformProb_inter_of_disjoint hA hB disjoint_sdiff_self_right
  unfold uniformProb at hind
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  field_simp [ne_of_gt hQpos] at hind
  linarith

omit [∀ v, Nonempty (Q v)] in
private lemma card_filter_patchAssign_eq [∀ v, Fintype (Q v)] {W : Finset V}
    {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W)) (Y : Assignment V Q) :
    ((A ×ˢ B).filter (fun p => patchAssign W p.1 p.2 = Y)).card =
      if Y ∈ A ∩ B then Fintype.card (Assignment V Q) else 0 := by
  by_cases hY : Y ∈ A ∩ B
  · simp only [hY, ↓reduceIte]
    rw [← Finset.card_univ (α := Assignment V Q)]
    refine Finset.card_bij (fun p _ => (patchSwap W p).1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact (patchSwap_involutive (Q := Q) W).injective (Prod.ext hEq (h1.trans h2.symm))
    · intro Z _
      refine ⟨patchSwap W (Z, Y), ?_, congrArg Prod.fst (patchSwap_involutive (Q := Q) W (Z, Y))⟩
      rw [Finset.mem_filter, Finset.mem_product]
      have hcomp : patchAssign W (patchSwap W (Z, Y)).1 (patchSwap W (Z, Y)).2 = Y :=
        congrArg Prod.snd (patchSwap_involutive (Q := Q) W (Z, Y))
      have h1A : (patchSwap W (Z, Y)).1 ∈ A :=
        (hA _ _ (fun v hv => by simp only [patchSwap, hv, ↓reduceIte])).mpr
          (Finset.mem_inter.mp hY).1
      have h2B : (patchSwap W (Z, Y)).2 ∈ B := (hB _ _ (fun v hv => by
        simp only [patchSwap, patchAssign, (Finset.mem_sdiff.mp hv).2, ↓reduceIte])).mpr
          (Finset.mem_inter.mp hY).2
      exact ⟨⟨h1A, h2B⟩, hcomp⟩
  · simp only [hY, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨σ, X⟩ hmem hEq
    have ⟨hσA, hXB⟩ := Finset.mem_product.mp hmem
    have hYA : Y ∈ A :=
      (hA _ _ (fun v hv => by rw [← hEq]; simp only [patchAssign, hv, ↓reduceIte])).mp hσA
    have hYB : Y ∈ B := (hB _ _ (fun v hv => by
      rw [← hEq]; simp only [patchAssign, (Finset.mem_sdiff.mp hv).2, ↓reduceIte])).mp hXB
    exact hY (Finset.mem_inter.mpr ⟨hYA, hYB⟩)

/-- Forward coordinate-patching transport identity for independent events `A`
(depending only on `W`) and `B` (depending only on `Wᶜ`). -/
lemma patch_forward_transport [∀ v, Finite (Q v)] {W : Finset V} {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W))
    (hAne : A.Nonempty) (hBne : B.Nonempty) (Y : Assignment V Q) :
    ∑ X ∈ B, ((B.card : ℝ)⁻¹ *
      (((A.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (A.card : ℝ))) =
    if Y ∈ A ∩ B then ((A ∩ B).card : ℝ)⁻¹ else 0 := by
  let _ : ∀ v, Fintype (Q v) := fun v => Fintype.ofFinite (Q v)
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hcard_prod := card_inter_mul_univ_eq hA hB
  have hsum_card : ∑ X ∈ B, (A.filter (fun σ => patchAssign W σ X = Y)).card =
      ((A ×ˢ B).filter (fun p => patchAssign W p.1 p.2 = Y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun X _ => by rw [Finset.card_filter]
  have hrew : ∑ X ∈ B, ((B.card : ℝ)⁻¹ *
        (((A.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (A.card : ℝ))) =
      (((∑ X ∈ B, (A.filter (fun σ => patchAssign W σ X = Y)).card : ℕ) : ℝ)) /
        ((A.card : ℝ) * (B.card : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum]
    field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  rw [hrew, hsum_card, card_filter_patchAssign_eq hA hB Y]
  split_ifs with hY
  · have hABne : ((A ∩ B).card : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Finset.card_pos.mpr ⟨Y, hY⟩)
    rw [← hcard_prod]
    field_simp [ne_of_gt hQpos, hABne]
  · simp only [Nat.cast_zero, zero_div]

omit [∀ v, Nonempty (Q v)] in
private lemma card_filter_univ_patchAssign_eq [∀ v, Fintype (Q v)] {W : Finset V}
    {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W)) (Y : Assignment V Q) :
    ((Finset.univ ×ˢ (A ∩ B)).filter (fun p => patchAssign W p.1 p.2 = Y)).card =
      if Y ∈ B then A.card else 0 := by
  by_cases hY : Y ∈ B
  · simp only [hY, ↓reduceIte]
    refine Finset.card_bij (fun p _ => (patchSwap W p).1) ?_ ?_ ?_
    · intro p hp
      have hXAB := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      exact (hA _ _ (fun v hv => by simp only [patchSwap, hv, ↓reduceIte])).mpr
        (Finset.mem_inter.mp hXAB).1
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact (patchSwap_involutive (Q := Q) W).injective (Prod.ext hEq (h1.trans h2.symm))
    · intro Z hZA
      refine ⟨patchSwap W (Z, Y), ?_, congrArg Prod.fst (patchSwap_involutive (Q := Q) W (Z, Y))⟩
      rw [Finset.mem_filter, Finset.mem_product]
      have hcomp : patchAssign W (patchSwap W (Z, Y)).1 (patchSwap W (Z, Y)).2 = Y :=
        congrArg Prod.snd (patchSwap_involutive (Q := Q) W (Z, Y))
      have h2A : (patchSwap W (Z, Y)).2 ∈ A :=
        (hA _ _ (fun v hv => by simp only [patchSwap, patchAssign, hv, ↓reduceIte])).mpr hZA
      have h2B : (patchSwap W (Z, Y)).2 ∈ B := (hB _ _ (fun v hv => by
        simp only [patchSwap, patchAssign, (Finset.mem_sdiff.mp hv).2, ↓reduceIte])).mpr hY
      exact ⟨⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨h2A, h2B⟩⟩, hcomp⟩
  · simp only [hY, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨σ, X⟩ hmem hEq
    have hXB := (Finset.mem_inter.mp (Finset.mem_product.mp hmem).2).2
    exact hY
      ((hB _ _ (fun v hv => by
        rw [← hEq]; simp only [patchAssign, (Finset.mem_sdiff.mp hv).2, ↓reduceIte])).mp hXB)

/-- Reverse coordinate-patching transport identity for independent events `A` and `B`. -/
lemma patch_reverse_transport [∀ v, Fintype (Q v)] {W : Finset V} {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W))
    (hAne : A.Nonempty) (hBne : B.Nonempty) (Y : Assignment V Q) :
    ∑ X ∈ A ∩ B, (((A ∩ B).card : ℝ)⁻¹ *
      (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
        (Fintype.card (Assignment V Q) : ℝ))) =
    if Y ∈ B then (B.card : ℝ)⁻¹ else 0 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hcard_prod := card_inter_mul_univ_eq hA hB
  have hsum_card : ∑ X ∈ A ∩ B, (Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card =
      ((Finset.univ ×ˢ (A ∩ B)).filter (fun p => patchAssign W p.1 p.2 = Y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun X _ => by rw [Finset.card_filter]
  have hrew : ∑ X ∈ A ∩ B, (((A ∩ B).card : ℝ)⁻¹ *
        (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ))) =
      (((∑ X ∈ A ∩ B, (Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℕ) : ℝ)) /
        (((A ∩ B).card : ℝ) * (Fintype.card (Assignment V Q) : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum, inv_mul_eq_div, div_div,
      mul_comm (Fintype.card (Assignment V Q) : ℝ)]
  rw [hrew, hsum_card, card_filter_univ_patchAssign_eq hA hB Y, hcard_prod]
  split_ifs with hY
  · field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  · simp only [Nat.cast_zero, zero_div]

end PatchTransport

section LocalTransports

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [DecidableEq C] [LinearOrder C]

/-- The local tree event `ℰ_T = allViolSet T ∩ solSet (free^(1)(T))` depends only on variables
in `vbl(T ∪ free^(1)(T))`. -/
lemma dependsOnlyOn_treeEvent [∀ v, DecidableEq (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    DependsOnlyOn (treeEvent Φ 𝒞 c₀ T) (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) := by
  have hsub1 : Φ.vblSet T ⊆ Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
  have hsub2 : Φ.vblSet (freeOne Φ 𝒞 c₀ T) ⊆ Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right
  have h := dependsOnlyOn_inter
    (dependsOnlyOn_mono (dependsOnlyOn_allViolSet Φ T) hsub1)
    (dependsOnlyOn_mono (dependsOnlyOn_solSet Φ (freeOne Φ 𝒞 c₀ T)) hsub2)
  rwa [Finset.union_idempotent] at h

/-- For a $2$-tree `T ∈ 𝔗_{𝒞, c₀}`, the base solution set `solSet (𝒟_0^T)` depends only on
variables outside `vbl(T ∪ free^(1)(T))`. -/
lemma dependsOnlyOn_solSet_nbrTwoBase_compl (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    DependsOnlyOn (Φ.solSet (nbrTwoBase Φ 𝒞 T))
      (Finset.univ \ Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) :=
  dependsOnlyOn_mono (dependsOnlyOn_solSet Φ (nbrTwoBase Φ 𝒞 T))
    (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
      (disjoint_vblSet_of_not_inclNbrTwo Φ hT).symm⟩)

/-- Expected oracle query count for the local rejection-sampling draw on `T` in Section 6.2
(proof of **Lemma 6.2**, `lem:samp-insert-erase-completed`):
`(∑_{c ∈ T} p_c⁻¹ + |free^(1)(T)|) * (∏_{c ∈ T} p_c) / ℙ[ℰ_T]`. -/
@[expose] noncomputable def localCondDrawExpQueries [∀ v, DecidableEq (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : ℝ :=
  ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
    (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)

lemma localCondDrawExpQueries_nonneg [∀ v, DecidableEq (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    0 ≤ localCondDrawExpQueries Φ 𝒞 c₀ T := by
  unfold localCondDrawExpQueries
  have h1 : 0 ≤ ∑ c ∈ T, (Φ.violProb c)⁻¹ :=
    Finset.sum_nonneg fun c _ => inv_nonneg.mpr (uniformProb_nonneg _)
  have h2 : 0 ≤ ∏ c ∈ T, Φ.violProb c :=
    Finset.prod_nonneg fun c _ => uniformProb_nonneg _
  have h3 : 0 ≤ uniformProb (treeEvent Φ 𝒞 c₀ T) := uniformProb_nonneg _
  positivity

/-- Reverse local product redraw (Line 14 of **Algorithm 4**, `Update`, Section 6.2):
redraw `vbl(T ∪ free^(1)(T))` uniformly from `ℙ`, charging `0` oracle queries and
`(maxWidth + 1) * (maxDepDeg + 1) * |T| + 1` steps.

**Modeling disclosure:** The step count is a closed-form charge, not a count of the
per-variable redraw operations. -/
@[expose] noncomputable def localUnifRedrawPMF [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  let W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  let t := (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1
  (uniformPMF (Assignment V Q)).map fun σ => ⟨patchAssign W σ X, 0, t⟩

/-- Forward local conditional draw surrogate for Lines 11–12 of **Algorithm 4** (`Update`,
Section 6.2, **Lemma 6.2** `lem:samp-insert-erase-completed`).

**Modeling disclosure:** This definition does **not** simulate the local rejection-sampling loop
of Algorithm 4 (Lines 11–12) on a constraint oracle. Instead, whenever `ℰ_T` is nonempty, it
independently couples the exact closed-form conditional uniform distribution on `ℰ_T` (patched
onto `vbl(T ∪ free^(1)(T))`) with a two-point cost surrogate (constructed via `bernoulliPMF` on
`{⌊q_exp⌋, ⌊q_exp⌋ + 1}`) whose mean matches the expected rejection-sampling oracle call count
`q_exp = localCondDrawExpQueries Φ 𝒞 c₀ T =
  (∑_{c ∈ T} p_c⁻¹ + |free^(1)(T)|) * (∏_{c ∈ T} p_c) / ℙ[ℰ_T]`
(the product of the per-attempt cost and the expected rejection-sampling trial count
`1 / (1 - p_reject) = (∏_{c ∈ T} p_c) / ℙ[ℰ_T]`), charging `(maxWidth + 1) * q + 1` time
steps. -/
@[expose] noncomputable def localCondDrawPMF [∀ v, DecidableEq (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  let W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  let E := treeEvent Φ 𝒞 c₀ T
  if hE : E.Nonempty then
    let qPMF : PMF ℕ :=
      twoPointCallPMF (localCondDrawExpQueries Φ 𝒞 c₀ T)
        (localCondDrawExpQueries_nonneg Φ 𝒞 c₀ T)
    haveI : Nonempty {σ : Assignment V Q // σ ∈ E} := ⟨⟨hE.choose, hE.choose_spec⟩⟩
    (uniformPMF {σ : Assignment V Q // σ ∈ E}).bind fun σ =>
      qPMF.map fun q => ⟨patchAssign W σ.1 X, q, (Φ.maxWidth 𝒞 + 1) * q + 1⟩
  else
    costPure X

variable [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]

/-- Exact forward transport `μ_{𝒟_0^T} → ν_T` and expected cost specification for
`localCondDrawPMF` (Lines 11–12 of **Algorithm 4**, `Update`, Section 6.2). -/
structure LocalCondDrawSpec (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    Prop where
  /-- Exact distribution transport from `μ_{𝒟_0^T}` to `ν_T`. -/
  transport : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (nbrTwoBase Φ 𝒞 T) X *
      pmfProb (localCondDrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
    treeCondMeasure Φ 𝒞 c₀ T Y
  /-- Finite expected oracle queries and time steps from every state `X`. -/
  finiteCost : ∀ X : Assignment V Q, HasFiniteCost (localCondDrawPMF Φ 𝒞 c₀ T X)
  /-- Exact expected oracle queries matching `localCondDrawExpQueries`. -/
  expQueries : ∀ X : Assignment V Q,
    pmfExpQueries (localCondDrawPMF Φ 𝒞 c₀ T X) = localCondDrawExpQueries Φ 𝒞 c₀ T
  /-- Exact expected time steps `((maxWidth 𝒞 : ℝ) + 1) * q_exp + 1`. -/
  expSteps : ∀ X : Assignment V Q,
    pmfExpSteps (localCondDrawPMF Φ 𝒞 c₀ T X) =
      ((Φ.maxWidth 𝒞 : ℝ) + 1) * localCondDrawExpQueries Φ 𝒞 c₀ T + 1

/-- Exact reverse transport `ν_T → μ_{𝒟_0^T}` and deterministic cost specification for
`localUnifRedrawPMF` (Line 14 of **Algorithm 4**, `Update`, Section 6.2). -/
structure LocalUnifRedrawSpec (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    Prop where
  /-- Exact distribution transport from `ν_T` to `μ_{𝒟_0^T}`. -/
  transport : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, treeCondMeasure Φ 𝒞 c₀ T X *
      pmfProb (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
    Φ.solMeasure (nbrTwoBase Φ 𝒞 T) Y
  /-- Finite expected oracle queries and time steps from every state `X`. -/
  finiteCost : ∀ X : Assignment V Q, HasFiniteCost (localUnifRedrawPMF Φ 𝒞 c₀ T X)
  /-- Zero oracle queries from every state `X`. -/
  expQueries : ∀ X : Assignment V Q, pmfExpQueries (localUnifRedrawPMF Φ 𝒞 c₀ T X) = 0
  /-- Deterministic time step count from every state `X`. -/
  expSteps : ∀ X : Assignment V Q,
    pmfExpSteps (localUnifRedrawPMF Φ 𝒞 c₀ T X) =
      (((Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1 : ℕ) : ℝ)

private lemma twoPointCallPMF_exp_mean {c : ℝ} (hc0 : 0 ≤ c) :
    pmfExp (twoPointCallPMF c hc0) (fun q => (q : ℝ)) = c := by
  set m : ℕ := Nat.floor c
  set frac : ℝ := c - (m : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le hc0)
  have hfrac1 : frac ≤ 1 := by have := Nat.lt_floor_add_one c; dsimp only [frac]; linarith
  have hdef : twoPointCallPMF c hc0 =
      (bernoulliPMF frac hfrac0 hfrac1).map (fun b => if b then m + 1 else m) := rfl
  rw [hdef, (pmfExp_map_nonneg (bernoulliPMF frac hfrac0 hfrac1) (fun b => if b then m + 1 else m)
    (f := fun q => (q : ℝ)) (fun _ => Nat.cast_nonneg _) Summable.of_finite).2,
    pmfExp_bernoulli hfrac0 hfrac1]
  simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true]
  push_cast
  dsimp only [frac]
  ring

private lemma twoPointCallPMF_summ {c : ℝ} (hc0 : 0 ≤ c) (g : ℕ → ℝ) :
    Summable (fun n => (twoPointCallPMF c hc0 n).toReal * g n) := by
  refine summable_of_ne_finset_zero (s := {Nat.floor c, Nat.floor c + 1}) fun n hn => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have hzero : twoPointCallPMF c hc0 n = 0 := by
    simp only [twoPointCallPMF, PMF.map_apply]
    rw [tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, hn.1, hn.2, add_zero]
  rw [hzero, ENNReal.toReal_zero, zero_mul]

omit [∀ v, Nonempty (Q v)] in
private lemma localCondDrawPMF_prob_eq (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (X Y : Assignment V Q) :
    pmfProb (localCondDrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
      (((treeEvent Φ 𝒞 c₀ T).filter
        (fun σ => patchAssign (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) σ X = Y)).card : ℝ) /
      ((treeEvent Φ 𝒞 c₀ T).card : ℝ) := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  let qPMF : PMF ℕ :=
    twoPointCallPMF (localCondDrawExpQueries Φ 𝒞 c₀ T) (localCondDrawExpQueries_nonneg Φ 𝒞 c₀ T)
  have : Nonempty {σ : Assignment V Q // σ ∈ E} := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  have hdef : localCondDrawPMF Φ 𝒞 c₀ T X =
      (uniformPMF {σ : Assignment V Q // σ ∈ E}).bind fun σ =>
        qPMF.map fun q => ⟨patchAssign W σ.1 X, q, (Φ.maxWidth 𝒞 + 1) * q + 1⟩ := by
    unfold localCondDrawPMF; dsimp only; exact dite_eq_left hE
  rw [hdef, pmfProb_bind]
  have hin : ∀ σ : {σ : Assignment V Q // σ ∈ E},
      pmfProb (qPMF.map fun q =>
          CostedOutcome.mk (patchAssign W σ.1 X) q ((Φ.maxWidth 𝒞 + 1) * q + 1))
        (fun s => s.val = Y) =
      if patchAssign W σ.1 X = Y then (1 : ℝ) else 0 := fun σ => by
    rw [pmfProb_map, pmfProb_eq_pmfExp]
    by_cases h : patchAssign W σ.1 X = Y <;> simp only [h, ↓reduceIte, pmfExp_const]
  rw [pmfExp_congr _ hin, ← pmfProb_eq_pmfExp, pmfProb_uniformOfFintype, Fintype.card_coe]
  congr 2
  refine Finset.card_bij (fun σ _ => σ.1)
    (fun σ hσ => Finset.mem_filter.mpr ⟨σ.2, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩, rfl⟩)

private lemma localCondDrawPMF_transport (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (Y : Assignment V Q) :
    ∑ X : Assignment V Q, Φ.solMeasure (nbrTwoBase Φ 𝒞 T) X *
      pmfProb (localCondDrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
    treeCondMeasure Φ 𝒞 c₀ T Y := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  set B := Φ.solSet (nbrTwoBase Φ 𝒞 T)
  have hBne : B.Nonempty := Finset.card_pos.mp (hpos _ Finset.sdiff_subset)
  simp_rw [localCondDrawPMF_prob_eq Φ hE]
  have hfilt : ∑ X : Assignment V Q, Φ.solMeasure (nbrTwoBase Φ 𝒞 T) X *
        (((E.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (E.card : ℝ)) =
      ∑ X ∈ B, ((B.card : ℝ)⁻¹ *
        (((E.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (E.card : ℝ))) := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun X hX => ?_
      simp only [CSPFormula.solMeasure, CSPFormula.partitionFun, B, hX, ↓reduceIte, one_div]
    · intro X _ hXB
      simp only [CSPFormula.solMeasure, B, hXB, ↓reduceIte, zero_mul]
  rw [hfilt, patch_forward_transport (dependsOnlyOn_treeEvent Φ 𝒞 c₀ T)
    (dependsOnlyOn_solSet_nbrTwoBase_compl Φ hT) hE hBne Y]
  rfl

omit [∀ v, Nonempty (Q v)] in
private lemma localCondDrawPMF_queries_spec (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (X : Assignment V Q) :
    Summable (fun z => (localCondDrawPMF Φ 𝒞 c₀ T X z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (localCondDrawPMF Φ 𝒞 c₀ T X) = localCondDrawExpQueries Φ 𝒞 c₀ T := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  set q_exp := localCondDrawExpQueries Φ 𝒞 c₀ T
  have hq0 : 0 ≤ q_exp := localCondDrawExpQueries_nonneg Φ 𝒞 c₀ T
  have : Nonempty {σ : Assignment V Q // σ ∈ E} := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  let qPMF : PMF ℕ := twoPointCallPMF q_exp hq0
  let mkOut : Assignment V Q → ℕ → CostedOutcome (Assignment V Q) :=
    fun σ q => ⟨patchAssign W σ X, q, (Φ.maxWidth 𝒞 + 1) * q + 1⟩
  have hdef : localCondDrawPMF Φ 𝒞 c₀ T X =
      (uniformPMF {σ : Assignment V Q // σ ∈ E}).bind fun σ => qPMF.map (mkOut σ.1) := by
    unfold localCondDrawPMF; dsimp only; exact dite_eq_left hE
  have hin : ∀ σ : {σ : Assignment V Q // σ ∈ E},
      Summable (fun z => (qPMF.map (mkOut σ.1) z).toReal * (z.queries : ℝ)) ∧
      pmfExp (qPMF.map (mkOut σ.1)) (fun z => (z.queries : ℝ)) = q_exp := fun σ => by
    have hm := pmfExp_map_nonneg qPMF (mkOut σ.1)
      (f := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _) (twoPointCallPMF_summ hq0 _)
    exact ⟨hm.1, hm.2.trans (twoPointCallPMF_exp_mean hq0)⟩
  have hb := pmfExp_bind_nonneg (uniformPMF {σ : Assignment V Q // σ ∈ E})
    (fun σ => qPMF.map (mkOut σ.1)) (h := fun z => (z.queries : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun σ => (hin σ).1) Summable.of_finite
  rw [hdef]
  refine ⟨hb.1, ?_⟩
  rw [pmfExpQueries_def, hb.2, pmfExp_congr _ (fun σ => (hin σ).2), pmfExp_const]

omit [∀ v, Nonempty (Q v)] in
private lemma localCondDrawPMF_steps_spec (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (X : Assignment V Q) :
    Summable (fun z => (localCondDrawPMF Φ 𝒞 c₀ T X z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (localCondDrawPMF Φ 𝒞 c₀ T X) =
      ((Φ.maxWidth 𝒞 : ℝ) + 1) * localCondDrawExpQueries Φ 𝒞 c₀ T + 1 := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  set q_exp := localCondDrawExpQueries Φ 𝒞 c₀ T
  have hq0 : 0 ≤ q_exp := localCondDrawExpQueries_nonneg Φ 𝒞 c₀ T
  have : Nonempty {σ : Assignment V Q // σ ∈ E} := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  let qPMF : PMF ℕ := twoPointCallPMF q_exp hq0
  let mkOut : Assignment V Q → ℕ → CostedOutcome (Assignment V Q) :=
    fun σ q => ⟨patchAssign W σ X, q, (Φ.maxWidth 𝒞 + 1) * q + 1⟩
  have hdef : localCondDrawPMF Φ 𝒞 c₀ T X =
      (uniformPMF {σ : Assignment V Q // σ ∈ E}).bind fun σ => qPMF.map (mkOut σ.1) := by
    unfold localCondDrawPMF; dsimp only; exact dite_eq_left hE
  have hin : ∀ σ : {σ : Assignment V Q // σ ∈ E},
      Summable (fun z => (qPMF.map (mkOut σ.1) z).toReal * (z.steps : ℝ)) ∧
      pmfExp (qPMF.map (mkOut σ.1)) (fun z => (z.steps : ℝ)) =
        ((Φ.maxWidth 𝒞 : ℝ) + 1) * q_exp + 1 := fun σ => by
    have hm := pmfExp_map_nonneg qPMF (mkOut σ.1)
      (f := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _) (twoPointCallPMF_summ hq0 _)
    refine ⟨hm.1, ?_⟩
    rw [hm.2]
    have hcast : ∀ q : ℕ, ((fun z : CostedOutcome (Assignment V Q) => (z.steps : ℝ)) ∘
        mkOut σ.1) q = ((Φ.maxWidth 𝒞 : ℝ) + 1) * (q : ℝ) + 1 := fun q => by
      dsimp only [Function.comp_apply, mkOut]; push_cast; ring
    rw [pmfExp_congr qPMF hcast,
      pmfExp_add qPMF (twoPointCallPMF_summ hq0 _) (twoPointCallPMF_summ hq0 _),
      pmfExp_mul_left, pmfExp_const, twoPointCallPMF_exp_mean hq0]
  have hb := pmfExp_bind_nonneg (uniformPMF {σ : Assignment V Q // σ ∈ E})
    (fun σ => qPMF.map (mkOut σ.1)) (h := fun z => (z.steps : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun σ => (hin σ).1) Summable.of_finite
  rw [hdef]
  refine ⟨hb.1, ?_⟩
  rw [pmfExpSteps_def, hb.2, pmfExp_congr _ (fun σ => (hin σ).2), pmfExp_const]

/-- Exact forward transport `μ_{𝒟_0^T} → ν_T` and expected cost of `localCondDrawPMF`
(Lines 11–12 of **Algorithm 4**, `Update`, Section 6.2). -/
theorem localCondDrawPMF_spec (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) :
    LocalCondDrawSpec Φ 𝒞 c₀ T :=
  ⟨localCondDrawPMF_transport Φ hT hpos hE,
   fun X => ⟨(localCondDrawPMF_queries_spec Φ hE X).1, (localCondDrawPMF_steps_spec Φ hE X).1⟩,
   fun X => (localCondDrawPMF_queries_spec Φ hE X).2,
   fun X => (localCondDrawPMF_steps_spec Φ hE X).2⟩

private lemma localUnifRedrawPMF_prob_eq (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X Y : Assignment V Q) :
    pmfProb (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
      ((Finset.univ.filter
        (fun σ => patchAssign (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) σ X = Y)).card : ℝ) /
      (Fintype.card (Assignment V Q) : ℝ) := by
  unfold localUnifRedrawPMF
  rw [pmfProb_map, pmfProb_uniformOfFintype]

omit [∀ v, DecidableEq (Q v)] in
private lemma localUnifRedrawPMF_cost (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) :
    HasFiniteCost (localUnifRedrawPMF Φ 𝒞 c₀ T X) ∧
    pmfExpQueries (localUnifRedrawPMF Φ 𝒞 c₀ T X) = 0 ∧
    pmfExpSteps (localUnifRedrawPMF Φ 𝒞 c₀ T X) =
      (((Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1 : ℕ) : ℝ) := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set t := (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1
  have hdef : localUnifRedrawPMF Φ 𝒞 c₀ T X =
      (uniformPMF (Assignment V Q)).map (fun σ => CostedOutcome.mk (patchAssign W σ X) 0 t) := rfl
  have hq := pmfExp_map_nonneg (uniformPMF (Assignment V Q))
    (fun σ => CostedOutcome.mk (patchAssign W σ X) 0 t)
    (f := fun s => (s.queries : ℝ)) (fun _ => Nat.cast_nonneg _) Summable.of_finite
  have ht := pmfExp_map_nonneg (uniformPMF (Assignment V Q))
    (fun σ => CostedOutcome.mk (patchAssign W σ X) 0 t)
    (f := fun s => (s.steps : ℝ)) (fun _ => Nat.cast_nonneg _) Summable.of_finite
  rw [hdef]
  refine ⟨⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [pmfExpQueries_def, hq.2]
    exact (pmfExp_congr _ fun _ => Nat.cast_zero).trans (pmfExp_const _ 0)
  · rw [pmfExpSteps_def, ht.2]
    exact pmfExp_const _ (t : ℝ)

omit [∀ v, DecidableEq (Q v)] in
/-- Unconditional finite-cost witness for `localUnifRedrawPMF`. -/
lemma localUnifRedrawPMF_hasFiniteCost (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) :
    HasFiniteCost (localUnifRedrawPMF Φ 𝒞 c₀ T X) :=
  (localUnifRedrawPMF_cost Φ 𝒞 c₀ T X).1

private lemma localUnifRedrawPMF_transport (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (Y : Assignment V Q) :
    ∑ X : Assignment V Q, treeCondMeasure Φ 𝒞 c₀ T X *
      pmfProb (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
    Φ.solMeasure (nbrTwoBase Φ 𝒞 T) Y := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  set B := Φ.solSet (nbrTwoBase Φ 𝒞 T)
  have hBne : B.Nonempty := Finset.card_pos.mp (hpos _ Finset.sdiff_subset)
  simp_rw [localUnifRedrawPMF_prob_eq]
  have hfilt : ∑ X : Assignment V Q, treeCondMeasure Φ 𝒞 c₀ T X *
        (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ)) =
      ∑ X ∈ E ∩ B, (((E ∩ B).card : ℝ)⁻¹ *
        (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (E ∩ B))]
    · refine Finset.sum_congr rfl fun X hX => by
        simp only [treeCondMeasure, E, B, hX, ↓reduceIte]
    · intro X _ hX; simp only [treeCondMeasure, E, B, hX, ↓reduceIte, zero_mul]
  rw [hfilt, patch_reverse_transport (dependsOnlyOn_treeEvent Φ 𝒞 c₀ T)
    (dependsOnlyOn_solSet_nbrTwoBase_compl Φ hT) hE hBne Y]
  simp only [CSPFormula.solMeasure, CSPFormula.partitionFun, one_div]

/-- Exact reverse transport `ν_T → μ_{𝒟_0^T}` and deterministic cost of `localUnifRedrawPMF`
(Line 14 of **Algorithm 4**, `Update`, Section 6.2). -/
theorem localUnifRedrawPMF_spec (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) :
    LocalUnifRedrawSpec Φ 𝒞 c₀ T :=
  ⟨localUnifRedrawPMF_transport Φ hT hpos hE,
   fun X => (localUnifRedrawPMF_cost Φ 𝒞 c₀ T X).1,
   fun X => (localUnifRedrawPMF_cost Φ 𝒞 c₀ T X).2.1,
   fun X => (localUnifRedrawPMF_cost Φ 𝒞 c₀ T X).2.2⟩

end LocalTransports

end Papers.arxiv_2608_08616
