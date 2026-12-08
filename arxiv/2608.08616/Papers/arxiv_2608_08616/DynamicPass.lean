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
# Section 6.2 (Loop Combinator, Local Coordinate Transports, and Sequential Kernels)

This module provides the exact Markov-chain and transport infrastructure for Algorithm 4
(`Update`, Lemma 16) and Theorem 1.3 (`ExactSampling.lean`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Countable loop combinator (`iterLoopPMF`)**: turns any costed one-pass step kernel
   `step : α → CostedPMF (α ⊕ α)` and initial law `μ₀ : PMF α` with vanishing continuation
   mass into a genuine `CostedPMF α`, proving exact output marginal `∑' j, loopRetLaw j y`
   and Wald's upper bound `E[cost] ≤ ∑' j, ∑' x, loopContLaw j x * passCost x`.
2. **Coordinate-patching transports (`localUnifRedrawPMF`, `localCondDrawPMF`)**:
   proves exact forward transport `μ_{𝒟_0^T} → ν_T` and reverse transport `ν_T → μ_{𝒟_0^T}`
   via the scope-swapping involution `patchSwap`, together with the `ℙ[ℰ_T]`-canceling
   expected local-draw cost bound (`main.tex:2507-2513`).
3. **Sequential Markov kernel composition (`seqKernel`)**: composes a list of costed Markov
   kernels, tracking exact distribution transport and additive expected oracle/step costs.
-/

public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2608_08616

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma pmfProb_eq_pmfExp {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P = pmfExp μ (fun x => if P x then (1 : ℝ) else 0) := by
  unfold pmfProb pmfExp
  exact tsum_congr fun x => by by_cases hx : P x <;> simp [hx]

private lemma ennreal_tsum_sum {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    ∑' i, f i = (∑' a, f (.inl a)) + (∑' b, f (.inr b)) :=
  CompleteLattice.summable.tsum_sum CompleteLattice.summable

private lemma ennreal_tsum_option {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq f, ennreal_tsum_sum,
    tsum_eq_single PUnit.unit (by rintro ⟨⟩ h; exact (h rfl).elim), add_comm]
  rfl

/-! ### 1. Countable Loop Combinator (`iterLoopPMF`) -/

section IterLoop

/-- Iterate a cost-tracked step kernel `step : α → CostedPMF (α ⊕ α)` for `j` passes:
`none` means already returned before pass `j`; `some (x, q, t)` means continuing at pass `j`
in state `x` with accumulated cost `(q, t)`. -/
@[expose] noncomputable def loopContPMF {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) : ℕ → PMF (Option (α × ℕ × ℕ))
  | 0 => μ₀.map fun x => some (x, 0, 0)
  | j + 1 =>
    (loopContPMF step μ₀ j).bind fun st =>
      match st with
      | none => PMF.pure none
      | some (x, q, t) =>
        (step x).map fun ⟨res, dq, dt⟩ =>
          match res with
          | Sum.inl _ => none
          | Sum.inr x' => some (x', q + dq, t + dt)

open scoped Classical in
/-- Sub-probability weight of returning `(y, q, t)` at exact pass `j`. -/
@[expose] noncomputable def loopRetWeight {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) (z : α × ℕ × ℕ) : ℝ≥0∞ :=
  ∑' st : Option (α × ℕ × ℕ),
    loopContPMF step μ₀ j st *
      match st with
      | none => 0
      | some (x, q, t) =>
        ∑' w : (α ⊕ α) × ℕ × ℕ,
          step x w *
            match w with
            | (Sum.inl y, dq, dt) => if (y, q + dq, t + dt) = z then 1 else 0
            | (Sum.inr _, _, _) => 0

/-- State marginal of continuing paths at pass `j`. -/
@[expose] noncomputable def loopContLaw {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) (x : α) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, loopContPMF step μ₀ j (some (x, p.1, p.2))

/-- State marginal of paths returning at pass `j`. -/
@[expose] noncomputable def loopRetLaw {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) (y : α) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, loopRetWeight step μ₀ j (y, p.1, p.2)

/-- Total mass still continuing at pass `j`. -/
@[expose] noncomputable def loopContMass {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (j : ℕ) : ℝ≥0∞ :=
  ∑' s : α × ℕ × ℕ, loopContPMF step μ₀ j (some s)

/-- Helper: returning probability `P(step x = inl y)` in `ℝ≥0∞`. -/
@[expose] noncomputable def stepRetProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x y : α) :
    ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, step x (Sum.inl y, p.1, p.2)

/-- Helper: continuing probability `P(step x = inr x')` in `ℝ≥0∞`. -/
@[expose] noncomputable def stepContProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x x' : α) :
    ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, step x (Sum.inr x', p.1, p.2)

lemma loopContMass_eq_tsum_law {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) :
    loopContMass step μ₀ j = ∑' x : α, loopContLaw step μ₀ j x := by
  unfold loopContMass loopContLaw
  exact tsum_prod'

lemma loopContLaw_zero {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (x : α) :
    loopContLaw step μ₀ 0 x = μ₀ x := by
  unfold loopContLaw loopContPMF
  rw [tsum_eq_single (0, 0)]
  · rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro a ha; simp [ha.symm]
  · rintro ⟨q, t⟩ hne
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro a; split_ifs with h
    · injection h with h1; injection h1 with _ h2
      exact absurd h2 hne
    · rfl

lemma loopContMass_zero {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) :
    loopContMass step μ₀ 0 = 1 := by
  rw [loopContMass_eq_tsum_law]
  simp_rw [loopContLaw_zero]
  exact μ₀.tsum_coe

lemma loopContLaw_succ {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) (x' : α) :
    loopContLaw step μ₀ (j + 1) x' =
      ∑' x : α, loopContLaw step μ₀ j x * stepContProb step x x' := by
  classical
  unfold loopContLaw
  have hexpand : ∀ p : ℕ × ℕ,
      loopContPMF step μ₀ (j + 1) (some (x', p.1, p.2)) =
      ∑' x : α, ∑' pq : ℕ × ℕ, loopContPMF step μ₀ j (some (x, pq.1, pq.2)) *
        ∑' w : (α ⊕ α) × ℕ × ℕ,
          if (match w.1 with
              | Sum.inl _ => none
              | Sum.inr y => some (y, pq.1 + w.2.1, pq.2 + w.2.2)) =
              some (x', p.1, p.2) then step x w else 0 := by
    intro p
    simp only [loopContPMF, PMF.bind_apply]
    rw [ennreal_tsum_option]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
    rw [tsum_prod']
    refine tsum_congr fun x => tsum_congr fun pq => ?_
    congr 1; rw [PMF.map_apply]; refine tsum_congr fun w => ?_; simp [eq_comm]
  simp_rw [hexpand]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun pq => ?_
  congr 1
  rw [tsum_comm]
  have hinner : ∀ w : (α ⊕ α) × ℕ × ℕ,
      (∑' p : ℕ × ℕ,
        if (match w.1 with
            | Sum.inl _ => none
            | Sum.inr y => some (y, pq.1 + w.2.1, pq.2 + w.2.2)) =
            some (x', p.1, p.2) then step x w else 0) =
      match w.1 with
      | Sum.inl _ => 0
      | Sum.inr y => if y = x' then step x w else 0 := fun w => by
    rcases w with ⟨res, dq, dt⟩
    cases res with
    | inl _ => simp
    | inr y =>
      by_cases hy : y = x'
      · subst hy
        simp only [↓reduceIte]
        rw [tsum_eq_single (pq.1 + dq, pq.2 + dt)]
        · simp
        · rintro ⟨a, b⟩ hne
          have hne' : ¬some (y, pq.1 + dq, pq.2 + dt) = some (y, a, b) := by
            intro h; injection h with h1; injection h1 with _ h2
            exact hne (Prod.ext (congrArg Prod.fst h2).symm (congrArg Prod.snd h2).symm)
          simp only [hne', ↓reduceIte]
      · simp only [hy, ↓reduceIte]
        rw [tsum_eq_zero_iff]
        rintro ⟨a, b⟩
        have hne' : ¬some (y, pq.1 + dq, pq.2 + dt) = some (x', a, b) := by
          intro h; injection h with h1; injection h1 with h2 _; exact hy h2
        simp only [hne', ↓reduceIte]
  simp_rw [hinner]
  rw [tsum_prod', ennreal_tsum_sum]
  simp only [tsum_zero, zero_add]
  rw [tsum_eq_single x']
  · simp [stepContProb]
  · intro y hy; simp [hy]

lemma loopRetLaw_eq {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) (y : α) :
    loopRetLaw step μ₀ j y =
      ∑' x : α, loopContLaw step μ₀ j x * stepRetProb step x y := by
  classical
  unfold loopRetLaw loopRetWeight loopContLaw
  have hexpand : ∀ p : ℕ × ℕ,
      ∑' st : Option (α × ℕ × ℕ), loopContPMF step μ₀ j st *
        (match st with
        | none => 0
        | some (x, q, t) =>
          ∑' w : (α ⊕ α) × ℕ × ℕ, step x w *
            match w with
            | (Sum.inl y', dq, dt) => if (y', q + dq, t + dt) = (y, p.1, p.2) then 1 else 0
            | (Sum.inr _, _, _) => 0) =
      ∑' x : α, ∑' pq : ℕ × ℕ, loopContPMF step μ₀ j (some (x, pq.1, pq.2)) *
        ∑' w : (α ⊕ α) × ℕ × ℕ, step x w *
          match w with
          | (Sum.inl y', dq, dt) => if (y', pq.1 + dq, pq.2 + dt) = (y, p.1, p.2) then 1 else 0
          | (Sum.inr _, _, _) => 0 := fun p => by
    rw [ennreal_tsum_option, mul_zero, zero_add, tsum_prod']
  simp_rw [hexpand]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun pq => ?_
  congr 1
  rw [tsum_comm]
  have hinner : ∀ w : (α ⊕ α) × ℕ × ℕ,
      (∑' p : ℕ × ℕ, step x w *
        match w with
        | (Sum.inl y', dq, dt) => if (y', pq.1 + dq, pq.2 + dt) = (y, p.1, p.2) then 1 else 0
        | (Sum.inr _, _, _) => 0) =
      match w.1 with
      | Sum.inl y' => if y' = y then step x w else 0
      | Sum.inr _ => 0 := fun w => by
    rcases w with ⟨res, dq, dt⟩
    cases res with
    | inr _ => simp
    | inl y' =>
      by_cases hy : y' = y
      · subst hy
        simp only [↓reduceIte]
        rw [tsum_eq_single (pq.1 + dq, pq.2 + dt)]
        · simp
        · rintro ⟨a, b⟩ hne
          have hne' : ¬(y', pq.1 + dq, pq.2 + dt) = (y', a, b) := by
            intro h; injection h with _ h2
            exact hne (Prod.ext (congrArg Prod.fst h2).symm (congrArg Prod.snd h2).symm)
          simp only [hne', ↓reduceIte, mul_zero]
      · simp only [hy, ↓reduceIte]
        rw [tsum_eq_zero_iff]
        rintro ⟨a, b⟩
        have hne' : ¬(y', pq.1 + dq, pq.2 + dt) = (y, a, b) := by
          intro h; injection h with h1 _; exact hy h1
        simp only [hne', ↓reduceIte, mul_zero]
  simp_rw [hinner]
  rw [tsum_prod', ennreal_tsum_sum]
  simp only [tsum_zero, add_zero]
  rw [tsum_eq_single y]
  · simp [stepRetProb]
  · intro y' hy'; simp [hy']

/-- Exact per-pass conservation of probability mass and additive cost in `ℝ≥0∞`. -/
lemma loop_cost_conservation {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (c : ℕ × ℕ → ℝ≥0∞)
    (hc_add : ∀ p₁ p₂, c (p₁.1 + p₂.1, p₁.2 + p₂.2) = c p₁ + c p₂) (j : ℕ) :
    (∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z * c z.2) +
      (∑' s : α × ℕ × ℕ, loopContPMF step μ₀ (j + 1) (some s) * c s.2) =
    (∑' s : α × ℕ × ℕ, loopContPMF step μ₀ j (some s) * c s.2) +
      ∑' x : α, loopContLaw step μ₀ j x *
        ∑' w : (α ⊕ α) × ℕ × ℕ, step x w * c w.2 := by
  classical
  have hret : ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z * c z.2 =
      ∑' s : α × ℕ × ℕ, loopContPMF step μ₀ j (some s) *
        ∑' w : (α ⊕ α) × ℕ × ℕ,
          step s.1 w * match w.1 with
            | Sum.inl _ => c (s.2.1 + w.2.1, s.2.2 + w.2.2)
            | Sum.inr _ => 0 := by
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
    | inr _ => simp
    | inl y =>
      rw [tsum_eq_single (y, s.2.1 + dq, s.2.2 + dt)]
      · simp
      · intro z hz; simp only [Ne.symm hz, ↓reduceIte, zero_mul, mul_zero]
  have hcont : ∑' s : α × ℕ × ℕ, loopContPMF step μ₀ (j + 1) (some s) * c s.2 =
      ∑' s : α × ℕ × ℕ, loopContPMF step μ₀ j (some s) *
        ∑' w : (α ⊕ α) × ℕ × ℕ,
          step s.1 w * match w.1 with
            | Sum.inl _ => 0
            | Sum.inr _ => c (s.2.1 + w.2.1, s.2.2 + w.2.2) := by
    have hstep : ∀ z : α × ℕ × ℕ,
        loopContPMF step μ₀ (j + 1) (some z) * c z.2 =
        ∑' s : α × ℕ × ℕ, loopContPMF step μ₀ j (some s) *
          ∑' w : (α ⊕ α) × ℕ × ℕ,
            step s.1 w *
              match w with
              | (Sum.inl _, _, _) => 0
              | (Sum.inr y, dq, dt) =>
                if (y, s.2.1 + dq, s.2.2 + dt) = z then c z.2 else 0 := fun z => by
      simp only [loopContPMF, PMF.bind_apply]
      rw [ennreal_tsum_option]
      simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add,
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun s => ?_
      rw [mul_assoc]; congr 1
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ⟨res, dq, dt⟩ => ?_
      cases res with
      | inl _ => simp
      | inr y =>
        by_cases h : (y, s.2.1 + dq, s.2.2 + dt) = z
        · simp [h]
        · simp [h, Ne.symm h]
    simp_rw [hstep]
    rw [tsum_comm]
    refine tsum_congr fun s => ?_
    rw [ENNReal.tsum_mul_left]; congr 1
    rw [tsum_comm]
    refine tsum_congr fun ⟨res, dq, dt⟩ => ?_
    cases res with
    | inl _ => simp
    | inr y =>
      rw [tsum_eq_single (y, s.2.1 + dq, s.2.2 + dt)]
      · simp
      · intro z hz; simp only [Ne.symm hz, ↓reduceIte, mul_zero]
  rw [hret, hcont, ← tsum_add]
  have hcomb : ∀ s : α × ℕ × ℕ,
      loopContPMF step μ₀ j (some s) *
        (∑' w : (α ⊕ α) × ℕ × ℕ, step s.1 w *
          match w.1 with
          | Sum.inl _ => c (s.2.1 + w.2.1, s.2.2 + w.2.2)
          | Sum.inr _ => 0) +
      loopContPMF step μ₀ j (some s) *
        (∑' w : (α ⊕ α) × ℕ × ℕ, step s.1 w *
          match w.1 with
          | Sum.inl _ => 0
          | Sum.inr _ => c (s.2.1 + w.2.1, s.2.2 + w.2.2)) =
      loopContPMF step μ₀ j (some s) * c s.2 +
      loopContPMF step μ₀ j (some s) * ∑' w : (α ⊕ α) × ℕ × ℕ, step s.1 w * c w.2 := fun s => by
    rw [← mul_add, ← tsum_add]
    have hinner : ∀ w : (α ⊕ α) × ℕ × ℕ,
        step s.1 w * (match w.1 with
          | Sum.inl _ => c (s.2.1 + w.2.1, s.2.2 + w.2.2)
          | Sum.inr _ => 0) +
        step s.1 w * (match w.1 with
          | Sum.inl _ => 0
          | Sum.inr _ => c (s.2.1 + w.2.1, s.2.2 + w.2.2)) =
        step s.1 w * c s.2 + step s.1 w * c w.2 := fun w => by
      cases w.1 <;> simp [hc_add s.2 w.2, mul_add]
    simp_rw [hinner]
    rw [tsum_add, ENNReal.tsum_mul_right, (step s.1).tsum_coe, one_mul, mul_add]
  simp_rw [hcomb]
  rw [tsum_add]
  congr 1
  rw [tsum_prod']
  refine tsum_congr fun x => ?_
  dsimp only; rw [ENNReal.tsum_mul_right]; rfl

lemma loop_mass_conservation {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ) :
    (∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z) + loopContMass step μ₀ (j + 1) =
      loopContMass step μ₀ j := by
  have hret : ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z =
      ∑' x : α, loopContLaw step μ₀ j x * ∑' y : α, stepRetProb step x y := by
    rw [tsum_prod']
    simp_rw [show ∀ y : α, (∑' p : ℕ × ℕ, loopRetWeight step μ₀ j (y, p.1, p.2)) =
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
    rw [← ennreal_tsum_sum (fun r : α ⊕ α => ∑' p : ℕ × ℕ, step x (r, p.1, p.2)),
      ← tsum_prod', (step x).tsum_coe]
  rw [hsum1, mul_one]

lemma loop_mass_sum_range {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z) +
      loopContMass step μ₀ N = 1 := by
  induction N with
  | zero => simp [loopContMass_zero]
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

/-- Exact state marginal of `iterLoopPMF`:
`∑' (q, t), iterLoopPMF (y, q, t) = ∑' j, loopRetLaw j y`. -/
theorem iterLoopPMF_marginal {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0)) (y : α) :
    ∑' p : ℕ × ℕ, iterLoopPMF step μ₀ hterm (y, p.1, p.2) =
      ∑' j : ℕ, loopRetLaw step μ₀ j y := by
  unfold iterLoopPMF loopRetLaw
  exact tsum_comm

/-- **Wald's cost upper bound for `iterLoopPMF`** in `ℝ≥0∞`:
for any additive cost `c : ℕ × ℕ → ℝ≥0∞` with `c (0, 0) = 0`,
`∑' z, iterLoopPMF z * c z.2 ≤ ∑' j, ∑' x, loopContLaw j x * ∑' w, step x w * c w.2`. -/
theorem iterLoopPMF_exp_cost_le {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (c : ℕ × ℕ → ℝ≥0∞) (hc0 : c (0, 0) = 0)
    (hc_add : ∀ p₁ p₂, c (p₁.1 + p₂.1, p₁.2 + p₂.2) = c p₁ + c p₂) :
    ∑' z : α × ℕ × ℕ, iterLoopPMF step μ₀ hterm z * c z.2 ≤
      ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
        ∑' w : (α ⊕ α) × ℕ × ℕ, step x w * c w.2 := by
  classical
  have hLHS : ∑' z : α × ℕ × ℕ, iterLoopPMF step μ₀ hterm z * c z.2 =
      ∑' j : ℕ, ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z * c z.2 := by
    change ∑' z : α × ℕ × ℕ, (∑' j : ℕ, loopRetWeight step μ₀ j z) * c z.2 = _
    simp_rw [← ENNReal.tsum_mul_right]
    exact tsum_comm
  rw [hLHS]
  -- By induction on `N`, `∑_{j < N} R(j) + A(N) = ∑_{j < N} E_pass(j)` (since `A(0) = 0`).
  have hA0 : ∑' s : α × ℕ × ℕ, loopContPMF step μ₀ 0 (some s) * c s.2 = 0 := by
    rw [tsum_eq_zero_iff]; rintro ⟨x, q, t⟩
    by_cases h0 : (q, t) = (0, 0)
    · rw [h0, hc0, mul_zero]
    · have hz : loopContPMF step μ₀ 0 (some (x, q, t)) = 0 := by
        simp only [loopContPMF, PMF.map_apply]
        rw [tsum_eq_zero_iff]; intro a
        have hne' : ¬some (x, q, t) = some (a, 0, 0) := by
          intro h; injection h with h1; injection h1 with _ h2
          exact h0 h2
        simp only [hne', ↓reduceIte]
      rw [hz, zero_mul]
  have hrange : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z * c z.2) +
        (∑' s : α × ℕ × ℕ, loopContPMF step μ₀ N (some s) * c s.2) =
      ∑ j ∈ Finset.range N, ∑' x : α, loopContLaw step μ₀ j x *
        ∑' w : (α ⊕ α) × ℕ × ℕ, step x w * c w.2 := by
    intro N; induction N with
    | zero => simp [hA0]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
        loop_cost_conservation step μ₀ c hc_add k, ← add_assoc, ih]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  calc ∑ j ∈ Finset.range N, ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z * c z.2
      ≤ (∑ j ∈ Finset.range N, ∑' z : α × ℕ × ℕ, loopRetWeight step μ₀ j z * c z.2) +
          (∑' s : α × ℕ × ℕ, loopContPMF step μ₀ N (some s) * c s.2) := le_self_add
    _ = ∑ j ∈ Finset.range N, ∑' x : α, loopContLaw step μ₀ j x *
          ∑' w : (α ⊕ α) × ℕ × ℕ, step x w * c w.2 := hrange N
    _ ≤ ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
          ∑' w : (α ⊕ α) × ℕ × ℕ, step x w * c w.2 :=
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
  unfold pmfExp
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
  exact (ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity) hs).symm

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
  refine Prod.ext ?_ ?_ <;> (ext v; dsimp [patchSwap, patchAssign]; split_ifs <;> rfl)

end PatchCore

section PatchTransport

variable {V : Type*} {Q : V → Type*}
  [Fintype V] [DecidableEq V] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]

/-- Forward coordinate-patching transport identity for independent events `A`
(depending only on `W`) and `B` (depending only on `Wᶜ`). -/
lemma patch_forward_transport [∀ v, Finite (Q v)] {W : Finset V} {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W))
    (hAne : A.Nonempty) (hBne : B.Nonempty) (Y : Assignment V Q) :
    ∑ X ∈ B, ((B.card : ℝ)⁻¹ *
      (((A.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (A.card : ℝ))) =
    if Y ∈ A ∩ B then ((A ∩ B).card : ℝ)⁻¹ else 0 := by
  let _ : ∀ v, Fintype (Q v) := fun v => Fintype.ofFinite (Q v)
  have hdisj : Disjoint W (Finset.univ \ W) := disjoint_sdiff_self_right
  have hind := uniformProb_inter_of_disjoint hA hB hdisj
  unfold uniformProb at hind
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hcard_prod : ((A ∩ B).card : ℝ) * (Fintype.card (Assignment V Q) : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by
    field_simp [ne_of_gt hQpos] at hind; linarith
  -- Count `{(σ, X) ∈ A × B | patchAssign W σ X = Y}` via `patchSwap W`.
  have hsum_card : ∑ X ∈ B, (A.filter (fun σ => patchAssign W σ X = Y)).card =
      ((A ×ˢ B).filter (fun p => patchAssign W p.1 p.2 = Y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun X _ => by rw [Finset.card_filter]
  have hbij : ((A ×ˢ B).filter (fun p => patchAssign W p.1 p.2 = Y)).card =
      if Y ∈ A ∩ B then Fintype.card (Assignment V Q) else 0 := by
    by_cases hY : Y ∈ A ∩ B
    · simp only [hY, ↓reduceIte]
      rw [← Finset.card_univ (α := Assignment V Q)]
      refine Finset.card_bij (fun p _ => (patchSwap W p).1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hpair : patchSwap W p₁ = patchSwap W p₂ :=
          Prod.ext hEq
            (by change patchAssign W p₁.1 p₁.2 = patchAssign W p₂.1 p₂.2; rw [h1, h2])
        exact (patchSwap_involutive (Q := Q) W).injective hpair
      · intro Z _
        refine ⟨patchSwap W (Z, Y), ?_, congrArg Prod.fst (patchSwap_involutive (Q := Q) W (Z, Y))⟩
        rw [Finset.mem_filter, Finset.mem_product]
        have hcomp : patchAssign W (patchSwap W (Z, Y)).1 (patchSwap W (Z, Y)).2 = Y :=
          congrArg Prod.snd (patchSwap_involutive (Q := Q) W (Z, Y))
        have h1A : (patchSwap W (Z, Y)).1 ∈ A :=
          (hA _ _ (fun v hv => by simp [patchSwap, hv])).mpr (Finset.mem_inter.mp hY).1
        have h2B : (patchSwap W (Z, Y)).2 ∈ B := (hB _ _ (fun v hv => by
          simp [patchSwap, patchAssign, (Finset.mem_sdiff.mp hv).2])).mpr
            (Finset.mem_inter.mp hY).2
        exact ⟨⟨h1A, h2B⟩, hcomp⟩
    · simp only [hY, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨σ, X⟩ hmem hEq
      have ⟨hσA, hXB⟩ := Finset.mem_product.mp hmem
      have hYA : Y ∈ A := (hA _ _ (fun v hv => by rw [← hEq]; simp [patchAssign, hv])).mp hσA
      have hYB : Y ∈ B := (hB _ _ (fun v hv => by
        rw [← hEq]; simp [patchAssign, (Finset.mem_sdiff.mp hv).2])).mp hXB
      exact hY (Finset.mem_inter.mpr ⟨hYA, hYB⟩)
  have hrew : ∑ X ∈ B, ((B.card : ℝ)⁻¹ *
        (((A.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (A.card : ℝ))) =
      (((∑ X ∈ B, (A.filter (fun σ => patchAssign W σ X = Y)).card : ℕ) : ℝ)) /
        ((A.card : ℝ) * (B.card : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum]
    have hdiv : ∀ S : ℝ, (B.card : ℝ)⁻¹ * (S / (A.card : ℝ)) = S / ((A.card : ℝ) * (B.card : ℝ)) :=
      fun S => by field_simp [ne_of_gt hApos, ne_of_gt hBpos]
    exact hdiv _
  rw [hrew, hsum_card, hbij]
  split_ifs with hY
  · have hABne : ((A ∩ B).card : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Finset.card_pos.mpr ⟨Y, hY⟩)
    rw [← hcard_prod]; field_simp [ne_of_gt hQpos, hABne]
  · simp

/-- Reverse coordinate-patching transport identity for independent events `A` and `B`. -/
lemma patch_reverse_transport [∀ v, Fintype (Q v)] {W : Finset V} {A B : Finset (Assignment V Q)}
    (hA : DependsOnlyOn A W) (hB : DependsOnlyOn B (Finset.univ \ W))
    (hAne : A.Nonempty) (hBne : B.Nonempty) (Y : Assignment V Q) :
    ∑ X ∈ A ∩ B, (((A ∩ B).card : ℝ)⁻¹ *
      (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
        (Fintype.card (Assignment V Q) : ℝ))) =
    if Y ∈ B then (B.card : ℝ)⁻¹ else 0 := by
  have hdisj : Disjoint W (Finset.univ \ W) := disjoint_sdiff_self_right
  have hind := uniformProb_inter_of_disjoint hA hB hdisj
  unfold uniformProb at hind
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hcard_prod : ((A ∩ B).card : ℝ) * (Fintype.card (Assignment V Q) : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by
    field_simp [ne_of_gt hQpos] at hind; linarith
  have hsum_card : ∑ X ∈ A ∩ B, (Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card =
      ((Finset.univ ×ˢ (A ∩ B)).filter (fun p => patchAssign W p.1 p.2 = Y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun X _ => by rw [Finset.card_filter]
  have hbij : ((Finset.univ ×ˢ (A ∩ B)).filter (fun p => patchAssign W p.1 p.2 = Y)).card =
      if Y ∈ B then A.card else 0 := by
    by_cases hY : Y ∈ B
    · simp only [hY, ↓reduceIte]
      refine Finset.card_bij (fun p _ => (patchSwap W p).1) ?_ ?_ ?_
      · intro p hp
        have hXAB := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        exact (hA _ _ (fun v hv => by simp [patchSwap, hv])).mpr (Finset.mem_inter.mp hXAB).1
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact (patchSwap_involutive (Q := Q) W).injective
          (Prod.ext hEq
            (by change patchAssign W p₁.1 p₁.2 = patchAssign W p₂.1 p₂.2; rw [h1, h2]))
      · intro Z hZA
        refine ⟨patchSwap W (Z, Y), ?_, congrArg Prod.fst (patchSwap_involutive (Q := Q) W (Z, Y))⟩
        rw [Finset.mem_filter, Finset.mem_product]
        have hcomp : patchAssign W (patchSwap W (Z, Y)).1 (patchSwap W (Z, Y)).2 = Y :=
          congrArg Prod.snd (patchSwap_involutive (Q := Q) W (Z, Y))
        have h2A : (patchSwap W (Z, Y)).2 ∈ A :=
          (hA _ _ (fun v hv => by simp [patchSwap, patchAssign, hv])).mpr hZA
        have h2B : (patchSwap W (Z, Y)).2 ∈ B := (hB _ _ (fun v hv => by
          simp [patchSwap, patchAssign, (Finset.mem_sdiff.mp hv).2])).mpr hY
        exact ⟨⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨h2A, h2B⟩⟩, hcomp⟩
    · simp only [hY, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨σ, X⟩ hmem hEq
      have hXB := (Finset.mem_inter.mp (Finset.mem_product.mp hmem).2).2
      exact hY
        ((hB _ _ (fun v hv => by rw [← hEq]; simp [patchAssign, (Finset.mem_sdiff.mp hv).2])).mp
          hXB)
  have hrew : ∑ X ∈ A ∩ B, (((A ∩ B).card : ℝ)⁻¹ *
        (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ))) =
      (((∑ X ∈ A ∩ B, (Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℕ) : ℝ)) /
        (((A ∩ B).card : ℝ) * (Fintype.card (Assignment V Q) : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum, inv_mul_eq_div, div_div,
      mul_comm (Fintype.card (Assignment V Q) : ℝ)]
  rw [hrew, hsum_card, hbij, hcard_prod]
  split_ifs with hY
  · field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  · simp

end PatchTransport

section LocalTransports

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [DecidableEq C] [LinearOrder C]

/-- Reverse local product redraw (Line 14 of Algorithm 4): redraw `vbl(T ∪ free^(1)(T))`
uniformly from `ℙ`, with `0` oracle queries and
`(maxWidth + 1) * (maxDepDeg + 1) * |T| + 1` steps. -/
@[expose] noncomputable def localUnifRedrawPMF [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  let W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  let t := (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1
  (uniformPMF (Assignment V Q)).map fun σ => (patchAssign W σ X, 0, t)

/-- Forward local conditional draw (Lines 11–12 of Algorithm 4): rejection-sample
`vbl(T ∪ free^(1)(T))` until `ℰ_T`, charging exact expected oracle queries
`(∑_{c ∈ T} p_c⁻¹ + |free^(1)(T)|) * (∏_{c ∈ T} p_c) / ℙ[ℰ_T]`. -/
@[expose] noncomputable def localCondDrawPMF [∀ v, DecidableEq (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  let W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  let E := treeEvent Φ 𝒞 c₀ T
  if hE : E.Nonempty then
    let q_exp : ℝ :=
      ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
        (∏ c ∈ T, Φ.violProb c) / uniformProb E
    let m : ℕ := Nat.floor (max 0 q_exp)
    let frac : ℝ := max 0 q_exp - (m : ℝ)
    have hfrac1 : frac ≤ 1 := by
      have := Nat.lt_floor_add_one (max 0 q_exp); dsimp [frac]; linarith
    let pFrac : ℝ≥0∞ := ENNReal.ofReal frac
    let bernPMF : PMF Bool :=
      PMF.ofFintype (fun b : Bool => cond b pFrac (1 - pFrac)) (by
        rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        exact add_tsub_cancel_of_le
          (by simpa only [pFrac, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfrac1))
    let qPMF : PMF ℕ := bernPMF.map (fun b => if b then m + 1 else m)
    haveI : Nonempty {σ : Assignment V Q // σ ∈ E} := ⟨⟨hE.choose, hE.choose_spec⟩⟩
    (uniformPMF {σ : Assignment V Q // σ ∈ E}).bind fun σ =>
      qPMF.map fun q => (patchAssign W σ.1 X, q, (Φ.maxWidth 𝒞 + 1) * q + 1)
  else
    costPure X

variable [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]

/-- Exact forward transport `μ_{𝒟_0^T} → ν_T` and expected cost of `localCondDrawPMF`. -/
theorem localCondDrawPMF_spec (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) :
    (∀ Y : Assignment V Q,
      ∑ X : Assignment V Q, Φ.solMeasure (nbrTwoBase Φ 𝒞 T) X *
        pmfProb (localCondDrawPMF Φ 𝒞 c₀ T X) (fun s => s.1 = Y) =
      treeCondMeasure Φ 𝒞 c₀ T Y) ∧
    (∀ X : Assignment V Q,
      let q_exp := ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
        (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)
      Summable (fun z => (localCondDrawPMF Φ 𝒞 c₀ T X z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (localCondDrawPMF Φ 𝒞 c₀ T X) = q_exp ∧
      Summable (fun z => (localCondDrawPMF Φ 𝒞 c₀ T X z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (localCondDrawPMF Φ 𝒞 c₀ T X) = ((Φ.maxWidth 𝒞 : ℝ) + 1) * q_exp + 1) := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  set B := Φ.solSet (nbrTwoBase Φ 𝒞 T)
  have hBne : B.Nonempty := Finset.card_pos.mp (hpos _ Finset.sdiff_subset)
  have hdepE : DependsOnlyOn E W := by
    intro σ τ heq
    simp only [E, treeEvent, Finset.mem_inter, CSPFormula.mem_allViolSet_iff,
      CSPFormula.mem_solSet_iff]
    have hagree : ∀ c ∈ T ∪ freeOne Φ 𝒞 c₀ T, Φ.satisfies c σ = Φ.satisfies c τ := fun c hc => by
      simp only [CSPFormula.satisfies]; congr 1; ext ⟨v, hv⟩
      exact heq v (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [← hagree c (Finset.mem_union_left _ hc)]; exact h1 c hc
    · rw [← hagree c (Finset.mem_union_right _ hc)]; exact h2 c hc
    · rw [hagree c (Finset.mem_union_left _ hc)]; exact h1 c hc
    · rw [hagree c (Finset.mem_union_right _ hc)]; exact h2 c hc
  have hdepB : DependsOnlyOn B (Finset.univ \ W) := by
    intro σ τ heq
    simp only [B, CSPFormula.mem_solSet_iff]
    have hagree : ∀ c ∈ nbrTwoBase Φ 𝒞 T, Φ.satisfies c σ = Φ.satisfies c τ := fun c hc => by
      simp only [CSPFormula.satisfies]; congr 1; ext ⟨v, hv⟩
      have hnotW : v ∉ W := Finset.disjoint_right.mp
        (disjoint_vblSet_of_not_inclNbrTwo Φ hT) (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
      exact heq v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnotW⟩)
    constructor <;> intro h c hc
    · rw [← hagree c hc]; exact h c hc
    · rw [hagree c hc]; exact h c hc
  set q_exp : ℝ := ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
    (∏ c ∈ T, Φ.violProb c) / uniformProb E
  have hq0 : 0 ≤ q_exp := by
    dsimp [q_exp]
    have h1 : 0 ≤ ∑ c ∈ T, (Φ.violProb c)⁻¹ :=
      Finset.sum_nonneg fun c _ => inv_nonneg.mpr (uniformProb_nonneg _)
    have h2 : 0 ≤ ∏ c ∈ T, Φ.violProb c :=
      Finset.prod_nonneg fun c _ => uniformProb_nonneg _
    have h3 : 0 ≤ uniformProb E := uniformProb_nonneg _
    positivity
  have : Nonempty {σ : Assignment V Q // σ ∈ E} := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  set m : ℕ := Nat.floor (max 0 q_exp)
  set frac : ℝ := max 0 q_exp - (m : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le (le_max_left _ _))
  have hfrac1 : frac ≤ 1 := by
    have := Nat.lt_floor_add_one (max 0 q_exp); dsimp [frac]; linarith
  let pFrac : ℝ≥0∞ := ENNReal.ofReal frac
  let bernPMF : PMF Bool :=
    PMF.ofFintype (fun b : Bool => cond b pFrac (1 - pFrac)) (by
      rw [Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]
      exact add_tsub_cancel_of_le
        (by simpa only [pFrac, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfrac1))
  let qPMF : PMF ℕ := bernPMF.map (fun b => if b then m + 1 else m)
  have hqPMF_exp : pmfExp qPMF (fun q => (q : ℝ)) = q_exp := by
    rw [(pmfExp_map_nonneg bernPMF (fun b : Bool => if b then m + 1 else m)
      (f := fun q => (q : ℝ)) (fun _ => Nat.cast_nonneg _) Summable.of_finite).2]
    unfold pmfExp; rw [tsum_fintype, Fintype.sum_bool]
    simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true, bernPMF,
      PMF.ofFintype_apply, Bool.cond_true, Bool.cond_false]
    have h1 : pFrac.toReal = frac := ENNReal.toReal_ofReal hfrac0
    have h2 : (1 - pFrac).toReal = 1 - frac := by
      rw [ENNReal.toReal_sub_of_le
        (by simpa only [pFrac, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfrac1)
        ENNReal.one_ne_top, ENNReal.toReal_one, h1]
    rw [h1, h2]; push_cast; dsimp [frac]; rw [max_eq_right hq0]; ring
  have hqPMF_zero : ∀ n : ℕ, n ∉ ({m, m + 1} : Finset ℕ) → qPMF n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [qPMF, PMF.map_apply]
    rw [tsum_bool]
    simp [hn.1, hn.2]
  have hqPMF_summ : ∀ g : ℕ → ℝ, Summable (fun n => (qPMF n).toReal * g n) := fun g =>
    summable_of_ne_finset_zero (s := {m, m + 1}) fun n hn => by simp [hqPMF_zero n hn]
  let mkOut : Assignment V Q → Assignment V Q → ℕ → Assignment V Q × ℕ × ℕ :=
    fun X σ q => (patchAssign W σ X, q, (Φ.maxWidth 𝒞 + 1) * q + 1)
  have hdef : ∀ X, localCondDrawPMF Φ 𝒞 c₀ T X =
      (uniformPMF {σ : Assignment V Q // σ ∈ E}).bind fun σ =>
        qPMF.map (mkOut X σ.1) := fun X => by
    unfold localCondDrawPMF; dsimp only; rw [dite_eq_left hE]
  refine ⟨?_, ?_⟩
  · intro Y
    have hprob_X : ∀ X : Assignment V Q,
        pmfProb (localCondDrawPMF Φ 𝒞 c₀ T X) (fun s => s.1 = Y) =
        ((E.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (E.card : ℝ) := fun X => by
      rw [hdef X, pmfProb_eq_pmfExp]
      have hb := pmfExp_bind_nonneg (uniformPMF {σ : Assignment V Q // σ ∈ E})
        (fun σ => qPMF.map (mkOut X σ.1))
        (h := fun s => if s.1 = Y then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
        (fun σ => (pmfExp_map_nonneg qPMF (mkOut X σ.1)
          (f := fun s => if s.1 = Y then (1 : ℝ) else 0)
          (fun _ => by split_ifs <;> norm_num) (hqPMF_summ _)).1)
        Summable.of_finite
      rw [hb.2]
      have hin : ∀ σ : {σ : Assignment V Q // σ ∈ E},
          pmfExp (qPMF.map (mkOut X σ.1)) (fun s => if s.1 = Y then (1 : ℝ) else 0) =
          if patchAssign W σ.1 X = Y then (1 : ℝ) else 0 := fun σ => by
        rw [(pmfExp_map_nonneg qPMF (mkOut X σ.1)
          (f := fun s => if s.1 = Y then (1 : ℝ) else 0)
          (fun _ => by split_ifs <;> norm_num) (hqPMF_summ _)).2]
        unfold pmfExp; simp only [Function.comp_apply, mkOut]
        by_cases h : patchAssign W σ.1 X = Y <;> simp [h, pmf_toReal_tsum]
      change pmfExp (uniformPMF _) _ = _
      simp_rw [hin]
      rw [← pmfProb_eq_pmfExp, pmfProb_uniformOfFintype, Fintype.card_coe]
      congr 2
      refine Finset.card_bij (fun σ _ => σ.1)
        (fun σ hσ => Finset.mem_filter.mpr ⟨σ.2, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩, rfl⟩)
    simp_rw [hprob_X]
    have hfilt : ∑ X : Assignment V Q, Φ.solMeasure (nbrTwoBase Φ 𝒞 T) X *
          (((E.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (E.card : ℝ)) =
        ∑ X ∈ B, ((B.card : ℝ)⁻¹ *
          (((E.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) / (E.card : ℝ))) := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun X hX => by
          simp [CSPFormula.solMeasure, CSPFormula.partitionFun, B, hX, one_div]
      · intro X _ hXB; simp [CSPFormula.solMeasure, B, hXB]
    rw [hfilt, patch_forward_transport hdepE hdepB hE hBne Y]; rfl
  · intro X
    rw [hdef X]
    have hq_b := pmfExp_bind_nonneg (uniformPMF {σ : Assignment V Q // σ ∈ E})
      (fun σ => qPMF.map (mkOut X σ.1))
      (h := fun s : Assignment V Q × ℕ × ℕ => (s.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun σ => (pmfExp_map_nonneg qPMF (mkOut X σ.1)
        (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hqPMF_summ _)).1)
      Summable.of_finite
    have ht_b := pmfExp_bind_nonneg (uniformPMF {σ : Assignment V Q // σ ∈ E})
      (fun σ => qPMF.map (mkOut X σ.1))
      (h := fun s : Assignment V Q × ℕ × ℕ => (s.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun σ => (pmfExp_map_nonneg qPMF (mkOut X σ.1)
        (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hqPMF_summ _)).1)
      Summable.of_finite
    refine ⟨hq_b.1, ?_, ht_b.1, ?_⟩
    · unfold pmfExpQueries; rw [hq_b.2]
      have hin : ∀ σ : {σ : Assignment V Q // σ ∈ E},
          pmfExp (qPMF.map (mkOut X σ.1))
            (fun s : Assignment V Q × ℕ × ℕ => (s.2.1 : ℝ)) = q_exp := fun σ => by
        rw [(pmfExp_map_nonneg qPMF (mkOut X σ.1)
          (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.1 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hqPMF_summ _)).2]
        exact hqPMF_exp
      simp_rw [hin]; unfold pmfExp; rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
    · unfold pmfExpSteps; rw [ht_b.2]
      have hin : ∀ σ : {σ : Assignment V Q // σ ∈ E},
          pmfExp (qPMF.map (mkOut X σ.1))
            (fun s : Assignment V Q × ℕ × ℕ => (s.2.2 : ℝ)) =
            ((Φ.maxWidth 𝒞 : ℝ) + 1) * q_exp + 1 := fun σ => by
        rw [(pmfExp_map_nonneg qPMF (mkOut X σ.1)
          (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.2 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hqPMF_summ _)).2]
        unfold pmfExp; simp only [Function.comp_apply, mkOut]
        have heq : (fun q : ℕ => (qPMF q).toReal * (((Φ.maxWidth 𝒞 + 1) * q + 1 : ℕ) : ℝ)) =
            fun q => ((Φ.maxWidth 𝒞 : ℝ) + 1) * ((qPMF q).toReal * (q : ℝ)) + (qPMF q).toReal := by
          ext q; push_cast; ring
        have hmul_summ : Summable
            (fun q : ℕ => ((Φ.maxWidth 𝒞 : ℝ) + 1) * ((qPMF q).toReal * (q : ℝ))) :=
          (hqPMF_summ (fun q => (q : ℝ))).mul_left _
        rw [heq, hmul_summ.tsum_add (pmf_toReal_summable _), tsum_mul_left, pmf_toReal_tsum]
        exact congrArg (fun v => ((Φ.maxWidth 𝒞 : ℝ) + 1) * v + 1) hqPMF_exp
      simp_rw [hin]; unfold pmfExp; rw [tsum_mul_right, pmf_toReal_tsum, one_mul]

/-- Exact reverse transport `ν_T → μ_{𝒟_0^T}` and deterministic cost of `localUnifRedrawPMF`. -/
theorem localUnifRedrawPMF_spec (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) :
    (∀ Y : Assignment V Q,
      ∑ X : Assignment V Q, treeCondMeasure Φ 𝒞 c₀ T X *
        pmfProb (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun s => s.1 = Y) =
      Φ.solMeasure (nbrTwoBase Φ 𝒞 T) Y) ∧
    (∀ X : Assignment V Q,
      Summable (fun z => (localUnifRedrawPMF Φ 𝒞 c₀ T X z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (localUnifRedrawPMF Φ 𝒞 c₀ T X) = 0 ∧
      Summable (fun z => (localUnifRedrawPMF Φ 𝒞 c₀ T X z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (localUnifRedrawPMF Φ 𝒞 c₀ T X) =
        (((Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1 : ℕ) : ℝ)) := by
  set W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  set E := treeEvent Φ 𝒞 c₀ T
  set B := Φ.solSet (nbrTwoBase Φ 𝒞 T)
  have hBne : B.Nonempty := Finset.card_pos.mp (hpos _ Finset.sdiff_subset)
  have hdepE : DependsOnlyOn E W := by
    intro σ τ heq
    simp only [E, treeEvent, Finset.mem_inter, CSPFormula.mem_allViolSet_iff,
      CSPFormula.mem_solSet_iff]
    have hagree : ∀ c ∈ T ∪ freeOne Φ 𝒞 c₀ T, Φ.satisfies c σ = Φ.satisfies c τ := fun c hc => by
      simp only [CSPFormula.satisfies]; congr 1; ext ⟨v, hv⟩
      exact heq v (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [← hagree c (Finset.mem_union_left _ hc)]; exact h1 c hc
    · rw [← hagree c (Finset.mem_union_right _ hc)]; exact h2 c hc
    · rw [hagree c (Finset.mem_union_left _ hc)]; exact h1 c hc
    · rw [hagree c (Finset.mem_union_right _ hc)]; exact h2 c hc
  have hdepB : DependsOnlyOn B (Finset.univ \ W) := by
    intro σ τ heq
    simp only [B, CSPFormula.mem_solSet_iff]
    have hagree : ∀ c ∈ nbrTwoBase Φ 𝒞 T, Φ.satisfies c σ = Φ.satisfies c τ := fun c hc => by
      simp only [CSPFormula.satisfies]; congr 1; ext ⟨v, hv⟩
      have hnotW : v ∉ W := Finset.disjoint_right.mp
        (disjoint_vblSet_of_not_inclNbrTwo Φ hT) (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
      exact heq v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnotW⟩)
    constructor <;> intro h c hc
    · rw [← hagree c hc]; exact h c hc
    · rw [hagree c hc]; exact h c hc
  refine ⟨?_, ?_⟩
  · intro Y
    have hprob_X : ∀ X : Assignment V Q,
        pmfProb (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun s => s.1 = Y) =
        ((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ) := fun X => by
      rw [pmfProb_eq_pmfExp]; unfold localUnifRedrawPMF
      rw [(pmfExp_map_nonneg (uniformPMF (Assignment V Q))
        (fun σ => (patchAssign W σ X, 0,
          (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1))
        (f := fun s : Assignment V Q × ℕ × ℕ => if s.1 = Y then (1 : ℝ) else 0)
        (fun _ => by split_ifs <;> norm_num) Summable.of_finite).2]
      change pmfExp (uniformPMF (Assignment V Q))
        (fun σ => if patchAssign W σ X = Y then (1 : ℝ) else 0) = _
      rw [← pmfProb_eq_pmfExp]
      exact pmfProb_uniformOfFintype (fun σ => patchAssign W σ X = Y)
    simp_rw [hprob_X]
    have hfilt : ∑ X : Assignment V Q, treeCondMeasure Φ 𝒞 c₀ T X *
          (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
            (Fintype.card (Assignment V Q) : ℝ)) =
        ∑ X ∈ E ∩ B, (((E ∩ B).card : ℝ)⁻¹ *
          (((Finset.univ.filter (fun σ => patchAssign W σ X = Y)).card : ℝ) /
            (Fintype.card (Assignment V Q) : ℝ))) := by
      rw [← Finset.sum_subset (Finset.subset_univ (E ∩ B))]
      · refine Finset.sum_congr rfl fun X hX => by simp [treeCondMeasure, E, B, hX]
      · intro X _ hX; simp [treeCondMeasure, E, B, hX]
    rw [hfilt, patch_reverse_transport hdepE hdepB hE hBne Y]
    simp [CSPFormula.solMeasure, CSPFormula.partitionFun, B, one_div]
  · intro X
    have hq := pmfExp_map_nonneg (uniformPMF (Assignment V Q))
      (fun σ => (patchAssign W σ X, 0,
        (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1))
      (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) Summable.of_finite
    have ht := pmfExp_map_nonneg (uniformPMF (Assignment V Q))
      (fun σ => (patchAssign W σ X, 0,
        (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) * T.card + 1))
      (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) Summable.of_finite
    refine ⟨hq.1, ?_, ht.1, ?_⟩
    · unfold pmfExpQueries localUnifRedrawPMF; rw [hq.2]; unfold pmfExp; simp
    · unfold pmfExpSteps localUnifRedrawPMF; rw [ht.2]; unfold pmfExp
      simp only [Function.comp_apply]; rw [tsum_mul_right, pmf_toReal_tsum, one_mul]

/-- Weighted local-draw query cancellation (`main.tex:2507-2513`):
`∑_{T : E_T ≠ ∅} w_T * E[queries of localCondDraw T] ≤ 3`. -/
theorem sum_treeWeight_mul_localCondDraw_queries [Finite C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      treeWeight Φ 𝒞 c₀ T *
        (if (treeEvent Φ 𝒞 c₀ T).Nonempty then
          ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
            (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)
        else 0) ≤ 3 := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  have hp_nn : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨hpΓ, hp_lt, hH_lt, _, _⟩ := lemma17_constants hp_nn hD hLLL.lll
  change p * ((D : ℝ) + 1) ^ 2 < 1 / 10.87 at hpΓ
  change H < 9 / 8 at hH_lt
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  -- Bound each `T`-term by `|T| * p^{|T| - 1} * H^{|T|} + (D + 1) * |T| * (p * H)^{|T|}`.
  have hterm : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      treeWeight Φ 𝒞 c₀ T *
        (if (treeEvent Φ 𝒞 c₀ T).Nonempty then
          ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
            (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)
        else 0) ≤
      (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card +
        ((D : ℝ) + 1) * (T.card : ℝ) * (p * H) ^ T.card := by
    intro T hT
    have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
    by_cases hE : (treeEvent Φ 𝒞 c₀ T).Nonempty
    · simp only [hE, ↓reduceIte]
      have hEpos : 0 < uniformProb (treeEvent Φ 𝒞 c₀ T) := by
        unfold uniformProb
        exact div_pos (by exact_mod_cast Finset.card_pos.mpr hE)
          (by exact_mod_cast Fintype.card_pos (α := Assignment V Q))
      -- Bound the reciprocal product `∏_i (1 - r_i)⁻¹ ≤ H^{|T|}`.
      have hinv_ge1 : 1 ≤ (1 - 1.2 * p)⁻¹ := by
        rw [one_le_inv₀ h1m12p]; linarith [hLLL.p_nonneg]
      have hrec_le : ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ H ^ T.card := by
        calc _ ≤ ∏ _i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, (1 - 1.2 * p)⁻¹ :=
              Finset.prod_le_prod₀ (fun i _ => by
                have h𝒟ᵢ := (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans
                  (Finset.erase_subset _ _)
                have hdᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i
                have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ) hdᵢ
                exact inv_nonneg.mpr (by linarith [hmb.2]))
              (fun i _ => by
                have h𝒟ᵢ := (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans
                  (Finset.erase_subset _ _)
                have hdᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i
                have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ) hdᵢ
                exact inv_anti₀ h1m12p (by linarith [hmb.2]))
          _ = ((1 - 1.2 * p)⁻¹) ^ (nbrTwoList Φ 𝒞 c₀ T).length := by simp
          _ ≤ ((1 - 1.2 * p)⁻¹) ^ ((D + 1) ^ 2 * T.card) :=
              pow_le_pow_right₀ hinv_ge1 (nbrTwoList_length_le Φ hLLL.depDeg_le hT)
          _ = H ^ T.card := by rw [pow_mul, hH_eq, inv_pow]
      -- Cancel `uniformProb (treeEvent T)`.
      have hcancel : treeWeight Φ 𝒞 c₀ T *
            (((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
              (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)) =
          (((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
            (∏ c ∈ T, Φ.violProb c)) *
          (∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹) := by
        unfold treeWeight; field_simp [ne_of_gt hEpos]
      rw [hcancel]
      -- Cancel each `(Φ.violProb c)⁻¹` against `∏ u ∈ T, Φ.violProb u`.
      have hsum_cancel : (∑ c ∈ T, (Φ.violProb c)⁻¹) * (∏ u ∈ T, Φ.violProb u) ≤
          (T.card : ℝ) * p ^ (T.card - 1) := by
        rw [Finset.sum_mul]
        calc _ ≤ ∑ _c ∈ T, p ^ (T.card - 1) := by
              refine Finset.sum_le_sum fun c hcT => ?_
              have hc_pos : 0 < Φ.violProb c := by
                rcases hE with ⟨σ, hσ⟩
                have hv := (CSPFormula.mem_allViolSet_iff Φ T σ).mp
                  (Finset.mem_inter.mp hσ).1 c hcT
                have hcard : 0 < (Φ.violSet c).card :=
                  Finset.card_pos.mpr ⟨σ, (CSPFormula.mem_violSet_iff Φ c σ).mpr hv⟩
                unfold CSPFormula.violProb uniformProb
                exact div_pos (Nat.cast_pos.mpr hcard)
                  (by exact_mod_cast Fintype.card_pos (α := Assignment V Q))
              rw [← Finset.mul_prod_erase T (fun u => Φ.violProb u) hcT, ← mul_assoc,
                inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
              calc ∏ u ∈ T.erase c, Φ.violProb u ≤ ∏ _u ∈ T.erase c, p :=
                    Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
                      (fun u hu => hLLL.violProb_le u (hT'.1 (Finset.mem_of_mem_erase hu)))
                _ = p ^ (T.erase c).card := by simp
                _ = p ^ (T.card - 1) := by rw [Finset.card_erase_of_mem hcT]
          _ = (T.card : ℝ) * p ^ (T.card - 1) := by simp
      have hfree_term : ((freeOne Φ 𝒞 c₀ T).card : ℝ) * (∏ u ∈ T, Φ.violProb u) ≤
          ((D : ℝ) + 1) * (T.card : ℝ) * p ^ T.card := by
        have hF : (freeOne Φ 𝒞 c₀ T).card ≤ (D + 1) * T.card := by
          have h1 := card_freeOne_le Φ hD hLLL.depDeg_le hT
          have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩
          have hD1 : (D - 1) * T.card ≤ D * T.card := Nat.mul_le_mul_right _ (Nat.sub_le D 1)
          nlinarith
        have hprod_p : ∏ u ∈ T, Φ.violProb u ≤ p ^ T.card := by
          calc _ ≤ ∏ _u ∈ T, p := Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
                (fun u hu => hLLL.violProb_le u (hT'.1 hu))
            _ = p ^ T.card := by simp
        have hFcast : ((freeOne Φ 𝒞 c₀ T).card : ℝ) ≤ ((D : ℝ) + 1) * (T.card : ℝ) := by
          exact_mod_cast hF
        exact mul_le_mul hFcast hprod_p (Finset.prod_nonneg fun _ _ => uniformProb_nonneg _)
          (by positivity)
      have hLHS_le : ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
            (∏ u ∈ T, Φ.violProb u) ≤
          (T.card : ℝ) * p ^ (T.card - 1) + ((D : ℝ) + 1) * (T.card : ℝ) * p ^ T.card := by
        rw [add_mul]; linarith
      have hrec_nn : 0 ≤ ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ :=
        Finset.prod_nonneg fun i _ => by
          have h𝒟ᵢ := (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans
            (Finset.erase_subset _ _)
          have hdᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i
          have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ) hdᵢ
          exact inv_nonneg.mpr (by linarith [hmb.2])
      have h1 := mul_le_mul hLHS_le hrec_le hrec_nn (by positivity)
      refine h1.trans_eq ?_; rw [mul_pow]; ring
    · simp only [hE, ↓reduceIte, mul_zero]; positivity
  -- Sum over `T ∈ Φ.twoTrees 𝒞 c₀`.
  calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          ((T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card +
            ((D : ℝ) + 1) * (T.card : ℝ) * (p * H) ^ T.card) := Finset.sum_le_sum hterm
    _ = (∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card) +
        ((D : ℝ) + 1) * ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun T _ => by ring
    _ ≤ (7 / 5) * H + ((D : ℝ) + 1) * ((7 / 5) * p * H) := by
        refine add_le_add ?_
          (mul_le_mul_of_nonneg_left (sum_card_mul_pow_le Φ hLLL hD) (by positivity))
        by_cases hp0 : p = 0
        · -- When `p = 0`: only `T.card = 1` survives (at most `{c₀}`).
          have hsub :
              ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card ≤ H := by
            have honly1 : ∀ T ∈ Φ.twoTrees 𝒞 c₀, T ≠ {c₀} →
                (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card = 0 := by
              intro T hT hne
              have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
              have h2 : 2 ≤ T.card := by
                have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩
                by_contra hlt; push Not at hlt
                have hcard1 : T.card = 1 := by omega
                obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
                have ha : c₀ = a := Finset.mem_singleton.mp hT'.2.1
                exact hne (by subst ha; rfl)
              rw [hp0, zero_pow (by omega : T.card - 1 ≠ 0)]; ring
            by_cases hmem : ({c₀} : Finset C) ∈ Φ.twoTrees 𝒞 c₀
            · rw [Finset.sum_eq_single {c₀} honly1 (fun h => absurd hmem h)]
              simp
            · rw [Finset.sum_eq_zero fun T hT => honly1 T hT (fun h => hmem (h ▸ hT))]
              exact hH_pos.le
          linarith
        · have hp_pos : 0 < p := lt_of_le_of_ne hLLL.p_nonneg (Ne.symm hp0)
          have hmul : p * ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card =
              ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT => ?_
            have hT1 : 1 ≤ T.card :=
              Finset.card_pos.mpr ⟨c₀, ((mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT).2.1⟩
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hT1
            rw [hm, Nat.add_sub_cancel, mul_pow, pow_succ']; ring
          have hle : ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card ≤ (7 / 5) * p * H :=
            sum_card_mul_pow_le (c₀ := c₀) Φ hLLL hD
          rw [← hmul] at hle
          nlinarith
    _ ≤ 3 := by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
        have hpD1 : p * ((D : ℝ) + 1) ≤ p * ((D : ℝ) + 1) ^ 2 := by
          have : (D : ℝ) + 1 ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left this hLLL.p_nonneg
        nlinarith [hpΓ, hH_lt]

end LocalTransports

/-! ### 3. Sequential Composition of Costed Markov Kernels (`seqKernel`) -/

section SeqKernel

/-- Apply a list of costed Markov kernels sequentially to an input `x : α`. -/
@[expose] noncomputable def seqKernel {α : Type*} :
    List (α → CostedPMF α) → α → CostedPMF α
  | [], x => costPure x
  | K :: rest, x => costBind (K x) (seqKernel rest)

/-- Exact distribution transport and additive expected query/step cost along a chain of laws
`μ₀ → μ₁ → ... → μ_m` for `seqKernel`. -/
theorem seqKernel_transport {α : Type*} [Fintype α]
    (L : List (α → CostedPMF α)) (laws : Fin (L.length + 1) → PMF α)
    (Q_b T_b : Fin L.length → ℝ)
    (hstep : ∀ i : Fin L.length,
      (∀ y : α, ∑ x : α, (laws i.castSucc x).toReal *
          pmfProb ((L[i.1]'i.2) x) (fun s => s.1 = y) = (laws i.succ y).toReal) ∧
      (∀ x : α, Summable (fun z => ((L[i.1]'i.2) x z).toReal * (z.2.1 : ℝ)) ∧
        Summable (fun z => ((L[i.1]'i.2) x z).toReal * (z.2.2 : ℝ))) ∧
      (∑ x : α, (laws i.castSucc x).toReal * pmfExpQueries ((L[i.1]'i.2) x) ≤ Q_b i) ∧
      (∑ x : α, (laws i.castSucc x).toReal * pmfExpSteps ((L[i.1]'i.2) x) ≤ T_b i)) :
    (∀ y : α, ∑ x : α, (laws 0 x).toReal * pmfProb (seqKernel L x) (fun s => s.1 = y) =
      (laws (Fin.last L.length) y).toReal) ∧
    (∀ x : α, Summable (fun z => (seqKernel L x z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (seqKernel L x z).toReal * (z.2.2 : ℝ))) ∧
    (∑ x : α, (laws 0 x).toReal * pmfExpQueries (seqKernel L x) ≤ ∑ i : Fin L.length, Q_b i) ∧
    (∑ x : α, (laws 0 x).toReal * pmfExpSteps (seqKernel L x) ≤ ∑ i : Fin L.length, T_b i) := by
  classical
  induction L with
  | nil =>
    have hprob : ∀ x y : α,
        pmfProb (costPure x) (fun s => s.1 = y) = if x = y then 1 else 0 := fun x y => by
      rw [pmfProb_eq_pmfExp]; unfold pmfExp costPure; rw [tsum_eq_single (x, 0, 0)]
      · simp
      · intro s hs; simp [PMF.pure_apply, hs]
    have hq0 : ∀ x : α, Summable (fun z : α × ℕ × ℕ => (costPure x z).toReal * (z.2.1 : ℝ)) ∧
        pmfExpQueries (costPure x) = 0 := fun x => by
      refine ⟨summable_of_ne_finset_zero (s := {(x, 0, 0)}) fun s hs => by
          simp [costPure, PMF.pure_apply, show s ≠ (x, 0, 0) by simpa using hs], ?_⟩
      unfold pmfExpQueries pmfExp costPure; rw [tsum_eq_single (x, 0, 0)]
      · simp
      · intro s hs; simp [PMF.pure_apply, hs]
    have ht0 : ∀ x : α, Summable (fun z : α × ℕ × ℕ => (costPure x z).toReal * (z.2.2 : ℝ)) ∧
        pmfExpSteps (costPure x) = 0 := fun x => by
      refine ⟨summable_of_ne_finset_zero (s := {(x, 0, 0)}) fun s hs => by
          simp [costPure, PMF.pure_apply, show s ≠ (x, 0, 0) by simpa using hs], ?_⟩
      unfold pmfExpSteps pmfExp costPure; rw [tsum_eq_single (x, 0, 0)]
      · simp
      · intro s hs; simp [PMF.pure_apply, hs]
    refine ⟨fun y => by simp [seqKernel, hprob], fun x => ⟨(hq0 x).1, (ht0 x).1⟩,
      by simp [seqKernel, fun x => (hq0 x).2], by simp [seqKernel, fun x => (ht0 x).2]⟩
  | cons K rest ih =>
    have h0 :
        (∀ y : α, ∑ x : α, (laws 0 x).toReal * pmfProb (K x) (fun s => s.1 = y) =
          (laws (Fin.succ 0) y).toReal) ∧
        (∀ x : α, Summable (fun z => (K x z).toReal * (z.2.1 : ℝ)) ∧
          Summable (fun z => (K x z).toReal * (z.2.2 : ℝ))) ∧
        (∑ x : α, (laws 0 x).toReal * pmfExpQueries (K x) ≤ Q_b 0) ∧
        (∑ x : α, (laws 0 x).toReal * pmfExpSteps (K x) ≤ T_b 0) := hstep 0
    have htail := ih (fun i => laws i.succ) (fun i => Q_b i.succ) (fun i => T_b i.succ)
      (fun i => hstep i.succ)
    -- Per-`x` bind decompositions for `costBind (K x) (seqKernel rest)`.
    have hbind_x : ∀ x : α,
        (∀ y : α, pmfProb (costBind (K x) (seqKernel rest)) (fun s => s.1 = y) =
          ∑ w : α, pmfProb (K x) (fun s => s.1 = w) *
            pmfProb (seqKernel rest w) (fun s => s.1 = y)) ∧
        Summable (fun z => (costBind (K x) (seqKernel rest) z).toReal * (z.2.1 : ℝ)) ∧
        pmfExpQueries (costBind (K x) (seqKernel rest)) =
          pmfExpQueries (K x) +
            ∑ w : α, pmfProb (K x) (fun s => s.1 = w) * pmfExpQueries (seqKernel rest w) ∧
        Summable (fun z => (costBind (K x) (seqKernel rest) z).toReal * (z.2.2 : ℝ)) ∧
        pmfExpSteps (costBind (K x) (seqKernel rest)) =
          pmfExpSteps (K x) +
            ∑ w : α, pmfProb (K x) (fun s => s.1 = w) * pmfExpSteps (seqKernel rest w) := by
      intro x
      let shift : α × ℕ × ℕ → α × ℕ × ℕ → α × ℕ × ℕ :=
        fun s z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2)
      let f : α × ℕ × ℕ → CostedPMF α := fun s => addCost s.2.1 s.2.2 (seqKernel rest s.1)
      have hcollapse : ∀ g : α → ℝ,
          ∑' s : α × ℕ × ℕ, (K x s).toReal * g s.1 =
          ∑ w : α, pmfProb (K x) (fun s => s.1 = w) * g w := fun g => by
        have hpart : ∀ s : α × ℕ × ℕ,
            (K x s).toReal * g s.1 =
              ∑ w : α, ((K x s).toReal * (if s.1 = w then (1 : ℝ) else 0)) * g w := fun s => by
          rw [Finset.sum_eq_single s.1]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ s.1) h
        simp_rw [hpart]
        rw [Summable.tsum_finsetSum (fun w _ =>
          (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun s => by have := pmf_toReal_nonneg (K x) s; split_ifs <;> linarith)
            (pmf_toReal_summable _)).mul_right _)]
        refine Finset.sum_congr rfl fun w _ => by
          rw [tsum_mul_right, pmfProb_eq_pmfExp]; rfl
      have hsumm_g : ∀ g : α → ℝ, (∀ w, 0 ≤ g w) →
          Summable (fun s : α × ℕ × ℕ => (K x s).toReal * g s.1) := by
        intro g hg
        let M := Finset.univ.sup' ⟨x, Finset.mem_univ x⟩ g
        exact Summable.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hg _))
          (fun s => mul_le_mul_of_nonneg_left
            (Finset.le_sup' g (Finset.mem_univ s.1)) ENNReal.toReal_nonneg)
          ((pmf_toReal_summable _).mul_right M)
      have hq_nn : ∀ w : α, 0 ≤ pmfExpQueries (seqKernel rest w) := fun w =>
        tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have ht_nn : ∀ w : α, 0 ≤ pmfExpSteps (seqKernel rest w) := fun w =>
        tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have hq_in : ∀ s : α × ℕ × ℕ,
          Summable (fun z => (seqKernel rest s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) ∧
          pmfExp (f s) (fun z => (z.2.1 : ℝ)) =
            (s.2.1 : ℝ) + pmfExpQueries (seqKernel rest s.1) := fun s => by
        have heq : (fun z : α × ℕ × ℕ =>
              (seqKernel rest s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
            fun z => (seqKernel rest s.1 z).toReal * (z.2.1 : ℝ) +
              (s.2.1 : ℝ) * (seqKernel rest s.1 z).toReal := by ext z; push_cast; ring
        have hin : Summable
            (fun z : α × ℕ × ℕ => (seqKernel rest s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) := by
          rw [heq]; exact (htail.2.1 s.1).1.add ((pmf_toReal_summable _).mul_left _)
        have hm := pmfExp_map_nonneg (seqKernel rest s.1) (shift s)
          (f := fun z : α × ℕ × ℕ => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
        refine ⟨hin, ?_⟩
        change pmfExp ((seqKernel rest s.1).map (shift s)) _ = _
        rw [hm.2]; unfold pmfExpQueries pmfExp; simp only [Function.comp_apply, shift]
        rw [heq, (htail.2.1 s.1).1.tsum_add ((pmf_toReal_summable _).mul_left _),
          tsum_mul_left, pmf_toReal_tsum, mul_one]; ring
      have ht_in : ∀ s : α × ℕ × ℕ,
          Summable (fun z => (seqKernel rest s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) ∧
          pmfExp (f s) (fun z => (z.2.2 : ℝ)) =
            (s.2.2 : ℝ) + pmfExpSteps (seqKernel rest s.1) := fun s => by
        have heq : (fun z : α × ℕ × ℕ =>
              (seqKernel rest s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
            fun z => (seqKernel rest s.1 z).toReal * (z.2.2 : ℝ) +
              (s.2.2 : ℝ) * (seqKernel rest s.1 z).toReal := by ext z; push_cast; ring
        have hin : Summable
            (fun z : α × ℕ × ℕ => (seqKernel rest s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) := by
          rw [heq]; exact (htail.2.1 s.1).2.add ((pmf_toReal_summable _).mul_left _)
        have hm := pmfExp_map_nonneg (seqKernel rest s.1) (shift s)
          (f := fun z : α × ℕ × ℕ => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
        refine ⟨hin, ?_⟩
        change pmfExp ((seqKernel rest s.1).map (shift s)) _ = _
        rw [hm.2]; unfold pmfExpSteps pmfExp; simp only [Function.comp_apply, shift]
        rw [heq, (htail.2.1 s.1).2.tsum_add ((pmf_toReal_summable _).mul_left _),
          tsum_mul_left, pmf_toReal_tsum, mul_one]; ring
      have hq_b := pmfExp_bind_nonneg (K x) f (h := fun z : α × ℕ × ℕ => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _)
        (fun s => (pmfExp_map_nonneg (seqKernel rest s.1) (shift s)
          (f := fun z : α × ℕ × ℕ => (z.2.1 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hq_in s).1).1)
        (by
          simp_rw [(hq_in _).2]
          have : (fun s : α × ℕ × ℕ =>
                (K x s).toReal * ((s.2.1 : ℝ) + pmfExpQueries (seqKernel rest s.1))) =
              fun s => (K x s).toReal * (s.2.1 : ℝ) +
                (K x s).toReal * pmfExpQueries (seqKernel rest s.1) := by ext s; ring
          rw [this]
          exact (h0.2.1 x).1.add
            (hsumm_g (fun w => pmfExpQueries (seqKernel rest w)) hq_nn))
      have ht_b := pmfExp_bind_nonneg (K x) f (h := fun z : α × ℕ × ℕ => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _)
        (fun s => (pmfExp_map_nonneg (seqKernel rest s.1) (shift s)
          (f := fun z : α × ℕ × ℕ => (z.2.2 : ℝ))
          (fun _ => Nat.cast_nonneg _) (ht_in s).1).1)
        (by
          simp_rw [(ht_in _).2]
          have : (fun s : α × ℕ × ℕ =>
                (K x s).toReal * ((s.2.2 : ℝ) + pmfExpSteps (seqKernel rest s.1))) =
              fun s => (K x s).toReal * (s.2.2 : ℝ) +
                (K x s).toReal * pmfExpSteps (seqKernel rest s.1) := by ext s; ring
          rw [this]
          exact (h0.2.1 x).2.add
            (hsumm_g (fun w => pmfExpSteps (seqKernel rest w)) ht_nn))
      refine ⟨fun y => ?_, hq_b.1, ?_, ht_b.1, ?_⟩
      · rw [pmfProb_eq_pmfExp]; unfold costBind
        have hinner_prob : ∀ s : α × ℕ × ℕ,
            Summable (fun z : α × ℕ × ℕ =>
              (seqKernel rest s.1 z).toReal * (if z.1 = y then (1 : ℝ) else 0)) := fun s =>
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun z => by
              have := pmf_toReal_nonneg (seqKernel rest s.1) z
              split_ifs <;> linarith)
            (pmf_toReal_summable _)
        have hin : ∀ s : α × ℕ × ℕ,
            pmfExp (f s) (fun z => if z.1 = y then (1 : ℝ) else 0) =
              pmfProb (seqKernel rest s.1) (fun z => z.1 = y) := fun s => by
          change pmfExp ((seqKernel rest s.1).map (shift s)) _ = _
          rw [(pmfExp_map_nonneg (seqKernel rest s.1) (shift s)
            (f := fun z : α × ℕ × ℕ => if z.1 = y then (1 : ℝ) else 0)
            (fun _ => by split_ifs <;> norm_num) (hinner_prob s)).2]
          exact (pmfProb_eq_pmfExp _ _).symm
        have hp_b := pmfExp_bind_nonneg (K x) f
          (h := fun z : α × ℕ × ℕ => if z.1 = y then (1 : ℝ) else 0)
          (fun _ => by split_ifs <;> norm_num)
          (fun s => (pmfExp_map_nonneg (seqKernel rest s.1) (shift s)
            (f := fun z : α × ℕ × ℕ => if z.1 = y then (1 : ℝ) else 0)
            (fun _ => by split_ifs <;> norm_num) (hinner_prob s)).1)
          (by
            simp_rw [hin]
            exact hsumm_g (fun w => pmfProb (seqKernel rest w) (fun z => z.1 = y))
              fun w => pmfProb_nonneg _ _)
        rw [hp_b.2]; simp_rw [hin]; unfold pmfExp
        exact hcollapse (fun w => pmfProb (seqKernel rest w) (fun z => z.1 = y))
      · unfold pmfExpQueries costBind; rw [hq_b.2]; simp_rw [(hq_in _).2]; unfold pmfExp
        have : (fun s : α × ℕ × ℕ =>
              (K x s).toReal * ((s.2.1 : ℝ) + pmfExpQueries (seqKernel rest s.1))) =
            fun s => (K x s).toReal * (s.2.1 : ℝ) +
              (K x s).toReal * pmfExpQueries (seqKernel rest s.1) := by ext s; ring
        rw [this,
          (h0.2.1 x).1.tsum_add (hsumm_g (fun w => pmfExpQueries (seqKernel rest w)) hq_nn),
          hcollapse (fun w => pmfExpQueries (seqKernel rest w))]; rfl
      · unfold pmfExpSteps costBind; rw [ht_b.2]; simp_rw [(ht_in _).2]; unfold pmfExp
        have : (fun s : α × ℕ × ℕ =>
              (K x s).toReal * ((s.2.2 : ℝ) + pmfExpSteps (seqKernel rest s.1))) =
            fun s => (K x s).toReal * (s.2.2 : ℝ) +
              (K x s).toReal * pmfExpSteps (seqKernel rest s.1) := by ext s; ring
        rw [this,
          (h0.2.1 x).2.tsum_add (hsumm_g (fun w => pmfExpSteps (seqKernel rest w)) ht_nn),
          hcollapse (fun w => pmfExpSteps (seqKernel rest w))]; rfl
    refine ⟨fun y => ?_, fun x => ⟨(hbind_x x).2.1, (hbind_x x).2.2.2.1⟩, ?_, ?_⟩
    · simp only [seqKernel]
      simp_rw [(hbind_x _).1 y, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrew : ∑ w : α, ∑ x : α, (laws 0 x).toReal *
            (pmfProb (K x) (fun s => s.1 = w) * pmfProb (seqKernel rest w) (fun s => s.1 = y)) =
          ∑ w : α, (laws (Fin.succ 0) w).toReal *
            pmfProb (seqKernel rest w) (fun s => s.1 = y) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ∑ x : α, (laws 0 x).toReal *
              (pmfProb (K x) (fun s => s.1 = w) * pmfProb (seqKernel rest w) (fun s => s.1 = y)) =
            (∑ x : α, (laws 0 x).toReal * pmfProb (K x) (fun s => s.1 = w)) *
              pmfProb (seqKernel rest w) (fun s => s.1 = y) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, h0.1 w]
      rw [hrew]; exact htail.1 y
    · simp only [seqKernel]
      simp_rw [(hbind_x _).2.2.1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      have hrew : ∑ w : α, ∑ x : α, (laws 0 x).toReal *
            (pmfProb (K x) (fun s => s.1 = w) * pmfExpQueries (seqKernel rest w)) =
          ∑ w : α, (laws (Fin.succ 0) w).toReal * pmfExpQueries (seqKernel rest w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ∑ x : α, (laws 0 x).toReal *
              (pmfProb (K x) (fun s => s.1 = w) * pmfExpQueries (seqKernel rest w)) =
            (∑ x : α, (laws 0 x).toReal * pmfProb (K x) (fun s => s.1 = w)) *
              pmfExpQueries (seqKernel rest w) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, h0.1 w]
      have hQsum : ∑ i : Fin (K :: rest).length, Q_b i =
          Q_b 0 + ∑ i : Fin rest.length, Q_b i.succ := Fin.sum_univ_succ Q_b
      rw [hrew, hQsum]; linarith [h0.2.2.1, htail.2.2.1]
    · simp only [seqKernel]
      simp_rw [(hbind_x _).2.2.2.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      have hrew : ∑ w : α, ∑ x : α, (laws 0 x).toReal *
            (pmfProb (K x) (fun s => s.1 = w) * pmfExpSteps (seqKernel rest w)) =
          ∑ w : α, (laws (Fin.succ 0) w).toReal * pmfExpSteps (seqKernel rest w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ∑ x : α, (laws 0 x).toReal *
              (pmfProb (K x) (fun s => s.1 = w) * pmfExpSteps (seqKernel rest w)) =
            (∑ x : α, (laws 0 x).toReal * pmfProb (K x) (fun s => s.1 = w)) *
              pmfExpSteps (seqKernel rest w) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, h0.1 w]
      have hTsum : ∑ i : Fin (K :: rest).length, T_b i =
          T_b 0 + ∑ i : Fin rest.length, T_b i.succ := Fin.sum_univ_succ T_b
      rw [hrew, hTsum]; linarith [h0.2.2.2, htail.2.2.2]

end SeqKernel

end Papers.arxiv_2608_08616
