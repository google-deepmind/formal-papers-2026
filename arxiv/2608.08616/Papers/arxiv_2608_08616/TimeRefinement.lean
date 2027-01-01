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

import Mathlib.Tactic.Ring

/-!
# Changing the implementation of a random choice

A replacement must preserve all output probabilities. We compare its work on each
output event, since later branches may decide whether to repeat or return based on
that very output. This comparison is preserved by composition and unbounded loops,
including calls in loops with a zero-probability default.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

variable {α β σ : Type*}

/-- Cost weighted by a nonnegative function of the returned value. -/
@[expose] noncomputable def weightedWork (a b : ℝ≥0∞) (μ : CostedPMF α)
    (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : CostedOutcome α, μ z * ((a * z.queries + b * z.steps) * g z.val)

/-- A refined implementation preserves the output law, uses no more queries and
increases expected work by at most a factor of F, even on each output event. -/
structure TimeRefinement (F : ℕ) (μ ν : CostedPMF α) : Prop where
  law : ∀ g, costExp 0 0 ν g = costExp 0 0 μ g
  work : ∀ a b g, weightedWork a b ν g ≤ weightedWork a (b * F) μ g

lemma weightedWork_one (a b : ℝ≥0∞) (μ : CostedPMF α) :
    weightedWork a b μ (fun _ => 1) = costExp a b μ (fun _ => 0) := by
  simp only [weightedWork, costExp, mul_one, add_zero]

lemma weightedWork_pure (a b : ℝ≥0∞) (x : α) (g : α → ℝ≥0∞) :
    weightedWork a b (costPure x) g = 0 := by
  simp [weightedWork, costPure]

lemma weightedWork_addCost (a b : ℝ≥0∞) (q t : ℕ) (μ : CostedPMF α) (g : α → ℝ≥0∞) :
    weightedWork a b (addCost q t μ) g =
      (a * q + b * t) * costExp 0 0 μ g + weightedWork a b μ g := by
  rw [weightedWork, addCost, tsum_map_mul, costExp, weightedWork, ← ENNReal.tsum_mul_left,
    ← tsum_add]
  refine tsum_congr fun z => ?_
  push_cast
  ring

lemma weightedWork_bind (a b : ℝ≥0∞) (μ : CostedPMF α) (K : α → CostedPMF β)
    (g : β → ℝ≥0∞) :
    weightedWork a b (costBind μ K) g =
      weightedWork a b μ (fun x => costExp 0 0 (K x) g) +
        costExp 0 0 μ (fun x => weightedWork a b (K x) g) := by
  rw [weightedWork, costBind, tsum_bind_mul]
  refine Eq.trans (tsum_congr fun z => congrArg (fun y => μ z * y)
    (weightedWork_addCost a b z.queries z.steps (K z.val) g)) ?_
  simp only [mul_add, tsum_add, weightedWork, costExp, zero_mul, zero_add]

lemma weightedWork_mono (a b : ℝ≥0∞) (μ : CostedPMF α) {g h : α → ℝ≥0∞}
    (hh : ∀ x, g x ≤ h x) : weightedWork a b μ g ≤ weightedWork a b μ h :=
  tsum_le_tsum fun z => mul_le_mul' le_rfl (mul_le_mul' le_rfl (hh z.val))

namespace TimeRefinement

variable {F : ℕ} {μ ν : CostedPMF α} {K L : α → CostedPMF β}

lemma refl (hF : 1 ≤ F) (μ : CostedPMF α) : TimeRefinement F μ μ := by
  refine ⟨fun _ => rfl, fun a b g => tsum_le_tsum fun z => ?_⟩
  have h : b ≤ b * F := by
    simpa using mul_le_mul' (le_refl b) (Nat.cast_le.mpr hF : (↑(1 : ℕ) : ℝ≥0∞) ≤ F)
  exact mul_le_mul' le_rfl (mul_le_mul' (add_le_add le_rfl (mul_le_mul' h le_rfl)) le_rfl)

lemma pure (F : ℕ) (x : α) : TimeRefinement F (costPure x) (costPure x) :=
  ⟨fun _ => rfl, fun a b g => by rw [weightedWork_pure, weightedWork_pure]⟩

lemma bind (h : TimeRefinement F μ ν) (hk : ∀ x, TimeRefinement F (K x) (L x)) :
    TimeRefinement F (costBind μ K) (costBind ν L) := by
  constructor
  · intro g
    rw [costExp_costBind, costExp_costBind, h.law]
    exact costExp_congr _ _ _ fun x => (hk x).law _
  · intro a b g
    rw [weightedWork_bind, weightedWork_bind, h.law]
    refine add_le_add ?_ (costExp_mono _ _ _ fun x => (hk x).work _ _ _)
    simp_rw [(hk _).law]
    exact h.work _ _ _

lemma charge (h : TimeRefinement F μ ν) (hF : 1 ≤ F) (q t : ℕ) :
    TimeRefinement F (addCost q t μ) (addCost q t ν) := by
  constructor
  · intro g
    rw [costExp_addCost, costExp_addCost, h.law]
  · intro a b g
    rw [weightedWork_addCost, weightedWork_addCost, h.law]
    have hb : b ≤ b * F := by
      simpa using mul_le_mul' (le_refl b) (Nat.cast_le.mpr hF : (↑(1 : ℕ) : ℝ≥0∞) ≤ F)
    exact add_le_add (mul_le_mul' (add_le_add le_rfl (mul_le_mul' hb le_rfl)) le_rfl)
      (h.work _ _ _)

lemma map (h : TimeRefinement F μ ν) (hF : 1 ≤ F) (dt : ℕ) (f : α → β) :
    TimeRefinement F (costMap dt f μ) (costMap dt f ν) := by
  have eq (M : CostedPMF α) :
      costMap dt f M = addCost 0 dt (costBind M (fun x => costPure (f x))) := by
    simp only [costBind, costPure, addCost, zero_add, ← PMF.bind_pure_comp,
      costMap, Function.comp_def, PMF.bind_bind, PMF.pure_bind, add_zero]
  rw [eq, eq]
  exact (h.bind fun x => pure F (f x)).charge hF _ _

lemma prob (h : TimeRefinement F μ ν) (P : α → Prop) :
    pmfProb ν (fun z => P z.val) = pmfProb μ (fun z => P z.val) := by
  classical
  rw [pmfProb_eq_costExp, pmfProb_eq_costExp, h.law]

theorem cost (h : TimeRefinement F μ ν) (hc : HasFiniteCost μ) :
    HasFiniteCost ν ∧ pmfExpQueries ν ≤ pmfExpQueries μ ∧
      pmfExpSteps ν ≤ (F : ℝ) * pmfExpSteps μ := by
  have hq := h.work 1 0 (fun _ => 1)
  have ht := h.work 0 1 (fun _ => 1)
  rw [weightedWork_one, weightedWork_one, zero_mul, hc.costExp_queries] at hq
  rw [weightedWork_one, weightedWork_one, one_mul, costExp_eq_weighted 0 (F : ℝ≥0∞) μ,
    zero_mul, zero_add,
    costExp_zero_const, add_zero, hc.costExp_steps, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at ht
  exact ⟨hasFiniteCost_of_costExp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht),
    pmfExpQueries_le_of_costExp_le (pmfExpQueries_nonneg _) hq,
    pmfExpSteps_le_of_costExp_le (mul_nonneg (Nat.cast_nonneg _) (pmfExpSteps_nonneg _)) ht⟩

variable {step body : σ → CostedPMF (α ⊕ σ)}

lemma fuel (h : ∀ s, TimeRefinement F (step s) (body s)) (n : ℕ) (s : σ) :
    TimeRefinement F (loopFuel step n s) (loopFuel body n s) := by
  induction n generalizing s with
  | zero => exact pure _ _
  | succ n ih =>
    rw [loopFuel, loopFuel]
    refine (h s).bind fun z => ?_
    cases z with
    | inl x => exact pure _ _
    | inr y => exact ih y

end TimeRefinement

/-- The finite-horizon expansion, with a separate term for nonterminating trajectories. -/
lemma loopPayoff (dflt : α) (step : σ → CostedPMF (α ⊕ σ)) (s : σ)
    (f : CostedOutcome α → ℝ≥0∞) :
    ∑' z, loopPMF dflt step s z * f z =
      (⨆ n, ∑' z, loopFuel step n s z *
        (z.val.elim 0 fun x => f ⟨x, z.queries, z.steps⟩)) +
      (⨅ n, loopRunning step n s) * f ⟨dflt, 0, 0⟩ := by
  classical
  have hf (z : CostedOutcome α) : loopPMF dflt step s z = (⨆ n, loopWeight step n s z) +
      if z = ⟨dflt, 0, 0⟩ then ⨅ n, loopRunning step n s else 0 := rfl
  simp_rw [hf, add_mul, ENNReal.iSup_mul, ite_mul, zero_mul]
  rw [tsum_add, tsum_ite_eq, tsum_iSup_of_monotone
    (f := fun n z => loopWeight step n s z * f z)
    (fun z _ _ h => mul_le_mul' (loopWeight_mono step s z h) le_rfl)]
  congr 1
  refine iSup_congr fun n => ?_
  rw [tsum_loopWeight_mul]
  exact tsum_congr fun z => by cases z with | mk x q t => cases x <;> rfl

lemma weightedWork_loop (a b : ℝ≥0∞) (dflt : α) (step : σ → CostedPMF (α ⊕ σ)) (s : σ)
    (g : α → ℝ≥0∞) :
    weightedWork a b (loopPMF dflt step s) g =
      ⨆ n, weightedWork a b (loopFuel step n s) (fun o => o.elim 0 g) := by
  rw [weightedWork, loopPayoff]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine iSup_congr fun n => tsum_congr fun z => ?_
  rcases z with ⟨_ | x, q, t⟩ <;> simp

lemma loopOutput (dflt : α) (step : σ → CostedPMF (α ⊕ σ)) (s : σ) (g : α → ℝ≥0∞) :
    costExp 0 0 (loopPMF dflt step s) g =
      (⨆ n, costExp 0 0 (loopFuel step n s) (fun o => o.elim 0 g)) +
        (⨅ n, loopRunning step n s) * g dflt := by
  simp only [costExp, zero_mul, zero_add]
  rw [loopPayoff]

namespace TimeRefinement

variable {F : ℕ} {step body : σ → CostedPMF (α ⊕ σ)}

theorem loop (h : ∀ s, TimeRefinement F (step s) (body s)) (dflt : α) (s : σ) :
    TimeRefinement F (loopPMF dflt step s) (loopPMF dflt body s) := by
  constructor
  · intro g
    rw [loopOutput, loopOutput]
    simp_rw [loopRunning, (fuel h _ _).law]
  · intro a b g
    rw [weightedWork_loop, weightedWork_loop]
    exact iSup_mono fun n => (fuel h n s).work _ _ _

theorem reject {μ ν : CostedPMF (Option α)} (h : TimeRefinement F μ ν)
    (hF : 1 ≤ F) (dflt : α) :
    TimeRefinement F (rejectLoop dflt μ) (rejectLoop dflt ν) :=
  loop (fun _ => h.map hF _ _) _ _

end TimeRefinement

end Papers.arxiv_2608_08616
