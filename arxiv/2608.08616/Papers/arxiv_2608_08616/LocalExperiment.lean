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

public import Papers.arxiv_2608_08616.ConstraintOps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local configurations of Algorithm 5 (Section 6.3.1)

A trial draws precisely the scope of one constraint and evaluates it once. A violation stops
the loop immediately. On satisfaction a fair bit decides whether to repeat. The returned
configuration includes the test result, so that neither tree construction nor the later
satisfaction checks need to query that configuration again.

The analytic weight on full assignments is used only to describe the marginal on a scope.
Coordinates outside that scope are scratch storage.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Single round of the local experiment. On a violation the last step returns the configuration,
and on satisfaction it draws the repeat bit. -/
@[expose] noncomputable def localExpTrial (Φ : CSPFormula V Q C) (c : C)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Bool × Assignment V Q)) :=
  costBind (drawChecked Φ c (blankAssign V Q) redraw) fun z =>
    if z.1 then addCost 0 1 (costPure (some z))
    else costMap 0 (fun again => if again then none else some z) fairBit

/-- Generate a local configuration on demand, paying for all failed trials. -/
@[expose] noncomputable def localExpPMF (Φ : CSPFormula V Q C) (c : C)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Bool × Assignment V Q) :=
  rejectLoop (false, blankAssign V Q) (localExpTrial Φ c redraw)

/-- What a scope draw from a hypothetical full product sample reveals. -/
@[expose] noncomputable def localObservation (Φ : CSPFormula V Q C) (c : C)
    (σ : Assignment V Q) : Bool × Assignment V Q :=
  (Φ.violates c σ, patchAssign (Φ.vbl c) σ (blankAssign V Q))

/-- Analytical single-constraint weight, including the uniform extensions outside the scope. -/
@[expose] noncomputable def localExpWeight (Φ : CSPFormula V Q C) (c : C)
    (a : Assignment V Q) : ℝ :=
  (if Φ.violates c a = true then (2 : ℝ) else 1) /
    ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))

omit [∀ v, Nonempty (Q v)] in
lemma localExpWeight_nonneg (Φ : CSPFormula V Q C) (c : C) (a : Assignment V Q) :
    0 ≤ localExpWeight Φ c a := by
  unfold localExpWeight
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  split_ifs <;> positivity

private lemma localExpTrial_cost (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (c : C)
    (g : Bool × Assignment V Q → ℝ≥0∞) :
    costExp a b (localExpTrial Φ c) (fun o => o.elim 0 g) =
      a + b * (2 * (Φ.vbl c).card + 2 : ℕ) +
        unifAvg fun σ => (if Φ.violates c σ then 1 else 2⁻¹) * g (localObservation Φ c σ) := by
  rw [localExpTrial, costExp_costBind, costExp_drawChecked]
  have h : ∀ z : Bool × Assignment V Q,
      costExp a b (if z.1 then addCost 0 1 (costPure (some z))
        else costMap 0 (fun again => if again then none else some z) fairBit)
          (fun o => o.elim 0 g) = b + (if z.1 then 1 else 2⁻¹) * g z := by
    rintro ⟨bit, X⟩
    cases bit <;> simp [costExp_addCost, costExp_costPure, costExp_costMap, costExp_fairBit]
  refine (congrArg (_ + ·) (unifAvg_congr fun σ =>
    h (Φ.violates c σ, patchAssign (Φ.vbl c) σ (blankAssign V Q)))).trans ?_
  rw [unifAvg_add, unifAvg_const]
  unfold localObservation
  push_cast
  ring

lemma unifAvg_violates (Φ : CSPFormula V Q C) (c : C) :
    unifAvg (fun σ => if Φ.violates c σ then 1 else 0) = ENNReal.ofReal (Φ.violProb c) := by
  classical
  rw [CSPFormula.violProb, ← unifAvg_indicator]
  refine unifAvg_congr fun σ => ?_
  simp [CSPFormula.violSet]

/-- The success probability is at least one half, including for an always satisfied constraint. -/
theorem localExpTrial_success (Φ : CSPFormula V Q C) (c : C) :
    trialSuccess (localExpTrial Φ c) = ENNReal.ofReal ((1 + Φ.violProb c) / 2) := by
  classical
  have hp : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  rw [trialSuccess, localExpTrial_cost, zero_mul, zero_add, zero_add]
  have h : ∀ σ : Assignment V Q, (if Φ.violates c σ then (1 : ℝ≥0∞) else 2⁻¹) * 1 =
      2⁻¹ * (1 + if Φ.violates c σ then 1 else 0) := by
    intro σ
    split_ifs
    · rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    · simp
  simp_rw [h]
  rw [unifAvg_mul_left, unifAvg_add, unifAvg_const, unifAvg_violates,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add zero_le_one hp, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

omit [Fintype V] in
private lemma localExpTrial_pos [Finite V] (Φ : CSPFormula V Q C) (c : C) :
    trialSuccess (localExpTrial Φ c) ≠ 0 := by
  let := Fintype.ofFinite V
  have hp : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  rw [localExpTrial_success]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- The local experiment has the indicated biased marginal, derived by conditioning the single
trial on success. -/
theorem costExp_localExpPMF (Φ : CSPFormula V Q C) (c : C)
    (g : Bool × Assignment V Q → ℝ≥0∞) :
    costExp 0 0 (localExpPMF Φ c) g =
      ∑ σ, ENNReal.ofReal (localExpWeight Φ c σ) * g (localObservation Φ c σ) := by
  have hp : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hN : 0 < (Fintype.card (Assignment V Q) : ℝ) := by positivity
  rw [localExpPMF, costExp_rejectLoop _ _ _ (localExpTrial_pos Φ c), localExpTrial_cost,
    zero_mul, zero_add, zero_add, localExpTrial_success, unifAvg, ENNReal.div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hreal : (if Φ.violates c σ then (1 : ℝ≥0∞) else 2⁻¹) =
      ENNReal.ofReal (if Φ.violates c σ then (1 : ℝ) else 1 / 2) := by
    split_ifs <;> simp [ENNReal.ofReal_inv_of_pos]
  rw [hreal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN,
    ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (1 + Φ.violProb c) / 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold localExpWeight
  split_ifs <;> field_simp

/-- Cost and output of the stopped local experiment in Section 6.3.1. -/
structure LocalExpPMFSpec (Φ : CSPFormula V Q C) (c : C) : Prop where
  /-- Violation probability. -/
  violProb : pmfProb (localExpPMF Φ c) (fun s => s.val.1 = true) =
    2 * Φ.violProb c / (1 + Φ.violProb c)
  /-- Satisfaction probability. -/
  satProb : pmfProb (localExpPMF Φ c) (fun s => s.val.1 = false) =
    (1 - Φ.violProb c) / (1 + Φ.violProb c)
  /-- Both costs are integrable. -/
  finiteCost : HasFiniteCost (localExpPMF Φ c)
  /-- The number of queries equals the number of draws. -/
  expQueries : pmfExpQueries (localExpPMF Φ c) = 2 / (1 + Φ.violProb c)
  /-- Each trial costs two scope traversals, a test and a stop decision. -/
  expSteps : pmfExpSteps (localExpPMF Φ c) =
    (2 * ((Φ.vbl c).card : ℝ) + 2) * (2 / (1 + Φ.violProb c))

theorem localExpPMF_spec (Φ : CSPFormula V Q C) (c : C) : LocalExpPMFSpec Φ c := by
  classical
  have hp : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hstop := localExpTrial_pos Φ c
  have hv : pmfProb (localExpPMF Φ c) (fun s => s.val.1 = true) =
      2 * Φ.violProb c / (1 + Φ.violProb c) := by
    rw [pmfProb_eq_costExp (localExpPMF Φ c) (fun z => z.1 = true), localExpPMF,
      costExp_rejectLoop _ _ _ hstop, localExpTrial_cost, zero_mul, zero_add, zero_add,
      localExpTrial_success]
    have h : ∀ σ : Assignment V Q, (if Φ.violates c σ then (1 : ℝ≥0∞) else 2⁻¹) *
        (if (localObservation Φ c σ).1 then 1 else 0) = if Φ.violates c σ then 1 else 0 :=
      fun σ => by cases h : Φ.violates c σ <;> simp [localObservation, h]
    rw [unifAvg_congr h, unifAvg_violates, ENNReal.toReal_div, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal (by positivity)]
    rw [div_div_eq_mul_div]; ring
  have hs : pmfProb (localExpPMF Φ c) (fun s => s.val.1 = false) =
      (1 - Φ.violProb c) / (1 + Φ.violProb c) := by
    have h : pmfProb (localExpPMF Φ c) (fun s => s.val.1 = false) =
        pmfProb (localExpPMF Φ c) (fun s => ¬s.val.1 = true) :=
      pmfProb_congr _ fun s => by cases s.val.1 <;> simp
    rw [h, pmfProb_compl, hv]
    field_simp
    ring
  have hc (a b : ℝ≥0∞) :
      costExp a b (localExpPMF Φ c) (fun _ => 0) =
        (a + b * (2 * (Φ.vbl c).card + 2 : ℕ)) / ENNReal.ofReal ((1 + Φ.violProb c) / 2) := by
    rw [localExpPMF, costExp_rejectLoop _ _ _ hstop, localExpTrial_cost, localExpTrial_success]
    simp only [mul_zero, unifAvg_const, add_zero]
  have hq := hc 1 0
  have ht := hc 0 1
  have hne := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1 + Φ.violProb c) / 2)).ne'
  simp only [zero_mul, add_zero, one_mul, zero_add] at hq ht
  have hf := hasFiniteCost_of_costExp (hq ▸ ENNReal.div_ne_top ENNReal.one_ne_top hne)
    (ht ▸ ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne)
  refine ⟨hv, hs, hf, ?_, ?_⟩
  · rw [hf.costExp_queries] at hq
    rw [← ENNReal.toReal_ofReal (pmfExpQueries_nonneg _), hq, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)]
    rw [div_div_eq_mul_div, one_mul]
  · rw [hf.costExp_steps] at ht
    rw [← ENNReal.toReal_ofReal (pmfExpSteps_nonneg _), ht, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rw [div_div_eq_mul_div]; ring

end Papers.arxiv_2608_08616
