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

public import Papers.arxiv_2608_08616.UpdatePass

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 6.2: Dynamic Sampler (Algorithm 4 `Update`), Lemma 16, and Theorem 1.3

This module formalizes Section 6.2 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `updatePassPMF_spec`: exact one-pass transport, summability, and expected cost specification for
  `updatePassPMF`.
- `updatePMF` (**Algorithm 4**, `Update`) and `update_branching_factor_lt_quarter`.
- `updatePMF_correctness_and_efficiency` (**Lemma 16**, `lem:samp-insert-erase-completed`):
  exact dynamic insertion/removal transport, uniform summability, expected oracle cost `≤ 700`,
  and expected running-time steps `≤ 3500 * (k + 1) * (D + 1)^2`.
- `exactSamplerPMF` and `exact_sampling_near_linear_time` (**Theorem 1.3**,
  `thm:fpaus-sampling-LLL`): exact uniform sampling from `μ_𝒞` in expected oracle cost `O(m)` and
  expected running time `O(n + k m D^2)`.
-/

public section

open Finset Filter Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. One-Pass Specification Theorem (`updatePassPMF_spec`) -/

section UpdatePassSpec

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

private lemma updatePass_route_avgs (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_summ : ChildUpdSumm childUpd) :
    let r := Φ.marginalViolProb 𝒟 c₀; let 𝔗 := Φ.twoTrees 𝒟 c₀; let w := treeWeight Φ 𝒟 c₀
    let S : ℝ := ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2
    ((∀ Y, ∑ X, ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) (fun s => s.1 = Sum.inr Y) =
      (∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T) * Φ.solMeasure (𝒟.erase c₀) Y) ∧
    (∑ X, ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X *
        pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) ≤
      1 + ∑ T ∈ 𝔗.filter (fun T => Odd T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * Q_upd) ∧
    (∑ X, ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X *
        pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) ≤
      3 * S + ∑ T ∈ 𝔗.filter (fun T => Odd T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * T_upd)) ∧
    ((∀ Y, ∑ X, ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) (fun s => s.1 = Sum.inr Y) =
      (∑ T ∈ 𝔗.filter (fun T => Even T.card), w T) * Φ.solMeasure (𝒟.erase c₀) Y +
      (Φ.solMeasure (𝒟.erase c₀) Y - (1 - r) * Φ.solMeasure 𝒟 Y)) ∧
    (∑ X, ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X *
        pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) ≤
      1 + ∑ T ∈ 𝔗.filter (fun T => Even T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * Q_upd) ∧
    (∑ X, ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X *
        pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) ≤
      3 * S + ∑ T ∈ 𝔗.filter (fun T => Even T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * T_upd)) := by
  classical
  intro r 𝔗 w S; set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hpos_p := hpos_D 𝒟 Finset.Subset.rfl
  have hpos_m := hpos_D _ (Finset.erase_subset c₀ 𝒟)
  have hμm_sum1 : ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X = 1 := by
    have h := pmf_toReal_tsum (solMeasurePMF Φ (𝒟.erase c₀) hpos_m)
    rw [tsum_fintype] at h; simpa only [solMeasurePMF_toReal] using h
  have hμp_sum1 : ∑ X : Assignment V Q, Φ.solMeasure 𝒟 X = 1 := by
    have h := pmf_toReal_tsum (solMeasurePMF Φ 𝒟 hpos_p)
    rw [tsum_fintype] at h; simpa only [solMeasurePMF_toReal] using h
  have hμm_nn : ∀ X, 0 ≤ Φ.solMeasure (𝒟.erase c₀) X := fun X => by
    rw [← solMeasurePMF_toReal Φ hpos_m]; exact ENNReal.toReal_nonneg
  have hviol_rel : ∀ X, (if Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) =
      Φ.solMeasure (𝒟.erase c₀) X - (1 - r) * Φ.solMeasure 𝒟 X := fun X => by
    have hsat : (if Φ.satisfies c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) =
        (1 - r) * Φ.solMeasure 𝒟 X := by
      have h1mr : 1 - r = (Φ.partitionFun 𝒟 : ℝ) / (Φ.partitionFun (𝒟.erase c₀) : ℝ) := by
        dsimp [r]; exact Φ.one_sub_marginalViolProb 𝒟 c₀
      have hZm : (0 : ℝ) < (Φ.partitionFun (𝒟.erase c₀) : ℝ) := by exact_mod_cast hpos_m
      have hZp : (0 : ℝ) < (Φ.partitionFun 𝒟 : ℝ) := by exact_mod_cast hpos_p
      unfold CSPFormula.solMeasure; by_cases hX : X ∈ Φ.solSet 𝒟
      · have hs : Φ.satisfies c₀ X = true := (CSPFormula.mem_solSet_iff Φ 𝒟 X).mp hX c₀ hc₀
        have hm : X ∈ Φ.solSet (𝒟.erase c₀) := (CSPFormula.mem_solSet_iff Φ _ X).mpr fun c hc =>
          (CSPFormula.mem_solSet_iff Φ 𝒟 X).mp hX c (Finset.mem_of_mem_erase hc)
        simp only [hs, hm, hX, ↓reduceIte, h1mr]; field_simp [ne_of_gt hZm, ne_of_gt hZp]
      · simp only [hX, ↓reduceIte, mul_zero]; split_ifs with hs hm
        · exfalso; apply hX; rw [CSPFormula.mem_solSet_iff]; intro c hc
          by_cases hce : c = c₀
          · subst hce; exact hs
          · exact (CSPFormula.mem_solSet_iff Φ _ X).mp hm c (Finset.mem_erase.mpr ⟨hce, hc⟩)
        · rfl
        · rfl
    rw [← hsat]; cases h : Φ.satisfies c₀ X <;> simp [CSPFormula.violates, h]
  have hroute := routePMF_correctness Φ hc₀ hpos_D hLLL.depDeg_le hk
  have hw_b := sum_treeWeight_bounds Φ hLLL hD (c₀ := c₀)
  have hnum := onePass_numeric_bounds (k := k) Φ hLLL hD hc₀
  have hS_ge : (4 : ℝ) ≤ S := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD2 : (4 : ℝ) ≤ Γ := by dsimp [Γ]; nlinarith
    dsimp [S, Γ]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hnu_bal : ∀ X, ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X = ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X := fun X => by
    have hE : ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X =
        (∑ T ∈ 𝔗.filter (fun T => Even T.card), w T * treeCondMeasure Φ 𝒟 c₀ T X) +
        (if Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) := by
      unfold nuEven; rw [Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun T hT => by simp [𝔗, w, hT]
      · rw [Finset.sum_eq_single {c₀} (fun _ _ hne => by simp [hne])
          (fun h => absurd (singleton_mem_twoTrees Φ hc₀) h)]; simp
    have hO : ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X =
        ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T * treeCondMeasure Φ 𝒟 c₀ T X := by
      unfold nuOdd; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun T hT => by simp [𝔗, w, hT]
    rw [hE, hO, add_comm]; exact parity_balance_identity Φ hc₀ hpos_D X
  have hnu_nn : ∀ T ∈ 𝔗, ∀ X, 0 ≤ nuEven Φ 𝒟 c₀ T X ∧ 0 ≤ nuOdd Φ 𝒟 c₀ T X := fun T hT X => by
    have hwn := (treeWeight_le_pow Φ hLLL hD hT).1
    have hcn : 0 ≤ treeCondMeasure Φ 𝒟 c₀ T X := by unfold treeCondMeasure; split_ifs <;> positivity
    exact ⟨add_nonneg (by split_ifs <;> first | exact mul_nonneg hwn hcn | exact le_rfl)
      (by split_ifs <;> first | exact hμm_nn X | exact le_rfl),
      by unfold nuOdd; split_ifs <;> first | exact mul_nonneg hwn hcn | exact le_rfl⟩
  have hrt_cost : ∀ (op : Bool),
      let ν := if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀
      (∑ X, ∑ T ∈ 𝔗, ν T X * pmfExpQueries (routePMF Φ 𝒟 c₀ T X) ≤ 1) ∧
      (∑ X, ∑ T ∈ 𝔗, ν T X * pmfExpSteps (routePMF Φ 𝒟 c₀ T X) ≤ 2 * S) := fun op => by
    dsimp only; have hmb := Φ.marginalViolProb_bounds hLLL hc₀
    have hc := lemma17_constants hLLL.p_nonneg hD hLLL.lll
    have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL.violProb_le c₀ hc₀])
    have hX_le : ∀ T ∈ 𝔗, ∑ X, (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X ≤
        w T + (if T = {c₀} then r else 0) := fun T hT => by
      dsimp only [𝔗, w] at hT ⊢
      have hwn := (treeWeight_le_pow Φ hLLL hD hT).1
      cases op
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold nuOdd
        by_cases ho : Odd T.card
        · simp only [hT, ho, and_self, ↓reduceIte, sum_treeCondMeasure Φ hT hpos_D]
          split_ifs <;> first | exact le_add_of_nonneg_right hmb.1 | simp
        · simp only [ho, and_false, ↓reduceIte, Finset.sum_const_zero]
          split_ifs <;> first | exact add_nonneg hwn hmb.1 | simpa using hwn
      · simp only [↓reduceIte]; unfold nuEven; rw [Finset.sum_add_distrib]
        have h1 : ∑ X, (if T ∈ Φ.twoTrees 𝒟 c₀ ∧ Even T.card then
            treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X else 0) ≤
            treeWeight Φ 𝒟 c₀ T := by
          by_cases he : Even T.card
          · simp only [hT, he, and_self, ↓reduceIte, sum_treeCondMeasure Φ hT hpos_D, le_refl]
          · simp only [he, and_false, ↓reduceIte, Finset.sum_const_zero]; exact hwn
        have h2 : ∑ X, (if T = {c₀} ∧ Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X
            else 0) = if T = {c₀} then r else 0 := by
          by_cases hs : T = {c₀}
          · simp only [hs, true_and, hviol_rel, Finset.sum_sub_distrib, ← Finset.mul_sum, hμm_sum1,
              hμp_sum1, ↓reduceIte]; ring
          · simp [hs]
        linarith
    have hrt_b : ∀ (f : Finset C → ℝ) (g : (Finset C × Assignment V Q) × ℕ × ℕ → ℝ),
        (∀ T ∈ 𝔗, 0 ≤ f T) →
        (∀ T ∈ 𝔗, ∀ X, Summable (fun z => (routePMF Φ 𝒟 c₀ T X z).toReal * g z) ∧
          ∀ s ∈ (routePMF Φ 𝒟 c₀ T X).support, g s ≤ f T) →
        ∑ X, ∑ T ∈ 𝔗, (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X *
          pmfExp (routePMF Φ 𝒟 c₀ T X) g ≤
          ∑ T ∈ 𝔗, (w T + (if T = {c₀} then r else 0)) * f T := fun f g hf0 hgb => by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ T ∈ 𝔗, ∑ X, (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X * f T :=
            Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
              (pmfExp_le_of_support_le _ _ _ (hgb T hT X).1 (hgb T hT X).2)
              (by cases op <;> [exact (hnu_nn T hT X).2; exact (hnu_nn T hT X).1])
        _ ≤ ∑ T ∈ 𝔗, (w T + (if T = {c₀} then r else 0)) * f T := Finset.sum_le_sum fun T hT => by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hX_le T hT) (hf0 T hT)
    have hsing : ∀ f : Finset C → ℝ, ∑ T ∈ 𝔗, (if T = {c₀} then r else 0) * f T = r * f {c₀} :=
      fun f => by
        rw [Finset.sum_eq_single {c₀} (fun _ _ hne => by simp [hne])
          (fun h => absurd (singleton_mem_twoTrees Φ hc₀) h)]; simp
    refine ⟨?_, ?_⟩
    · refine (hrt_b (fun T => ((D : ℝ) ^ 2 + 1) * (T.card : ℝ)) (fun z => (z.2.1 : ℝ))
        (fun _ _ => by positivity) fun T hT X => ⟨(routePMF_qt_summable Φ 𝒟 c₀ T X).1, fun s hs =>
          by have := (hroute.2.2.2 T hT X s hs).1; exact_mod_cast this⟩).trans ?_
      rw [Finset.sum_congr rfl fun T _ => add_mul (w T) _ _, Finset.sum_add_distrib,
        hsing (fun T => ((D : ℝ) ^ 2 + 1) * (T.card : ℝ)),
        Finset.card_singleton, Nat.cast_one, mul_one]
      have heq : (∑ T ∈ 𝔗, w T * (((D : ℝ) ^ 2 + 1) * (T.card : ℝ))) + r * ((D : ℝ) ^ 2 + 1) =
          ((D : ℝ) ^ 2 + 1) * (r + ∑ T ∈ 𝔗, (T.card : ℝ) * w T) := by
        rw [Finset.sum_congr rfl fun T _ => show w T * (((D : ℝ) ^ 2 + 1) * (T.card : ℝ)) =
          ((D : ℝ) ^ 2 + 1) * ((T.card : ℝ) * w T) by ring, ← Finset.mul_sum]
        ring
      rw [heq]; exact hnum.2.2.1
    · refine (hrt_b (fun T => S * Γ * (T.card : ℝ) + 1) (fun z => (z.2.2 : ℝ))
        (fun _ _ => by positivity) fun T hT X => ⟨(routePMF_qt_summable Φ 𝒟 c₀ T X).2, fun s hs =>
          by
            have h1 : (s.2.2 : ℝ) ≤ (((k + 1) * (D + 1) ^ 4 * T.card + 1 : ℕ) : ℝ) := by
              exact_mod_cast (hroute.2.2.2 T hT X s hs).2
            exact h1.trans_eq (by push_cast; dsimp [S, Γ]; ring)⟩).trans ?_
      simp_rw [add_mul, Finset.sum_add_distrib, hsing, Finset.card_singleton, Nat.cast_one,
        mul_one, mul_add, mul_one, Finset.sum_add_distrib]
      rw [show ∑ T ∈ 𝔗, w T * (S * Γ * (T.card : ℝ)) =
        S * ((∑ T ∈ 𝔗, (T.card : ℝ) * w T) * Γ) by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      nlinarith [hnum.2.1, hw_b.2.2.2, hr_le, hc.2.1, hS_ge]
  have hred_O := redraw_filter_avg Φ hLLL hD hc₀ hk hchild_ih hchild_summ (fun T => Odd T.card)
  have hred_E := redraw_filter_avg Φ hLLL hD hc₀ hk hchild_ih hchild_summ (fun T => Even T.card)
  refine ⟨?_, ?_⟩
  · have hpt := fun T X => updatePostRoutePMF_pointwise Φ 𝒟 c₀ true hchild_summ T X
    have htr : ∀ g : Finset C → Assignment V Q → ℝ, ∑ X, ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X *
        (∑ p : Finset C × Assignment V Q, pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.1 = p) *
          g p.1 p.2) =
        ∑ T' ∈ 𝔗.filter (fun T' => Odd T'.card), w T' *
          (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * g T' X) := fun g => by
      dsimp only [𝔗, w]
      simp_rw [fun X => routePMF_transport_fn Φ 𝒟 c₀ X (fun T => hroute.1 T X) (nuEven Φ 𝒟 c₀)
        (nuOdd Φ 𝒟 c₀) (fun T hT => (hnu_nn T hT X).1) (hnu_bal X)
        (fun T' hT' => hroute.2.1 T' hT' X) g]
      rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun T' hT' => ?_
      by_cases ho : Odd T'.card
      · simp only [ho, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by
          unfold nuOdd; simp only [hT', ho, and_self, ↓reduceIte]; ring
      · simp only [ho, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ => by unfold nuOdd; simp [ho]
    refine ⟨fun Y => ?_, ?_, ?_⟩
    · simp_rw [(hpt _ _).2.2.2.1 Y]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [htr (fun T' X' => pmfProb (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X')
        (fun s => s.1 = Sum.inr Y))]
      exact hred_O.1 Y
    · simp_rw [(hpt _ _).2.2.2.2.1, mul_add, Finset.sum_add_distrib]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [htr (fun T' X' => pmfExpQueries (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X'))]
      have h1 := (hrt_cost true).1; simp only [↓reduceIte] at h1
      dsimp only [𝔗, w] at h1 ⊢; linarith [h1, hred_O.2.1]
    · simp_rw [(hpt _ _).2.2.2.2.2, mul_add, Finset.sum_add_distrib]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [htr (fun T' X' => pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X'))]
      have h2 := (hrt_cost true).2; have hre : _ ≤ S + _ := hred_O.2.2
      simp only [↓reduceIte] at h2; dsimp only [𝔗, w] at h2 ⊢; linarith [h2, hre]
  · have hpt := fun T X => updatePostRoutePMF_pointwise Φ 𝒟 c₀ false hchild_summ T X
    let post_f : Finset C → Assignment V Q → CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
      fun T' X' => if !false && Odd T'.card then costPure (Sum.inr X')
        else updateRedrawPMF Φ 𝒟 c₀ childUpd T' X'
    have htr : ∀ g : Finset C → Assignment V Q → ℝ, ∑ X, ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X *
        (∑ p : Finset C × Assignment V Q, pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.1 = p) *
          g p.1 p.2) =
        (∑ T' ∈ 𝔗.filter (fun T' => Even T'.card), w T' *
          (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * g T' X)) +
        ∑ X, (if Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) * g {c₀} X :=
      fun g => by
        dsimp only [𝔗, w]
        simp_rw [fun X => routePMF_transport_fn Φ 𝒟 c₀ X (fun T => hroute.1 T X) (nuOdd Φ 𝒟 c₀)
          (nuEven Φ 𝒟 c₀) (fun T hT => (hnu_nn T hT X).2) (hnu_bal X).symm
          (fun T' hT' => hroute.2.2.1 T' hT' X) g]
        unfold nuEven; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun T' hT' => ?_
          by_cases he : Even T'.card
          · simp only [he, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by simp only [hT', and_self, ↓reduceIte]; ring
          · simp only [he, ↓reduceIte]
            exact Finset.sum_eq_zero fun _ _ => by simp
        · refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_eq_single {c₀} (fun _ _ hne => by simp [hne])
            (fun h => absurd (singleton_mem_twoTrees Φ hc₀) h)]; simp
    have hpe : ∀ T' ∈ 𝔗.filter (fun T' => Even T'.card), ¬Odd T'.card :=
      fun _ hT' => Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hT').2
    have hpf_odd : ∀ X, post_f {c₀} X = costPure (Sum.inr X) := fun X => by simp [post_f]
    have hpf_ev : ∀ T' ∈ 𝔗.filter (fun T' => Even T'.card), ∀ X,
        post_f T' X = updateRedrawPMF Φ 𝒟 c₀ childUpd T' X := fun T' hT' X => by
      simp [post_f, hpe T' hT']
    have hpf_sum : ∀ F : CostedPMF (Assignment V Q ⊕ Assignment V Q) → ℝ,
        ∑ T' ∈ 𝔗.filter (fun T' => Even T'.card), w T' *
          (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * F (post_f T' X)) =
        ∑ T' ∈ 𝔗.filter (fun T' => Even T'.card), w T' *
          (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * F (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) :=
      fun F => Finset.sum_congr rfl fun T' hT' => by simp only [hpf_ev T' hT']
    refine ⟨fun Y => ?_, ?_, ?_⟩
    · simp_rw [(hpt _ _).2.2.2.1 Y]
      rw [htr (fun T' X' => pmfProb (post_f T' X') (fun s => s.1 = Sum.inr Y)),
        hpf_sum (fun μ => pmfProb μ (fun s => s.1 = Sum.inr Y))]
      dsimp only [𝔗, w]; congr 1
      · exact hred_E.1 Y
      · simp_rw [hpf_odd, costPure_prob _ (fun x => x = Sum.inr Y), Sum.inr.injEq, hviol_rel]
        rw [Finset.sum_eq_single Y (fun _ _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ Y) h)]; simp
    · simp_rw [(hpt _ _).2.2.2.2.1, mul_add, Finset.sum_add_distrib]
      rw [htr (fun T' X' => pmfExpQueries (post_f T' X'))]
      simp_rw [hpf_odd, (costPure_cost _).2.1, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hpf_sum pmfExpQueries]
      have h1 := (hrt_cost false).1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      dsimp only [𝔗, w] at h1 ⊢; linarith [h1, hred_E.2.1]
    · simp_rw [(hpt _ _).2.2.2.2.2, mul_add, Finset.sum_add_distrib]
      rw [htr (fun T' X' => pmfExpSteps (post_f T' X'))]
      simp_rw [hpf_odd, (costPure_cost _).2.2.2, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hpf_sum pmfExpSteps]
      have h2 := (hrt_cost false).2; have hre : _ ≤ S + _ := hred_E.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      dsimp only [𝔗, w] at h2 ⊢; linarith [h2, hre]

private lemma updatePass_kernel_specs (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_summ : ChildUpdSumm childUpd) :
    (∀ X optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) ≠ 0 →
      let K := updatePassKernel Φ 𝒟 c₀ true childUpd X optT
      let B := match optT with
        | some T => if Even T.card then updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X
            else costPure (Sum.inr X)
        | none => costPure (Sum.inr X)
      Summable (fun z => (K z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inl Y) =
        (1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then (if X = Y then 1 else 0) else 0)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inr Y) =
        (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) (fun s => s.1 = Sum.inr Y)
          else 0) + (1 / 2 : ℝ) * pmfProb B (fun s => s.1 = Sum.inr Y)) ∧
      pmfExpQueries K = (1 / 2 : ℝ) + (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
        (1 / 2 : ℝ) * pmfExpQueries B ∧
      pmfExpSteps K = (1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2) +
        (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
        (1 / 2 : ℝ) * pmfExpSteps B) ∧
    (∀ X, let K := updatePassKernel Φ 𝒟 c₀ false childUpd X none
      Summable (fun z => (K z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inl Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inr Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0)) ∧
      pmfExpQueries K = 0 ∧ pmfExpSteps K = 1) ∧
    (∀ X T, Odd T.card → pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = some T) ≠ 0 →
      let K := updatePassKernel Φ 𝒟 c₀ false childUpd X (some T)
      Summable (fun z => (K z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inl Y) = 0) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inr Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0) +
        (1 / 2 : ℝ) * pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)
          (fun s => s.1 = Sum.inr Y)) ∧
      pmfExpQueries K =
        (1 / 2 : ℝ) * pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X) ∧
      pmfExpSteps K =
        1 + (1 / 2 : ℝ) * pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)) ∧
    (∀ op X (_ : X ∈ Φ.solSet (𝒟.erase c₀)),
      (∀ P : Assignment V Q ⊕ Assignment V Q → Prop,
        pmfProb (updatePassPMF Φ 𝒟 c₀ op childUpd X) (fun s => P s.1) =
          ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) *
            pmfProb (updatePassKernel Φ 𝒟 c₀ op childUpd X optT) (fun s => P s.1)) ∧
      Summable (fun z => (updatePassPMF Φ 𝒟 c₀ op childUpd X z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (updatePassPMF Φ 𝒟 c₀ op childUpd X) = pmfExpQueries (proposePMF Φ 𝒟 c₀) +
        ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) *
          pmfExpQueries (updatePassKernel Φ 𝒟 c₀ op childUpd X optT) ∧
      Summable (fun z => (updatePassPMF Φ 𝒟 c₀ op childUpd X z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (updatePassPMF Φ 𝒟 c₀ op childUpd X) = pmfExpSteps (proposePMF Φ 𝒟 c₀) +
        ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) *
          pmfExpSteps (updatePassKernel Φ 𝒟 c₀ op childUpd X optT)) := by
  classical
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hprop := proposePMF_correctness_and_efficiency Φ hLLL hD hk 𝒟 Finset.Subset.rfl c₀ hc₀
  have htree_qt : ∀ X op' T, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = some T) ≠ 0 →
      Summable (fun z => (updateTreeBranchPMF Φ 𝒟 c₀ op' childUpd T X z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (updateTreeBranchPMF Φ 𝒟 c₀ op' childUpd T X z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op' childUpd T X)
        (fun s => s.1 = Sum.inl Y) = 0) := fun X op' T hne => by
    rw [hprop.1] at hne
    have hT : T ∈ Φ.twoTrees 𝒟 c₀ := by by_contra hn; exact hne (ite_eq_right hn)
    exact (updateTreeBranchPMF_avg Φ op' hT hpos_D
      (treeEvent_nonempty_of_treeWeight_ne_zero Φ (by simpa [hT] using hne))
      hchild_ih hchild_summ).1 X
  have hK_true : ∀ X optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) ≠ 0 →
      let K := updatePassKernel Φ 𝒟 c₀ true childUpd X optT
      let B := match optT with
        | some T => if Even T.card then updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X
            else costPure (Sum.inr X)
        | none => costPure (Sum.inr X)
      Summable (fun z => (K z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inl Y) =
        (1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then (if X = Y then 1 else 0) else 0)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inr Y) =
        (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) (fun s => s.1 = Sum.inr Y)
          else 0) + (1 / 2 : ℝ) * pmfProb B (fun s => s.1 = Sum.inr Y)) ∧
      pmfExpQueries K = (1 / 2 : ℝ) + (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
        (1 / 2 : ℝ) * pmfExpQueries B ∧
      pmfExpSteps K = (1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2) +
        (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
        (1 / 2 : ℝ) * pmfExpSteps B := by
    intro X optT hne K B
    have hpr0 := updatePostRoutePMF_pointwise Φ 𝒟 c₀ true hchild_summ {c₀} X
    let A := if Φ.satisfies c₀ X then costPure (Sum.inl X)
      else updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X
    have hA_qt : Summable (fun z => (A z).toReal * (z.2.1 : ℝ)) ∧
        Summable (fun z => (A z).toReal * (z.2.2 : ℝ)) := by
      dsimp only [A]; split_ifs
      · exact ⟨(costPure_cost _).1, (costPure_cost _).2.2.1⟩
      · exact ⟨hpr0.1, hpr0.2.1⟩
    have hB_qt : Summable (fun z => (B z).toReal * (z.2.1 : ℝ)) ∧
        Summable (fun z => (B z).toReal * (z.2.2 : ℝ)) ∧
        (∀ Y, pmfProb B (fun s => s.1 = Sum.inl Y) = 0) := by
      cases optT with
      | none =>
        dsimp only [B]
        exact ⟨(costPure_cost _).1, (costPure_cost _).2.2.1, fun Y => by
          rw [costPure_prob _ (fun x => x = Sum.inl Y)]; simp⟩
      | some T =>
        dsimp only [B]; split_ifs
        · exact htree_qt X true T hne
        · exact ⟨(costPure_cost _).1, (costPure_cost _).2.2.1, fun Y => by
            rw [costPure_prob _ (fun x => x = Sum.inl Y)]; simp⟩
    have haA := addCost_qt 1 (Φ.maxWidth 𝒟 + 1) A hA_qt.1 hA_qt.2
    have haB := addCost_qt 0 1 B hB_qt.1 hB_qt.2.1
    let K_f : Bool → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun b =>
      if b then addCost 1 (Φ.maxWidth 𝒟 + 1) A else addCost 0 1 B
    have hK_eq : K = (uniformPMF Bool).bind K_f := by
      dsimp only [K, K_f, A, B, updatePassKernel]; cases optT <;> rfl
    have hb := fairCoin_bind_spec K_f
      (fun | false => haB.1 | true => haA.1) (fun | false => haB.2.2.1 | true => haA.2.2.1)
    rw [hK_eq]
    refine ⟨hb.2.1, hb.2.2.2.1, fun Y => ?_, fun Y => ?_, ?_, ?_⟩
    · rw [hb.1 (fun x => x = Sum.inl Y)]; dsimp only [K_f]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [addCost_prob _ _ _ (fun x => x = Sum.inl Y),
        addCost_prob _ _ _ (fun x => x = Sum.inl Y), hB_qt.2.2 Y, mul_zero, add_zero]
      dsimp only [A]; cases hs : Φ.satisfies c₀ X
      · simp only [Bool.false_eq_true, ↓reduceIte, hpr0.2.2.1 Y]
      · simp only [↓reduceIte]; rw [costPure_prob _ (fun x => x = Sum.inl Y)]; simp
    · rw [hb.1 (fun x => x = Sum.inr Y)]; dsimp only [K_f]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [addCost_prob _ _ _ (fun x => x = Sum.inr Y),
        addCost_prob _ _ _ (fun x => x = Sum.inr Y)]; congr 2
      dsimp only [A]; cases hs : Φ.satisfies c₀ X
      · simp [CSPFormula.violates, hs]
      · simp only [↓reduceIte, CSPFormula.violates, hs, Bool.not_true, Bool.false_eq_true]
        rw [costPure_prob _ (fun x => x = Sum.inr Y)]; simp
    · rw [hb.2.2.1]; dsimp only [K_f]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [haA.2.1, haB.2.1]; dsimp only [A]
      cases hs : Φ.satisfies c₀ X <;> simp [CSPFormula.violates, hs, (costPure_cost _).2.1]; ring
    · rw [hb.2.2.2.2]; dsimp only [K_f]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [haA.2.2.2, haB.2.2.2]; dsimp only [A]
      cases hs : Φ.satisfies c₀ X <;> simp [CSPFormula.violates, hs, (costPure_cost _).2.2.2] <;>
        ring
  have hK_fn : ∀ X, let K := updatePassKernel Φ 𝒟 c₀ false childUpd X none
      Summable (fun z => (K z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inl Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inr Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0)) ∧
      pmfExpQueries K = 0 ∧ pmfExpSteps K = 1 := fun X => by
    let K_f : Bool → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun b =>
      addCost 0 1 (if b then costPure (Sum.inr X) else costPure (Sum.inl X))
    have hK_eq : updatePassKernel Φ 𝒟 c₀ false childUpd X none = (uniformPMF Bool).bind K_f := rfl
    have hap_r := addCost_pure_qt 0 1 (Sum.inr X : Assignment V Q ⊕ Assignment V Q)
    have hap_l := addCost_pure_qt 0 1 (Sum.inl X : Assignment V Q ⊕ Assignment V Q)
    have hb := fairCoin_bind_spec K_f
      (fun | false => hap_l.1 | true => hap_r.1) (fun | false => hap_l.2.2.1 | true => hap_r.2.2.1)
    dsimp only; rw [hK_eq]
    refine ⟨hb.2.1, hb.2.2.2.1, fun Y => ?_, fun Y => ?_, ?_, ?_⟩
    · rw [hb.1 (fun x => x = Sum.inl Y)]; simp only [K_f, ↓reduceIte, Bool.false_eq_true]
      rw [addCost_prob _ _ _ (fun x => x = Sum.inl Y), addCost_prob _ _ _ (fun x => x = Sum.inl Y),
        costPure_prob _ (fun x => x = Sum.inl Y), costPure_prob _ (fun x => x = Sum.inl Y)]; simp
    · rw [hb.1 (fun x => x = Sum.inr Y)]; simp only [K_f, ↓reduceIte, Bool.false_eq_true]
      rw [addCost_prob _ _ _ (fun x => x = Sum.inr Y), addCost_prob _ _ _ (fun x => x = Sum.inr Y),
        costPure_prob _ (fun x => x = Sum.inr Y), costPure_prob _ (fun x => x = Sum.inr Y)]; simp
    · rw [hb.2.2.1]; simp only [K_f, ↓reduceIte, Bool.false_eq_true, hap_r.2.1, hap_l.2.1,
        Nat.cast_zero]; norm_num
    · rw [hb.2.2.2.2]; simp only [K_f, ↓reduceIte, Bool.false_eq_true, hap_r.2.2.2, hap_l.2.2.2,
        Nat.cast_one]; norm_num
  have hK_fo : ∀ X T, Odd T.card → pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = some T) ≠ 0 →
      let K := updatePassKernel Φ 𝒟 c₀ false childUpd X (some T)
      Summable (fun z => (K z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inl Y) = 0) ∧
      (∀ Y, pmfProb K (fun s => s.1 = Sum.inr Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0) +
        (1 / 2 : ℝ) * pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)
          (fun s => s.1 = Sum.inr Y)) ∧
      pmfExpQueries K =
        (1 / 2 : ℝ) * pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X) ∧
      pmfExpSteps K =
        1 + (1 / 2 : ℝ) * pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X) := by
    intro X T hodd hne K; have ht := htree_qt X false T hne
    let Tbr := updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X
    let K_f : Bool → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun b =>
      addCost 0 1 (if b then costPure (Sum.inr X) else Tbr)
    have hK_eq : K = (uniformPMF Bool).bind K_f := by
      dsimp only [K, K_f, Tbr, updatePassKernel]; exact ite_eq_right (Nat.not_even_iff_odd.mpr hodd)
    have ha := addCost_qt 0 1 Tbr ht.1 ht.2.1
    have hap := addCost_pure_qt 0 1 (Sum.inr X : Assignment V Q ⊕ Assignment V Q)
    have hb := fairCoin_bind_spec K_f
      (fun | false => ha.1 | true => hap.1) (fun | false => ha.2.2.1 | true => hap.2.2.1)
    rw [hK_eq]
    refine ⟨hb.2.1, hb.2.2.2.1, fun Y => ?_, fun Y => ?_, ?_, ?_⟩
    · rw [hb.1 (fun x => x = Sum.inl Y)]; simp only [K_f, ↓reduceIte, Bool.false_eq_true]
      rw [addCost_prob _ _ _ (fun x => x = Sum.inl Y), addCost_prob _ _ _ (fun x => x = Sum.inl Y),
        costPure_prob _ (fun x => x = Sum.inl Y), ht.2.2 Y]; simp
    · rw [hb.1 (fun x => x = Sum.inr Y)]; simp only [K_f, ↓reduceIte, Bool.false_eq_true]
      rw [addCost_prob _ _ _ (fun x => x = Sum.inr Y), addCost_prob _ _ _ (fun x => x = Sum.inr Y),
        costPure_prob _ (fun x => x = Sum.inr Y)]; simp [Tbr]
    · rw [hb.2.2.1]; simp only [K_f, ↓reduceIte, Bool.false_eq_true, hap.2.1, ha.2.1,
        Nat.cast_zero]; ring
    · rw [hb.2.2.2.2]; simp only [K_f, ↓reduceIte, Bool.false_eq_true, hap.2.2.2, ha.2.2.2,
        Nat.cast_one]; ring
  refine ⟨hK_true, hK_fn, hK_fo, fun op X hX => ?_⟩
  have hKs : ∀ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) ≠ 0 →
      Summable (fun z => (updatePassKernel Φ 𝒟 c₀ op childUpd X optT z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (updatePassKernel Φ 𝒟 c₀ op childUpd X optT z).toReal * (z.2.2 : ℝ)) :=
    fun optT hne => by
      cases op
      · cases optT with
        | none => exact ⟨(hK_fn X).1, (hK_fn X).2.1⟩
        | some T =>
          by_cases he : Even T.card
          · simp only [updatePassKernel, he, ↓reduceIte]
            have hap := addCost_pure_qt 0 1 (Sum.inl X : Assignment V Q ⊕ Assignment V Q)
            exact ⟨hap.1, hap.2.2.1⟩
          · have h := hK_fo X T (Nat.not_even_iff_odd.mp he) hne; exact ⟨h.1, h.2.1⟩
      · exact ⟨(hK_true X optT hne).1, (hK_true X optT hne).2.1⟩
  rw [show updatePassPMF Φ 𝒟 c₀ op childUpd X =
    costBind (proposePMF Φ 𝒟 c₀) (updatePassKernel Φ 𝒟 c₀ op childUpd X) from ite_eq_left hX]
  exact costBind_fintype_spec_support (proposePMF Φ 𝒟 c₀) _ hprop.2.1 hprop.2.2.2.1
    (fun optT hne => (hKs optT hne).1) (fun optT hne => (hKs optT hne).2)

/-- **One-pass specification of Algorithm 4 (`updatePassPMF_spec`)**:
given `Φ.SatisfiesCountingLLL 𝒟 p D`, `1 ≤ D`, `c₀ ∈ 𝒟`, maximum width `k`, and any recursive
oracle `childUpd` satisfying the inductive transport and `(Q_upd, T_upd)` cost bounds on strict
subsets of `𝒟` (and summable everywhere):
1. Exact returning & continuing measures under `μ_- = Φ.solMeasure (𝒟.erase c₀)` for `op = true`
   and `op = false`, plus exact pointwise returning/continuing probabilities for `op = false`;
2. Uniform query/step summability for every `op : Bool` and `X : Assignment V Q`;
3. Expected one-pass query and step bounds averaged under `μ_-` for both `op = true` and `false`. -/
theorem updatePassPMF_spec (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) {Q_upd T_upd : ℝ}
    (hchild_ih : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ,
      (∀ Y, ∑ X, Φ.solMeasure (ℰ.erase d) X *
        pmfProb (childUpd ℰ d true X) (fun s => s.1 = Y) = Φ.solMeasure ℰ Y) ∧
      (∀ Y, ∑ X, Φ.solMeasure ℰ X *
        pmfProb (childUpd ℰ d false X) (fun s => s.1 = Y) = Φ.solMeasure (ℰ.erase d) Y) ∧
      (∑ X, Φ.solMeasure (ℰ.erase d) X * pmfExpQueries (childUpd ℰ d true X) ≤ Q_upd) ∧
      (∑ X, Φ.solMeasure (ℰ.erase d) X * pmfExpSteps (childUpd ℰ d true X) ≤ T_upd) ∧
      (∑ X, Φ.solMeasure ℰ X * pmfExpQueries (childUpd ℰ d false X) ≤ Q_upd) ∧
      (∑ X, Φ.solMeasure ℰ X * pmfExpSteps (childUpd ℰ d false X) ≤ T_upd))
    (hchild_summ : ∀ ℰ d op' X,
      Summable (fun z => (childUpd ℰ d op' X z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (childUpd ℰ d op' X z).toReal * (z.2.2 : ℝ))) :
    let r := Φ.marginalViolProb 𝒟 c₀
    let W_br := ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfProb (updatePassPMF Φ 𝒟 c₀ true childUpd X) (fun s => s.1 = Sum.inl Y) =
      ((1 - r) / 2) * Φ.solMeasure 𝒟 Y) ∧
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfProb (updatePassPMF Φ 𝒟 c₀ true childUpd X) (fun s => s.1 = Sum.inr Y) =
      ((1 + r) / 2) * Φ.solMeasure (𝒟.erase c₀) Y) ∧
    (∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y,
      pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inl Y) =
        if Y = X then (1 - r) / 2 else 0) ∧
    (∀ X ∈ Φ.solSet (𝒟.erase c₀),
      (∑ Y, pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inl Y) =
        (1 - r) / 2) ∧
      (∑ Y, pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inr Y) =
        (1 + r) / 2)) ∧
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inl Y) =
      ((1 - r) / 2) * Φ.solMeasure (𝒟.erase c₀) Y) ∧
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inr Y) =
      Φ.solMeasure (𝒟.erase c₀) Y - ((1 - r) / 2) * Φ.solMeasure 𝒟 Y) ∧
    (∀ (op : Bool) (X : Assignment V Q),
      Summable (fun z => (updatePassPMF Φ 𝒟 c₀ op childUpd X z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (updatePassPMF Φ 𝒟 c₀ op childUpd X z).toReal * (z.2.2 : ℝ))) ∧
    (∀ op : Bool, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfExpQueries (updatePassPMF Φ 𝒟 c₀ op childUpd X) ≤ 204 + (1 / 2) * W_br * Q_upd) ∧
    (∀ op : Bool, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfExpSteps (updatePassPMF Φ 𝒟 c₀ op childUpd X) ≤
      1005 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + (1 / 2) * W_br * T_upd) := by
  classical
  intro r W_br; set 𝔗 := Φ.twoTrees 𝒟 c₀; set w := treeWeight Φ 𝒟 c₀
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2; set S : ℝ := ((k : ℝ) + 1) * Γ
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hpos_p := hpos_D 𝒟 Finset.Subset.rfl
  have hpos_m := hpos_D _ (Finset.erase_subset c₀ 𝒟)
  have hμm_sum1 : ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X = 1 := by
    have h := pmf_toReal_tsum (solMeasurePMF Φ (𝒟.erase c₀) hpos_m)
    rw [tsum_fintype] at h; simpa only [solMeasurePMF_toReal] using h
  have hsat_rel : ∀ X, (if Φ.satisfies c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) =
      (1 - r) * Φ.solMeasure 𝒟 X := fun X => by
    have h1mr : 1 - r = (Φ.partitionFun 𝒟 : ℝ) / (Φ.partitionFun (𝒟.erase c₀) : ℝ) := by
      dsimp [r]; exact Φ.one_sub_marginalViolProb 𝒟 c₀
    have hZm : (0 : ℝ) < (Φ.partitionFun (𝒟.erase c₀) : ℝ) := by exact_mod_cast hpos_m
    have hZp : (0 : ℝ) < (Φ.partitionFun 𝒟 : ℝ) := by exact_mod_cast hpos_p
    unfold CSPFormula.solMeasure; by_cases hX : X ∈ Φ.solSet 𝒟
    · have hs : Φ.satisfies c₀ X = true := (CSPFormula.mem_solSet_iff Φ 𝒟 X).mp hX c₀ hc₀
      have hm : X ∈ Φ.solSet (𝒟.erase c₀) := (CSPFormula.mem_solSet_iff Φ _ X).mpr fun c hc =>
        (CSPFormula.mem_solSet_iff Φ 𝒟 X).mp hX c (Finset.mem_of_mem_erase hc)
      simp only [hs, hm, hX, ↓reduceIte, h1mr]; field_simp [ne_of_gt hZm, ne_of_gt hZp]
    · simp only [hX, ↓reduceIte, mul_zero]; split_ifs with hs hm
      · exfalso; apply hX; rw [CSPFormula.mem_solSet_iff]; intro c hc
        by_cases hce : c = c₀
        · subst hce; exact hs
        · exact (CSPFormula.mem_solSet_iff Φ _ X).mp hm c (Finset.mem_erase.mpr ⟨hce, hc⟩)
      · rfl
      · rfl
  have hprop := proposePMF_correctness_and_efficiency Φ hLLL hD hk 𝒟 Finset.Subset.rfl c₀ hc₀
  have hw_diff := sum_odd_sub_even_treeWeight Φ hc₀ hpos_D
  have hW_le : (Φ.maxWidth 𝒟 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.sup_le fun c hc => hk c hc
  have hD2_ge : (4 : ℝ) ≤ Γ := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    dsimp [Γ]; nlinarith
  have hS_ge : (4 : ℝ) ≤ S := by dsimp [S]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpart_eo : ∀ f : Finset C → ℝ, (∑ T ∈ 𝔗.filter (fun T => Even T.card), f T) +
      (∑ T ∈ 𝔗.filter (fun T => Odd T.card), f T) = ∑ T ∈ 𝔗, f T := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not 𝔗 (fun T => Even T.card)]
    congr 1; exact Finset.sum_congr (by ext T; simp [Nat.not_even_iff_odd]) (fun _ _ => rfl)
  have hprop_none : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = none) = 1 - ∑ T ∈ 𝔗, w T := by
    have htot := pmfProb_eq_sum_fst (proposePMF Φ 𝒟 c₀); rw [Fintype.sum_option] at htot
    simp_rw [hprop.1, Fintype.sum_ite_mem] at htot; linarith
  have hprop_split : ∀ (f : Option (Finset C) → ℝ) (g₀ : ℝ) (gE gO : Finset C → ℝ),
      (pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = none) ≠ 0 → f none = g₀) →
      (∀ T ∈ 𝔗.filter (fun T => Even T.card), w T ≠ 0 → f (some T) = gE T) →
      (∀ T ∈ 𝔗.filter (fun T => Odd T.card), w T ≠ 0 → f (some T) = gO T) →
      ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) * f optT =
        (1 - ∑ T ∈ 𝔗, w T) * g₀ +
        (∑ T ∈ 𝔗.filter (fun T => Even T.card), w T * gE T) +
        (∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T * gO T) := fun f g₀ gE gO h0 hE hO => by
    rw [Fintype.sum_option, add_assoc]
    rw [show pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = none) * f none =
        (1 - ∑ T ∈ 𝔗, w T) * g₀ by
      by_cases h : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = none) = 0
      · rw [h, zero_mul, ← hprop_none, h, zero_mul]
      · rw [h0 h, hprop_none]]
    congr 1; simp_rw [hprop.1, ite_zero_mul, Fintype.sum_ite_mem]; rw [← hpart_eo]; congr 1
    · exact Finset.sum_congr rfl fun T hT => by
        by_cases hw : w T = 0
        · dsimp only [w] at hw ⊢; simp [hw]
        · rw [hE T hT hw]
    · exact Finset.sum_congr rfl fun T hT => by
        by_cases hw : w T = 0
        · dsimp only [w] at hw ⊢; simp [hw]
        · rw [hO T hT hw]
  have hprop_true_sum : ∀ (f : Option (Finset C) → ℝ) (c d : ℝ) (g : Finset C → ℝ),
      (pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = none) ≠ 0 → f none = c + (1 / 2) * d) →
      (∀ T ∈ 𝔗.filter (fun T => Even T.card), w T ≠ 0 → f (some T) = c + (1 / 2) * g T) →
      (∀ T ∈ 𝔗.filter (fun T => Odd T.card), w T ≠ 0 → f (some T) = c + (1 / 2) * d) →
      ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) * f optT =
        c + ((1 / 2 : ℝ) * (1 - ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T)) * d +
        (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T * g T := fun f c d g h0 hE hO => by
    rw [hprop_split f (c + (1 / 2) * d) (fun T => c + (1 / 2) * g T) (fun _ => c + (1 / 2) * d)
      h0 hE hO]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T * ((1 / 2 : ℝ) * g T) =
      (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T * g T by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, ← hpart_eo w]; ring
  have hprop_false_sum : ∀ (f : Option (Finset C) → ℝ) (a b : ℝ) (g : Finset C → ℝ),
      (pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = none) ≠ 0 → f none = a) →
      (∀ T ∈ 𝔗.filter (fun T => Even T.card), w T ≠ 0 → f (some T) = b) →
      (∀ T ∈ 𝔗.filter (fun T => Odd T.card), w T ≠ 0 → f (some T) = a + (1 / 2) * g T) →
      ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = optT) * f optT =
        (1 - ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T) * a +
        (∑ T ∈ 𝔗.filter (fun T => Even T.card), w T) * b +
        (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T * g T := fun f a b g h0 hE hO => by
    rw [hprop_split f a (fun _ => b) (fun T => a + (1 / 2) * g T) h0 hE hO]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T * ((1 / 2 : ℝ) * g T) =
      (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T * g T by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, ← hpart_eo w]; ring
  obtain ⟨hpr_true, hpr_false⟩ := updatePass_route_avgs Φ hLLL hD hc₀ hk hchild_ih hchild_summ
  obtain ⟨hK_true, hK_fn, hK_fo, houter⟩ :=
    updatePass_kernel_specs Φ hLLL hD hc₀ hk hchild_ih hchild_summ
  have hbr_E :=
    treeBranch_filter_avg Φ (c₀ := c₀) true hLLL hD hk hchild_ih hchild_summ (fun T => Even T.card)
  have hbr_O :=
    treeBranch_filter_avg Φ (c₀ := c₀) false hLLL hD hk hchild_ih hchild_summ (fun T => Odd T.card)
  have hsum_on_sol : ∀ f g : Assignment V Q → ℝ, (∀ X ∈ Φ.solSet (𝒟.erase c₀), f X = g X) →
      ∑ X, Φ.solMeasure (𝒟.erase c₀) X * f X = ∑ X, Φ.solMeasure (𝒟.erase c₀) X * g X :=
    fun f g h => Finset.sum_congr rfl fun X _ => by
      by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
      · rw [h X hX]
      · simp [CSPFormula.solMeasure, hX]
  have hne_s : ∀ T ∈ 𝔗, w T ≠ 0 → pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = some T) ≠ 0 :=
    fun T hT hw => by rw [hprop.1, ite_eq_left hT]; exact hw
  have hfalse_inl : ∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y,
      pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inl Y) =
        if Y = X then (1 - r) / 2 else 0 := fun X hX Y => by
    rw [(houter false X hX).1 (fun x => x = Sum.inl Y),
      hprop_split _ ((1 / 2 : ℝ) * (if X = Y then 1 else 0))
        (fun _ => if X = Y then 1 else 0) (fun _ => 0) (fun _ => (hK_fn X).2.2.1 Y)
        (fun T hT _ => by
          simp only [updatePassKernel, (Finset.mem_filter.mp hT).2, ↓reduceIte]
          rw [addCost_prob _ _ _ (fun x => x = Sum.inl Y),
            costPure_prob _ (fun x => x = Sum.inl Y)]; simp)
        (fun T hT hw => (hK_fo X T (Finset.mem_filter.mp hT).2
          (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.1 Y)]
    simp_rw [mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← hpart_eo w]
    by_cases hYX : Y = X
    · subst hYX; simp only [↓reduceIte]; dsimp only [𝔗, w]; linarith [hw_diff]
    · simp [hYX, Ne.symm hYX]
  have hnuE_join : ∀ f : Finset C → Assignment V Q → ℝ,
      (∑ X, Φ.solMeasure (𝒟.erase c₀) X * (if Φ.violates c₀ X = true then f {c₀} X else 0)) +
      (∑ X, ∑ T ∈ 𝔗.filter (fun T => Even T.card), (w T * treeCondMeasure Φ 𝒟 c₀ T X) * f T X) =
      ∑ X, ∑ T ∈ 𝔗, nuEven Φ 𝒟 c₀ T X * f T X := fun f => by
    rw [add_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun X _ => ?_
    unfold nuEven; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun T hT => by simp [𝔗, w, hT]
    · rw [Finset.sum_eq_single {c₀}]
      · by_cases hv : Φ.violates c₀ X = true <;> simp [hv]
      · intro _ _ hne; simp [hne]
      · intro h; exact absurd (singleton_mem_twoTrees Φ hc₀) h
  have hnuO_eq : ∀ f : Finset C → Assignment V Q → ℝ,
      ∑ X, ∑ T ∈ 𝔗.filter (fun T => Odd T.card), (w T * treeCondMeasure Φ 𝒟 c₀ T X) * f T X =
      ∑ X, ∑ T ∈ 𝔗, nuOdd Φ 𝒟 c₀ T X * f T X := fun f =>
    Finset.sum_congr rfl fun X _ => by
      unfold nuOdd; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun T hT => by simp [𝔗, w, hT]
  have hhalf : ∀ f : Assignment V Q → ℝ, ∑ X, Φ.solMeasure (𝒟.erase c₀) X * ((1 / 2 : ℝ) * f X) =
      (1 / 2 : ℝ) * ∑ X, Φ.solMeasure (𝒟.erase c₀) X * f X := fun f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hind : ∀ (Y : Assignment V Q) (c : ℝ),
      ∑ X, Φ.solMeasure (𝒟.erase c₀) X * (c * (if X = Y then (1 : ℝ) else 0)) =
        c * Φ.solMeasure (𝒟.erase c₀) Y := fun Y c => by
    rw [Finset.sum_eq_single Y (fun _ _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ Y) h)]
    simp [mul_comm]
  refine ⟨?_, ?_, hfalse_inl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y
    rw [hsum_on_sol _ (fun X => (1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then
      (if X = Y then 1 else 0) else 0)) fun X hX => by
        rw [(houter true X hX).1 (fun x => x = Sum.inl Y),
          hprop_true_sum _
            ((1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then (if X = Y then 1 else 0) else 0))
            0 (fun _ => 0)
            (fun h => by rw [(hK_true X none h).2.2.1 Y]; ring)
            (fun T hT hw => by
              rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.1 Y]; ring)
            (fun T hT hw => by
              rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.1 Y]; ring)]
        simp,
      hhalf, Finset.sum_eq_single Y (fun _ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ Y) h)]
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [show (if Φ.satisfies c₀ Y = true then (1 / 2 : ℝ) * Φ.solMeasure (𝒟.erase c₀) Y else 0) =
      (1 / 2 : ℝ) * (if Φ.satisfies c₀ Y = true then Φ.solMeasure (𝒟.erase c₀) Y else 0) by
      split_ifs <;> ring, hsat_rel Y]; ring
  · intro Y
    let cY : Assignment V Q → ℝ := fun X => (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
      pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) (fun s => s.1 = Sum.inr Y) else 0)
    rw [hsum_on_sol _ (fun X => cY X +
      ((1 / 2 : ℝ) * (1 - ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T)) * (if X = Y then 1 else 0) +
      (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T *
        pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X) (fun s => s.1 = Sum.inr Y))
      fun X hX => by
        rw [(houter true X hX).1 (fun x => x = Sum.inr Y),
          hprop_true_sum _ (cY X) (if X = Y then 1 else 0)
            (fun T => pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X)
              (fun s => s.1 = Sum.inr Y))
            (fun h => by
              rw [(hK_true X none h).2.2.2.1 Y, costPure_prob _ (fun x => x = Sum.inr Y)]
              simp [cY])
            (fun T hT hw => by
              rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.1 Y]
              simp [cY, (Finset.mem_filter.mp hT).2])
            (fun T hT hw => by
              rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.1 Y]
              simp only [Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hT).2, ↓reduceIte]
              rw [costPure_prob _ (fun x => x = Sum.inr Y)]; simp [cY])]]
    dsimp only [cY]; simp_rw [mul_add, Finset.sum_add_distrib, hhalf]; rw [hind Y]
    have hcomb := hnuE_join fun T X =>
      pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) (fun s => s.1 = Sum.inr Y)
    have hwd := congrArg (· * Φ.solMeasure (𝒟.erase c₀) Y) hw_diff; rw [sub_mul] at hwd
    dsimp only [𝔗, w] at hcomb ⊢; rw [hbr_E.1 Y]; linarith [hpr_true.1 Y, hwd]
  · intro X hX
    have hret : ∑ Y, pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.1 = Sum.inl Y) =
        (1 - r) / 2 := by
      simp_rw [hfalse_inl X hX]
      rw [Finset.sum_eq_single X (fun _ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ X) h)]; simp
    have htot := pmfProb_eq_sum_fst (updatePassPMF Φ 𝒟 c₀ false childUpd X)
    rw [Fintype.sum_sum_type] at htot; exact ⟨hret, by linarith⟩
  · intro Y; rw [hsum_on_sol _ _ fun X hX => hfalse_inl X hX Y]
    rw [Finset.sum_eq_single Y (fun _ _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ Y) h)]; simp [mul_comm]
  · intro Y
    rw [hsum_on_sol _ (fun X => ((1 / 2 : ℝ) * (1 - ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T)) *
      (if X = Y then 1 else 0) + (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T *
        pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X) (fun s => s.1 = Sum.inr Y))
      fun X hX => by
        rw [(houter false X hX).1 (fun x => x = Sum.inr Y),
          hprop_false_sum _ ((1 / 2 : ℝ) * (if X = Y then 1 else 0)) 0
            (fun T => pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)
              (fun s => s.1 = Sum.inr Y))
            (fun _ => (hK_fn X).2.2.2.1 Y)
            (fun T hT _ => by
              simp only [updatePassKernel, (Finset.mem_filter.mp hT).2, ↓reduceIte]
              rw [addCost_prob _ _ _ (fun x => x = Sum.inr Y),
                costPure_prob _ (fun x => x = Sum.inr Y)]; simp)
            (fun T hT hw => (hK_fo X T (Finset.mem_filter.mp hT).2
              (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.1 Y)]; ring]
    simp_rw [mul_add, Finset.sum_add_distrib, hhalf]; rw [hind Y]
    have hnu := hnuO_eq fun T X =>
      pmfProb (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) (fun s => s.1 = Sum.inr Y)
    dsimp only [𝔗, w] at hnu ⊢; rw [hbr_O.1 Y, hnu, hpr_false.1 Y]; ring
  · intro op X; by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
    · exact ⟨(houter op X hX).2.1, (houter op X hX).2.2.2.1⟩
    · unfold updatePassPMF; rw [ite_eq_right hX]
      exact ⟨(costPure_cost _).1, (costPure_cost _).2.2.1⟩
  · intro op
    have hcq : (∑ T ∈ 𝔗.filter (fun T => Even T.card),
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * Q_upd) +
        (∑ T ∈ 𝔗.filter (fun T => Odd T.card),
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * Q_upd) = W_br * Q_upd := by
      rw [hpart_eo, Finset.sum_mul]
    cases op
    · rw [hsum_on_sol _ (fun X => pmfExpQueries (proposePMF Φ 𝒟 c₀) + (1 / 2 : ℝ) *
        ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T *
          pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)) fun X hX => by
        rw [(houter false X hX).2.2.1, hprop_false_sum _ 0 0 _ (fun _ => (hK_fn X).2.2.2.2.1)
          (fun T hT _ => by
            simp [updatePassKernel, (Finset.mem_filter.mp hT).2,
              (addCost_pure_qt 0 1 (Sum.inl X : Assignment V Q ⊕ Assignment V Q)).2.1])
          (fun T hT hw => by
            rw [(hK_fo X T (Finset.mem_filter.mp hT).2
              (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.2.1]; ring)]; ring]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμm_sum1, one_mul, hhalf]
      have hbo := hbr_O.2.1
      have hnu := hnuO_eq fun T X => pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X)
      dsimp only [𝔗, w] at hcq hnu ⊢; rw [hnu] at hbo; linarith [hprop.2.2.1, hpr_false.2.1]
    · let cQ : Assignment V Q → ℝ := fun X => (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        (if Φ.violates c₀ X = true then
          pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0)
      rw [hsum_on_sol _ (fun X => pmfExpQueries (proposePMF Φ 𝒟 c₀) + (cQ X +
          ((1 / 2 : ℝ) * (1 - ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T)) * 0 +
          (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T *
            pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X))) fun X hX => by
        rw [(houter true X hX).2.2.1, hprop_true_sum _ (cQ X) 0
          (fun T => pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X))
          (fun h => by rw [(hK_true X none h).2.2.2.2.1, (costPure_cost _).2.1])
          (fun T hT hw => by
            rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.2.1]
            simp [cQ, (Finset.mem_filter.mp hT).2])
          (fun T hT hw => by
            rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.2.1]
            simp [cQ, Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hT).2,
              (costPure_cost _).2.1])]]
      dsimp only [cQ]
      simp_rw [mul_zero, add_zero, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμm_sum1,
        one_mul, hhalf]
      have hnu := hnuE_join fun T X => pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X)
      dsimp only [𝔗, w] at hcq hnu ⊢; linarith [hprop.2.2.1, hbr_E.2.1, hpr_true.2.1]
  · intro op
    have hct : (∑ T ∈ 𝔗.filter (fun T => Even T.card),
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * T_upd) +
        (∑ T ∈ 𝔗.filter (fun T => Odd T.card),
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * w T * T_upd) = W_br * T_upd := by
      rw [hpart_eo, Finset.sum_mul]
    have hpt : pmfExpSteps (proposePMF Φ 𝒟 c₀) ≤ 1000 * S :=
      hprop.2.2.2.2.trans_eq (by dsimp [S, Γ]; ring)
    rw [show 1005 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 = 1005 * S by dsimp [S, Γ]; ring]
    cases op
    · rw [hsum_on_sol _ (fun X => pmfExpSteps (proposePMF Φ 𝒟 c₀) + 1 + (1 / 2 : ℝ) *
        ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T *
          pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)) fun X hX => by
        rw [(houter false X hX).2.2.2.2, hprop_false_sum _ 1 1 _ (fun _ => (hK_fn X).2.2.2.2.2)
          (fun T hT _ => by
            simp [updatePassKernel, (Finset.mem_filter.mp hT).2,
              (addCost_pure_qt 0 1 (Sum.inl X : Assignment V Q ⊕ Assignment V Q)).2.2.2])
          (fun T hT hw => (hK_fo X T (Finset.mem_filter.mp hT).2
            (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.2.2)]; ring]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμm_sum1, one_mul, hhalf]
      have hbo : _ ≤ _ + S + _ := hbr_O.2.2
      have hnu := hnuO_eq fun T X => pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X)
      dsimp only [𝔗, w] at hct hnu ⊢; rw [hnu] at hbo; linarith [hpt, hpr_false.2.2, hS_ge]
    · let cT : Assignment V Q → ℝ := fun X => (1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2) +
        (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0)
      rw [hsum_on_sol _ (fun X => pmfExpSteps (proposePMF Φ 𝒟 c₀) + (cT X +
          ((1 / 2 : ℝ) * (1 - ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T)) * 0 +
          (1 / 2 : ℝ) * ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T *
            pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X))) fun X hX => by
        rw [(houter true X hX).2.2.2.2, hprop_true_sum _ (cT X) 0
          (fun T => pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X))
          (fun h => by rw [(hK_true X none h).2.2.2.2.2, (costPure_cost _).2.2.2])
          (fun T hT hw => by
            rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.2.2]
            simp [cT, (Finset.mem_filter.mp hT).2])
          (fun T hT hw => by
            rw [(hK_true X (some T) (hne_s T (Finset.mem_filter.mp hT).1 hw)).2.2.2.2.2]
            simp [cT, Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hT).2,
              (costPure_cost _).2.2.2])]]
      dsimp only [cT]
      simp_rw [mul_zero, add_zero, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμm_sum1,
        one_mul, hhalf]
      have hnu := hnuE_join fun T X => pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X)
      have hbe : _ ≤ _ + S + _ := hbr_E.2.2
      have hov : (1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2) ≤ S := by
        dsimp [S]; nlinarith [hW_le, hD2_ge, Nat.cast_nonneg (α := ℝ) k]
      dsimp only [𝔗, w] at hct hnu ⊢; linarith [hpt, hbe, hpr_true.2.2]

end UpdatePassSpec

/-! ### 2. Algorithm 4 (`updatePMF`), Lemma 16, and Theorem 1.3 -/

section MainSamplingTheorems

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- **Algorithm 4 (`Update(Φ, 𝒞, c₀, op, X)`)**: recursive dynamic sampler inserting (`op = true`)
or removing (`op = false`) constraint `c₀ ∈ 𝒞`, iterating `updatePassPMF` until returning `Sum.inl`.
The recursive oracle `childUpd` is guarded to strict subsets `𝒟 ⊆ 𝒞` with `d ∈ 𝒟`. -/
@[expose] noncomputable def updatePMF [Fintype C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool) (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  let childUpd : (𝒟 : Finset C) → (d : C) → (op' : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q) := fun 𝒟 d op' Y =>
    if _h : 𝒟.card < 𝒞.card ∧ 𝒟 ⊆ 𝒞 ∧ d ∈ 𝒟 then updatePMF Φ 𝒟 d op' Y else costPure Y
  iterLoopOrPure (updatePassPMF Φ 𝒞 c₀ op childUpd) (PMF.pure X) X
termination_by 𝒞.card
decreasing_by exact _h.1

/-- Expected number of direct recursive calls of `Update` per top-level invocation is `< 1 / 4`. -/
lemma update_branching_factor_lt_quarter [Finite C] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒞) :
    (1 - Φ.marginalViolProb 𝒞 c₀)⁻¹ *
      (∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T) < 1 / 4 := by
  set r := Φ.marginalViolProb 𝒞 c₀; set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  obtain ⟨hpΓ, hp_lt, hH_lt, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  change p * Γ < 1 / 10.87 at hpΓ; change H < 9 / 8 at hH_lt
  have hmb := Φ.marginalViolProb_bounds hLLL hc₀
  have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL.violProb_le c₀ hc₀])
  have h1mr_gt : (9 / 10 : ℝ) < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hW_le : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T ≤
      (7 / 5) * (p * Γ * H) := by
    calc ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T
        ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀, (Γ * (T.card : ℝ)) * (p * H) ^ T.card :=
          Finset.sum_le_sum fun T hT => by
            have hlen : ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) ≤ Γ * (T.card : ℝ) := by
              have hnat := nbrTwoList_length_le Φ hLLL.depDeg_le hT
              have : ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) ≤ (((D + 1) ^ 2 * T.card : ℕ) : ℝ) := by
                exact_mod_cast hnat
              simpa [Γ] using this
            exact mul_le_mul hlen (treeWeight_le_pow Φ hLLL hD hT).2.2
              (treeWeight_le_pow Φ hLLL hD hT).1 (by positivity)
      _ = Γ * ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Γ * ((7 / 5) * p * H) :=
          mul_le_mul_of_nonneg_left (sum_card_mul_pow_le Φ hLLL hD) (sq_nonneg ((D : ℝ) + 1))
      _ = (7 / 5) * (p * Γ * H) := by ring
  have hpΓH : p * Γ * H ≤ (1 / 10.87) * (9 / 8) := by
    have := mul_le_mul_of_nonneg_left hH_lt.le
      (mul_nonneg hLLL.p_nonneg (sq_nonneg ((D : ℝ) + 1)))
    nlinarith
  have hW_lt : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T <
      (1 - r) * (1 / 4) := by linarith
  have hmul := mul_lt_mul_of_pos_left hW_lt (inv_pos.mpr h1mr_pos)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1mr_pos), one_mul] at hmul

/-- **Lemma 16 (`lem:samp-insert-erase-completed`)**: exactness and efficiency of Algorithm 4
(`updatePMF`). Under `Φ.SatisfiesCountingLLL 𝒞 p D` with `1 ≤ D` and maximum constraint width
`k`, for every `𝒟 ⊆ 𝒞` and `c₀ ∈ 𝒟`:
1. `op = true` transports `μ_{𝒟 \ {c₀}}` exactly to `μ_𝒟`;
2. `op = false` transports `μ_𝒟` exactly to `μ_{𝒟 \ {c₀}}`;
3. Query and running-time expectations are summable for every `op` and `X`;
4. Averaged over the input distribution, `updatePMF` uses `≤ 700` expected oracle queries and
   `≤ 3500 * (k + 1) * (D + 1)^2` expected steps. -/
theorem updatePMF_correctness_and_efficiency [Fintype C] (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟,
      (∀ Y : Assignment V Q,
        ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
          pmfProb (updatePMF Φ 𝒟 c₀ true X) (fun s => s.1 = Y) = Φ.solMeasure 𝒟 Y) ∧
      (∀ Y : Assignment V Q,
        ∑ X : Assignment V Q, Φ.solMeasure 𝒟 X *
          pmfProb (updatePMF Φ 𝒟 c₀ false X) (fun s => s.1 = Y) =
        Φ.solMeasure (𝒟.erase c₀) Y) ∧
      (∀ (op : Bool) (X : Assignment V Q),
        Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.1 : ℝ)) ∧
        Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.2 : ℝ))) ∧
      (∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpQueries (updatePMF Φ 𝒟 c₀ true X) ≤ 700) ∧
      (∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpSteps (updatePMF Φ 𝒟 c₀ true X) ≤ 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) ∧
      (∑ X : Assignment V Q, Φ.solMeasure 𝒟 X *
        pmfExpQueries (updatePMF Φ 𝒟 c₀ false X) ≤ 700) ∧
      (∑ X : Assignment V Q, Φ.solMeasure 𝒟 X *
        pmfExpSteps (updatePMF Φ 𝒟 c₀ false X) ≤ 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) := by
  classical
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set S : ℝ := ((k : ℝ) + 1) * Γ
  set Q_upd : ℝ := 700
  set T_upd : ℝ := 3500 * S
  have hS_nn : 0 ≤ S := by positivity
  have hT_eq : 3500 * ((k : ℝ) + 1) * Γ = T_upd := by dsimp [T_upd, S]; ring
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePMF Φ 𝒟 c₀ true X) (fun s => s.1 = Y) = Φ.solMeasure 𝒟 Y) ∧
      (∀ Y, ∑ X, Φ.solMeasure 𝒟 X *
        pmfProb (updatePMF Φ 𝒟 c₀ false X) (fun s => s.1 = Y) = Φ.solMeasure (𝒟.erase c₀) Y) ∧
      (∀ (op : Bool) (X : Assignment V Q),
        Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.1 : ℝ)) ∧
        Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.2 : ℝ))) ∧
      (∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExpQueries (updatePMF Φ 𝒟 c₀ true X) ≤ Q_upd) ∧
      (∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExpSteps (updatePMF Φ 𝒟 c₀ true X) ≤ T_upd) ∧
      (∑ X, Φ.solMeasure 𝒟 X * pmfExpQueries (updatePMF Φ 𝒟 c₀ false X) ≤ Q_upd) ∧
      (∑ X, Φ.solMeasure 𝒟 X * pmfExpSteps (updatePMF Φ 𝒟 c₀ false X) ≤ T_upd) by
    intro 𝒟 h𝒟 c₀ hc₀; simpa only [hT_eq] using h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    have hk_D : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k := fun c hc => hk c (h𝒟 hc)
    have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
      Φ.partitionFun_pos_of_countingLLL (hLLL_D.mono hℰ)
    have hpos_p : 0 < Φ.partitionFun 𝒟 := hpos_D 𝒟 Finset.Subset.rfl
    have hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀) := hpos_D _ (Finset.erase_subset c₀ 𝒟)
    let μ_p := solMeasurePMF Φ 𝒟 hpos_p
    let μ_m := solMeasurePMF Φ (𝒟.erase c₀) hpos_m
    set r : ℝ := Φ.marginalViolProb 𝒟 c₀
    set q : ℝ := (1 + r) / 2
    set s_ret : ℝ := (1 - r) / 2
    set W_br : ℝ := ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T
    have hc := lemma17_constants hLLL_D.p_nonneg hD hLLL_D.lll
    have hmb := Φ.marginalViolProb_bounds hLLL_D hc₀
    have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL_D.violProb_le c₀ hc₀])
    have h1mr_gt : (9 / 10 : ℝ) < 1 - r := by linarith [hc.2.1]
    have h1mr_pos : 0 < 1 - r := by linarith
    have hs_pos : 0 < s_ret := by dsimp [s_ret]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith [hmb.1]
    have hq1 : q < 1 := by dsimp [q]; linarith
    have h2mr_le : 2 / (1 - r) ≤ 20 / 9 := by
      rw [div_le_div_iff₀ h1mr_pos (by norm_num)]; linarith
    have hbr : (1 - r)⁻¹ * W_br < 1 / 4 :=
      update_branching_factor_lt_quarter Φ hLLL_D hD hc₀
    have hpow_eq : ∀ j : ℕ, ENNReal.ofReal (q ^ j) = (ENNReal.ofReal q) ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j' ihj => rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hq0 j'), ihj]
    have hgeom_lim : Tendsto (fun j : ℕ => (ENNReal.ofReal q) ^ j) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      rw [ENNReal.ofReal_zero] at h1; exact h1.congr fun j => hpow_eq j
    have hgeom_tsum : ∑' j : ℕ, (ENNReal.ofReal q) ^ j = ENNReal.ofReal (2 / (1 - r)) := by
      have hs := hasSum_geometric_of_lt_one hq0 hq1
      have h1mq : (2 / (1 - r) : ℝ) = (1 - q)⁻¹ := by
        rw [show (1 - q : ℝ) = (1 - r) / 2 by dsimp [q]; ring, inv_div]
      rw [h1mq, ← hs.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hq0 j) hs.summable]
      exact tsum_congr fun j => (hpow_eq j).symm
    let childUpd : (ℰ : Finset C) → (d : C) → (op' : Bool) → Assignment V Q →
        CostedPMF (Assignment V Q) := fun ℰ d op' Y =>
      if h : ℰ.card < 𝒟.card ∧ ℰ ⊆ 𝒟 ∧ d ∈ ℰ then updatePMF Φ ℰ d op' Y else costPure Y
    have hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd := fun ℰ hℰ hlt d hd => by
      have hrec := ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd
      have hce : ∀ op' X, childUpd ℰ d op' X = updatePMF Φ ℰ d op' X := fun op' X =>
        dite_eq_left (⟨hlt, hℰ, hd⟩ : ℰ.card < 𝒟.card ∧ ℰ ⊆ 𝒟 ∧ d ∈ ℰ)
      simpa only [hce] using
        ⟨hrec.1, hrec.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
    have hchild_summ : ChildUpdSumm childUpd := fun ℰ d op' X => by
      dsimp only [childUpd]; split_ifs with h
      · exact (ih ℰ.card (hcard ▸ h.1) ℰ (h.2.1.trans h𝒟) rfl d h.2.2).2.2.1 op' X
      · exact ⟨(costPure_cost X).1, (costPure_cost X).2.2.1⟩
    have hpass := updatePassPMF_spec Φ hLLL_D hD hc₀ hk_D childUpd hchild_ih hchild_summ
    let step_t := updatePassPMF Φ 𝒟 c₀ true childUpd
    let step_f := updatePassPMF Φ 𝒟 c₀ false childUpd
    have hμm_nn : ∀ X, 0 ≤ Φ.solMeasure (𝒟.erase c₀) X := fun X => by
      rw [← solMeasurePMF_toReal Φ hpos_m]; exact ENNReal.toReal_nonneg
    have hpw_of_mass : ∀ (op : Bool),
        (∀ j, loopContMass (updatePassPMF Φ 𝒟 c₀ op childUpd) μ_m j = (ENNReal.ofReal q) ^ j) →
        ∃ hterm : ∀ X, Tendsto (loopContMass (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X))
          atTop (𝓝 0),
          (∀ X, updatePMF Φ 𝒟 c₀ op X =
            iterLoopPMF (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X) (hterm X)) ∧
          (∀ X, Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.1 : ℝ)) ∧
            Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.2 : ℝ))) := fun op hm => by
      set st := updatePassPMF Φ 𝒟 c₀ op childUpd
      have hterm_fin : ∀ X, ∃ ht : Tendsto (loopContMass st (PMF.pure X)) atTop (𝓝 0),
          ∑' j, loopContMass st (PMF.pure X) j ≠ ⊤ := fun X => by
        by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
        · have hsc := pure_le_partitionFun_mul_solMeasurePMF Φ hpos_m hX
          refine ⟨loopContMass_tendsto_of_scale st (PMF.pure X) μ_m _ (ENNReal.natCast_ne_top _)
            hsc (hgeom_lim.congr fun j => (hm j).symm), ?_⟩
          have hle : ∀ j, loopContMass st (PMF.pure X) j ≤
              (Φ.partitionFun (𝒟.erase c₀) : ℝ≥0∞) * (ENNReal.ofReal q) ^ j := fun j => by
            rw [← hm j, loopContMass_eq_tsum_law, loopContMass_eq_tsum_law, ← ENNReal.tsum_mul_left]
            exact tsum_le_tsum fun Y => loopContLaw_mono_scale st _ _ _ hsc j Y
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (hgeom_tsum ▸ (@ENNReal.ofReal_ne_top (2 / (1 - r)))))
            ((tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_left)
        · have hst0 : st X = costPure (Sum.inl X) := by
            dsimp only [st]; unfold updatePassPMF; exact ite_eq_right hX
          have hc0 : ∀ Y, stepContProb st X Y = 0 := fun Y => by
            rw [stepContProb_eq_ofReal_pmfProb, hst0, costPure_prob _ (fun x => x = Sum.inr Y)]
            simp
          have hl0 : ∀ j Y, loopContLaw st (PMF.pure X) (j + 1) Y = 0 := fun j => by
            induction j with
            | zero =>
              intro Y; rw [loopContLaw_succ]; simp_rw [loopContLaw_zero, PMF.pure_apply]
              rw [tsum_eq_single X]
              · simp [hc0]
              · intro Z hZ; simp [hZ]
            | succ k ihk =>
              intro Y; rw [loopContLaw_succ]
              exact tsum_eq_zero_iff.mpr fun Z => by rw [ihk Z, zero_mul]
          have hm0 : ∀ j, loopContMass st (PMF.pure X) (j + 1) = 0 := fun j => by
            rw [loopContMass_eq_tsum_law]; exact tsum_eq_zero_iff.mpr (hl0 j)
          refine ⟨tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun j hj => by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
            exact (hm0 k).symm⟩), ?_⟩
          rw [tsum_eq_single 0 fun j hj => by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; exact hm0 k, loopContMass_zero]
          exact ENNReal.one_ne_top
      refine ⟨fun X => (hterm_fin X).choose, fun X => ?_, fun X => ?_⟩
      · rw [updatePMF, iterLoopOrPure]; exact dite_eq_left (hterm_fin X).choose
      · have hdef : updatePMF Φ 𝒟 c₀ op X = iterLoopPMF st (PMF.pure X) (hterm_fin X).choose := by
          rw [updatePMF, iterLoopOrPure]; exact dite_eq_left (hterm_fin X).choose
        rw [hdef]
        exact ⟨iterLoopPMF_summable_of_contMass_tsum st X _ (hterm_fin X).choose_spec Prod.fst rfl
          (fun _ _ => rfl) (fun Y => (hpass.2.2.2.2.2.2.1 op Y).1),
          iterLoopPMF_summable_of_contMass_tsum st X _ (hterm_fin X).choose_spec Prod.snd rfl
          (fun _ _ => rfl) (fun Y => (hpass.2.2.2.2.2.2.1 op Y).2)⟩
    have hcost_of_occ : ∀ (op : Bool) (μ₀ : PMF (Assignment V Q))
        (hterm₀ : Tendsto (loopContMass (updatePassPMF Φ 𝒟 c₀ op childUpd) μ₀) atTop (𝓝 0))
        (hterm : ∀ X, Tendsto (loopContMass (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X))
          atTop (𝓝 0))
        (hdef : ∀ X, updatePMF Φ 𝒟 c₀ op X =
          iterLoopPMF (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X) (hterm X))
        (hs : ∀ X, Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.1 : ℝ)) ∧
          Summable (fun z => (updatePMF Φ 𝒟 c₀ op X z).toReal * (z.2.2 : ℝ)))
        (hocc : ∀ X, ∑' j, loopContLaw (updatePassPMF Φ 𝒟 c₀ op childUpd) μ₀ j X =
          ENNReal.ofReal (2 / (1 - r)) * μ_m X),
        (∑ X, (μ₀ X).toReal * pmfExpQueries (updatePMF Φ 𝒟 c₀ op X) ≤ Q_upd) ∧
        (∑ X, (μ₀ X).toReal * pmfExpSteps (updatePMF Φ 𝒟 c₀ op X) ≤ T_upd) := by
      intro op μ₀ hterm₀ hterm hdef hs hocc
      set st := updatePassPMF Φ 𝒟 c₀ op childUpd
      have hbr_eq : (2 / (1 - r)) * ((1 / 2 : ℝ) * W_br) = (1 - r)⁻¹ * W_br := by
        field_simp [ne_of_gt h1mr_pos]
      have hwald_f : ∀ (f : ℕ × ℕ → ℕ) (B_pass B_tot : ℝ), f (0, 0) = 0 →
          (∀ p₁ p₂, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂) →
          (∀ X, Summable (fun z => (st X z).toReal * (f z.2 : ℝ))) →
          (∀ X, Summable (fun z =>
            (iterLoopPMF st (PMF.pure X) (hterm X) z).toReal * (f z.2 : ℝ))) →
          (∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExp (st X) (fun z => (f z.2 : ℝ)) ≤ B_pass) →
          0 ≤ B_tot → (2 / (1 - r)) * B_pass ≤ B_tot →
          ∑ X, (μ₀ X).toReal * pmfExp (updatePMF Φ 𝒟 c₀ op X) (fun z => (f z.2 : ℝ)) ≤ B_tot := by
        intro f B_pass B_tot hf0 hf_add hst_s hlp_s havg hB0 hB_le
        simp_rw [hdef]
        refine iterLoopPMF_cost_avg_le st μ₀ hterm₀ hterm f hf0 hf_add hlp_s hB0 ?_
        rw [tsum_comm]; simp_rw [ENNReal.tsum_mul_right, hocc, mul_assoc]
        rw [tsum_fintype, ← Finset.mul_sum]
        have hrew : ∀ X, μ_m X * (∑' w, st X w * (f w.2 : ℝ≥0∞)) =
            ENNReal.ofReal (Φ.solMeasure (𝒟.erase c₀) X * pmfExp (st X) (fun w => (f w.2 : ℝ))) :=
          fun X => by
            rw [solMeasurePMF_apply,
              tsum_ennreal_eq_ofReal_pmfExp (st X) (fun w => f w.2) (hst_s X),
              ENNReal.ofReal_mul (hμm_nn X)]
        simp_rw [hrew]
        have hnn : ∀ X ∈ (Finset.univ : Finset (Assignment V Q)),
            0 ≤ Φ.solMeasure (𝒟.erase c₀) X * pmfExp (st X) (fun w => (f w.2 : ℝ)) :=
          fun X _ => mul_nonneg (hμm_nn X) (tsum_nonneg fun _ => by positivity)
        rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left havg (by positivity)).trans hB_le)
      refine ⟨hwald_f Prod.fst (204 + (1 / 2) * W_br * Q_upd) Q_upd rfl (fun _ _ => rfl)
        (fun X => (hpass.2.2.2.2.2.2.1 op X).1) (fun X => by simpa [hdef] using (hs X).1)
        (hpass.2.2.2.2.2.2.2.1 op) (by positivity) ?_,
        hwald_f Prod.snd (1005 * S + (1 / 2) * W_br * T_upd) T_upd rfl (fun _ _ => rfl)
        (fun X => (hpass.2.2.2.2.2.2.1 op X).2) (fun X => by simpa [hdef] using (hs X).2)
        ((hpass.2.2.2.2.2.2.2.2 op).trans_eq (by dsimp [S, Γ]; ring)) (by positivity) ?_⟩
      · have : (2 / (1 - r)) * (204 + (1 / 2) * W_br * Q_upd) =
            (2 / (1 - r)) * 204 + ((1 - r)⁻¹ * W_br) * Q_upd := by rw [← hbr_eq]; ring
        dsimp only [Q_upd] at this ⊢; linarith
      · have : (2 / (1 - r)) * (1005 * S + (1 / 2) * W_br * T_upd) =
            (2 / (1 - r)) * 1005 * S + ((1 - r)⁻¹ * W_br) * (3500 * S) := by
          rw [← hbr_eq]; dsimp [T_upd]; ring
        dsimp only [T_upd]; nlinarith [h2mr_le, hbr, hS_nn]
    have hret_t : ∀ Y, ∑' X, μ_m X * stepRetProb step_t X Y = ENNReal.ofReal s_ret * μ_p Y := by
      intro Y; rw [tsum_fintype]; dsimp only [μ_m, μ_p]
      simp_rw [solMeasurePMF_apply, stepRetProb_eq_ofReal_pmfProb, ← ENNReal.ofReal_mul (hμm_nn _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (hμm_nn X) (pmfProb_nonneg _ _))]
      dsimp only [s_ret, step_t]; rw [hpass.1 Y, ENNReal.ofReal_mul hs_pos.le]
    have hcont_t : ∀ Y, ∑' X, μ_m X * stepContProb step_t X Y = ENNReal.ofReal q * μ_m Y := by
      intro Y; rw [tsum_fintype]; dsimp only [μ_m]
      simp_rw [solMeasurePMF_apply, stepContProb_eq_ofReal_pmfProb, ← ENNReal.ofReal_mul (hμm_nn _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (hμm_nn X) (pmfProb_nonneg _ _))]
      dsimp only [q, step_t]; rw [hpass.2.1 Y, ENNReal.ofReal_mul hq0]
    have hlaw_t : ∀ j Y, loopContLaw step_t μ_m j Y = (ENNReal.ofReal q) ^ j * μ_m Y := fun j => by
      induction j with
      | zero => intro Y; rw [loopContLaw_zero, pow_zero, one_mul]
      | succ k ihk =>
        intro Y; rw [loopContLaw_succ]; simp_rw [ihk, mul_assoc]
        rw [ENNReal.tsum_mul_left, hcont_t Y, ← mul_assoc, ← pow_succ]
    have hmass_t : ∀ j, loopContMass step_t μ_m j = (ENNReal.ofReal q) ^ j := fun j => by
      rw [loopContMass_eq_tsum_law]; simp_rw [hlaw_t]
      rw [ENNReal.tsum_mul_left, μ_m.tsum_coe, mul_one]
    have hterm_t0 : Tendsto (loopContMass step_t μ_m) atTop (𝓝 0) :=
      hgeom_lim.congr fun j => (hmass_t j).symm
    obtain ⟨hterm_t, hdef_t, hsumm_t⟩ := hpw_of_mass true hmass_t
    have htr_true : ∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePMF Φ 𝒟 c₀ true X) (fun s => s.1 = Y) = Φ.solMeasure 𝒟 Y := fun Y => by
      simp_rw [← solMeasurePMF_toReal Φ hpos_m, hdef_t]
      rw [iterLoopPMF_marginal_avg step_t μ_m hterm_t0 hterm_t Y]
      have hrl : ∀ j, loopRetLaw step_t μ_m j Y =
          (ENNReal.ofReal q) ^ j * (ENNReal.ofReal s_ret * μ_p Y) := fun j => by
        rw [loopRetLaw_eq]; simp_rw [hlaw_t, mul_assoc]; rw [ENNReal.tsum_mul_left, hret_t Y]
      simp_rw [hrl]; rw [ENNReal.tsum_mul_right, hgeom_tsum, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        show (2 / (1 - r)) * s_ret = 1 by dsimp [s_ret]; field_simp [ne_of_gt h1mr_pos],
        ENNReal.ofReal_one, one_mul, solMeasurePMF_toReal]
    have hcost_t := hcost_of_occ true μ_m hterm_t0 hterm_t hdef_t hsumm_t fun X => by
      change ∑' j, loopContLaw step_t μ_m j X = _
      simp_rw [hlaw_t]; rw [ENNReal.tsum_mul_right, hgeom_tsum]
    have hret_f_pt : ∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y,
        stepRetProb step_f X Y = if Y = X then ENNReal.ofReal s_ret else 0 := fun X hX Y => by
      rw [stepRetProb_eq_ofReal_pmfProb]; dsimp only [s_ret, step_f]; rw [hpass.2.2.1 X hX Y]
      by_cases hYX : Y = X <;> simp [r, hYX]
    have hcont_f_sum : ∀ X ∈ Φ.solSet (𝒟.erase c₀),
        ∑' Y, stepContProb step_f X Y = ENNReal.ofReal q := fun X hX => by
      rw [tsum_fintype]; simp_rw [stepContProb_eq_ofReal_pmfProb]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pmfProb_nonneg _ _]
      dsimp only [q, step_f]; rw [(hpass.2.2.2.1 X hX).2]
    have hcont_f_m : ∀ Y, ENNReal.ofReal s_ret * μ_p Y +
        ∑' X, μ_m X * stepContProb step_f X Y = μ_m Y := fun Y => by
      have hreal : s_ret * Φ.solMeasure 𝒟 Y +
          ∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfProb (step_f X) (fun s => s.1 = Sum.inr Y) =
          Φ.solMeasure (𝒟.erase c₀) Y := by
        dsimp only [s_ret, step_f]; linarith [hpass.2.2.2.2.2.1 Y]
      have hμp_nn : 0 ≤ Φ.solMeasure 𝒟 Y := by
        rw [← solMeasurePMF_toReal Φ hpos_p]; exact ENNReal.toReal_nonneg
      have h1 := congrArg ENNReal.ofReal hreal
      rw [ENNReal.ofReal_add (mul_nonneg hs_pos.le hμp_nn)
        (Finset.sum_nonneg fun X _ => mul_nonneg (hμm_nn X) (pmfProb_nonneg _ _)),
        ENNReal.ofReal_mul hs_pos.le,
        ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg (hμm_nn X) (pmfProb_nonneg _ _),
        ← solMeasurePMF_apply Φ hpos_m Y, ← solMeasurePMF_apply Φ hpos_p Y] at h1
      rw [tsum_fintype]
      simpa only [ENNReal.ofReal_mul (hμm_nn _), ← solMeasurePMF_apply Φ hpos_m,
        ← stepContProb_eq_ofReal_pmfProb] using h1
    have hμm_supp : ∀ Y ∉ Φ.solSet (𝒟.erase c₀), μ_m Y = 0 := fun Y hY => by
      rw [solMeasurePMF_apply, CSPFormula.solMeasure, ite_eq_right hY, ENNReal.ofReal_zero]
    have hμp_supp : ∀ Y ∉ Φ.solSet (𝒟.erase c₀), μ_p Y = 0 := fun Y hY => by
      rw [solMeasurePMF_apply, CSPFormula.solMeasure, ite_eq_right
        (fun h => hY ((CSPFormula.mem_solSet_iff Φ _ Y).mpr fun c hc =>
          (CSPFormula.mem_solSet_iff Φ 𝒟 Y).mp h c (Finset.mem_of_mem_erase hc))),
        ENNReal.ofReal_zero]
    have hstep_f_supp : ∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y ∉ Φ.solSet (𝒟.erase c₀),
        stepContProb step_f X Y = 0 := fun X hX Y hY => by
      have h0 := hcont_f_m Y; rw [hμm_supp Y hY] at h0
      have hts := (tsum_eq_zero_iff.mp (add_eq_zero.mp h0).2) X
      have hμX_ne : μ_m X ≠ 0 := by
        rw [solMeasurePMF_apply]; refine ne_of_gt (ENNReal.ofReal_pos.mpr ?_)
        unfold CSPFormula.solMeasure; rw [ite_eq_left hX]; positivity
      exact (mul_eq_zero.mp hts).resolve_left hμX_ne
    have hsupp_mass_f : ∀ (ν : PMF (Assignment V Q)), (∀ Y ∉ Φ.solSet (𝒟.erase c₀), ν Y = 0) →
        (∀ j, ∀ Y ∉ Φ.solSet (𝒟.erase c₀), loopContLaw step_f ν j Y = 0) ∧
        (∀ j, loopContMass step_f ν j = (ENNReal.ofReal q) ^ j) := fun ν hν => by
      have hsup : ∀ j, ∀ Y ∉ Φ.solSet (𝒟.erase c₀), loopContLaw step_f ν j Y = 0 := fun j => by
        induction j with
        | zero => intro Y hY; rw [loopContLaw_zero]; exact hν Y hY
        | succ k ihk =>
          intro Y hY; rw [loopContLaw_succ]; refine tsum_eq_zero_iff.mpr fun X => ?_
          by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
          · rw [hstep_f_supp X hX Y hY, mul_zero]
          · rw [ihk X hX, zero_mul]
      refine ⟨hsup, fun j => ?_⟩
      induction j with
      | zero => rw [loopContMass_zero, pow_zero]
      | succ k ihk =>
        rw [loopContMass_eq_tsum_law]; simp_rw [loopContLaw_succ]; rw [tsum_comm]
        have hstep_q : ∀ X, ∑' Y, loopContLaw step_f ν k X * stepContProb step_f X Y =
            loopContLaw step_f ν k X * ENNReal.ofReal q := fun X => by
          by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
          · rw [ENNReal.tsum_mul_left, hcont_f_sum X hX]
          · rw [hsup k X hX, zero_mul]; exact tsum_eq_zero_iff.mpr fun _ => zero_mul _
        simp_rw [hstep_q]; rw [ENNReal.tsum_mul_right, ← loopContMass_eq_tsum_law, ihk, pow_succ]
    have hmass_fm := (hsupp_mass_f μ_m hμm_supp).2
    have hmass_fp := (hsupp_mass_f μ_p hμp_supp).2
    have hterm_f0 : Tendsto (loopContMass step_f μ_p) atTop (𝓝 0) :=
      hgeom_lim.congr fun j => (hmass_fp j).symm
    obtain ⟨hterm_f, hdef_f, hsumm_f⟩ := hpw_of_mass false hmass_fm
    have htele : ∀ j Y, ENNReal.ofReal s_ret * loopContLaw step_f μ_p j Y +
        loopContLaw step_f μ_m (j + 1) Y = loopContLaw step_f μ_m j Y := fun j => by
      induction j with
      | zero => intro Y; rw [loopContLaw_zero, loopContLaw_zero, loopContLaw_succ]
                simp_rw [loopContLaw_zero]; exact hcont_f_m Y
      | succ k ihk =>
        intro Y
        have hmul : ∑' X, (ENNReal.ofReal s_ret * loopContLaw step_f μ_p k X +
            loopContLaw step_f μ_m (k + 1) X) * stepContProb step_f X Y =
            ∑' X, loopContLaw step_f μ_m k X * stepContProb step_f X Y :=
          tsum_congr fun X => by rw [ihk X]
        simp_rw [add_mul] at hmul; rw [tsum_add] at hmul; simp_rw [mul_assoc] at hmul
        rw [ENNReal.tsum_mul_left, ← loopContLaw_succ, ← loopContLaw_succ,
          ← loopContLaw_succ] at hmul
        exact hmul
    have htele_sum : ∀ N Y, (∑ j ∈ Finset.range N, ENNReal.ofReal s_ret *
        loopContLaw step_f μ_p j Y) + loopContLaw step_f μ_m N Y = μ_m Y := fun N Y => by
      induction N with
      | zero => simp [loopContLaw_zero]
      | succ M ihM => rw [Finset.sum_range_succ, add_assoc, htele M Y, ihM]
    have hsum_occ : ∀ Y, ∑' j, ENNReal.ofReal s_ret * loopContLaw step_f μ_p j Y = μ_m Y := by
      intro Y
      have htsum : Tendsto (fun N => ∑ j ∈ Finset.range N, ENNReal.ofReal s_ret *
          loopContLaw step_f μ_p j Y) atTop
          (𝓝 (∑' j, ENNReal.ofReal s_ret * loopContLaw step_f μ_p j Y)) :=
        CompleteLattice.summable.hasSum.tendsto_sum_nat
      have hlaw_lim : Tendsto (fun N => loopContLaw step_f μ_m N Y) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom_lim (fun _ => zero_le)
          fun N => by
            rw [← hmass_fm N, loopContMass_eq_tsum_law]
            exact le_tsum (loopContLaw step_f μ_m N) Y
      have hadd := htsum.add hlaw_lim
      simp_rw [htele_sum _ Y] at hadd; rw [add_zero] at hadd
      exact tendsto_nhds_unique hadd tendsto_const_nhds
    have htr_false : ∀ Y, ∑ X, Φ.solMeasure 𝒟 X *
        pmfProb (updatePMF Φ 𝒟 c₀ false X) (fun s => s.1 = Y) =
        Φ.solMeasure (𝒟.erase c₀) Y := fun Y => by
      simp_rw [← solMeasurePMF_toReal Φ hpos_p, hdef_f]
      rw [iterLoopPMF_marginal_avg step_f μ_p hterm_f0 hterm_f Y]
      have hrl : ∀ j, loopRetLaw step_f μ_p j Y =
          ENNReal.ofReal s_ret * loopContLaw step_f μ_p j Y := fun j => by
        rw [loopRetLaw_eq]
        by_cases hY : Y ∈ Φ.solSet (𝒟.erase c₀)
        · rw [tsum_eq_single Y]
          · rw [hret_f_pt Y hY Y, ite_eq_left rfl, mul_comm]
          · intro X hXY
            by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
            · rw [hret_f_pt X hX Y, ite_eq_right (Ne.symm hXY), mul_zero]
            · rw [(hsupp_mass_f μ_p hμp_supp).1 j X hX, zero_mul]
        · rw [(hsupp_mass_f μ_p hμp_supp).1 j Y hY, mul_zero]
          refine tsum_eq_zero_iff.mpr fun X => ?_
          by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
          · rw [hret_f_pt X hX Y, ite_eq_right (fun h : Y = X => hY (h ▸ hX)), mul_zero]
          · rw [(hsupp_mass_f μ_p hμp_supp).1 j X hX, zero_mul]
      simp_rw [hrl]; rw [hsum_occ Y, solMeasurePMF_toReal]
    have hcost_f := hcost_of_occ false μ_p hterm_f0 hterm_f hdef_f hsumm_f fun X => by
      have h1 := hsum_occ X; rw [ENNReal.tsum_mul_left] at h1
      have h2 := congrArg (ENNReal.ofReal (2 / (1 - r)) * ·) h1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (2 / (1 - r)) * s_ret = 1 by dsimp [s_ret]; field_simp [ne_of_gt h1mr_pos],
        ENNReal.ofReal_one, one_mul] at h2
      exact h2
    exact ⟨htr_true, htr_false, fun op X => Bool.rec (hsumm_f X) (hsumm_t X) op,
      by simpa only [μ_m, solMeasurePMF_toReal] using hcost_t.1,
      by simpa only [μ_m, solMeasurePMF_toReal] using hcost_t.2,
      by simpa only [μ_p, solMeasurePMF_toReal] using hcost_f.1,
      by simpa only [μ_p, solMeasurePMF_toReal] using hcost_f.2⟩

/-- Exact uniform CSP sampler (**Theorem 1.3**): draw a uniformly random assignment `X₀`
(charging `0` queries and `|V|` steps) and sequentially insert the constraints of `𝒞` using
`updatePMF`. -/
@[expose] noncomputable def exactSamplerPMF [Fintype C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    CostedPMF (Assignment V Q) :=
  let L := 𝒞.sort (· ≤ ·)
  let initPMF : CostedPMF (Assignment V Q) :=
    (uniformPMF (Assignment V Q)).map fun X => (X, 0, Fintype.card V)
  let insList : List (Assignment V Q → CostedPMF (Assignment V Q)) :=
    (List.finRange L.length).map fun i =>
      updatePMF Φ ((L.take (i.1 + 1)).toFinset) (L[i.1]'i.2) true
  costBind initPMF (seqKernel insList)

/-- **Theorem 1.3 (`thm:fpaus-sampling-LLL`)**: exact uniform sampling from the solution space of
a CSP satisfying the counting LLL condition (`1 ≤ D`, width `≤ k`), using `≤ 700 * |𝒞|` expected
oracle queries and `≤ |V| + 3500 * (k + 1) * (D + 1)^2 * |𝒞|` expected running-time steps. -/
theorem exact_sampling_near_linear_time [Fintype C] (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    (∀ Y : Assignment V Q,
      pmfProb (exactSamplerPMF Φ 𝒞) (fun s => s.1 = Y) = Φ.solMeasure 𝒞 Y) ∧
    Summable (fun z => (exactSamplerPMF Φ 𝒞 z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (exactSamplerPMF Φ 𝒞) ≤ 700 * (𝒞.card : ℝ) ∧
    Summable (fun z => (exactSamplerPMF Φ 𝒞 z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (exactSamplerPMF Φ 𝒞) ≤
      (Fintype.card V : ℝ) + 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (𝒞.card : ℝ) := by
  classical
  set L := 𝒞.sort (· ≤ ·)
  have hlen : L.length = 𝒞.card := Finset.length_sort (· ≤ ·)
  have hnd : L.Nodup := Finset.sort_nodup 𝒞 (· ≤ ·)
  have hsub : ∀ j : ℕ, (L.take j).toFinset ⊆ 𝒞 := fun j c hc =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
  have hpos_C : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟 := fun 𝒟 h𝒟 =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono h𝒟)
  have htake_eq : ∀ i : Fin L.length, L.take (i.1 + 1) = L.take i.1 ++ [L[i.1]'i.2] := fun i =>
    (List.take_add_one (l := L) (i := i.1)).trans (by simp)
  have hmem_succ : ∀ i : Fin L.length, L[i.1]'i.2 ∈ (L.take (i.1 + 1)).toFinset := fun i =>
    List.mem_toFinset.mpr (htake_eq i ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have herase : ∀ i : Fin L.length,
      ((L.take (i.1 + 1)).toFinset).erase (L[i.1]'i.2) = (L.take i.1).toFinset := fun i => by
    have hnot : L[i.1]'i.2 ∉ L.take i.1 := fun hm => by
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hm
      rw [List.length_take, min_eq_left (le_of_lt i.2)] at hj_lt; rw [List.getElem_take] at hj_eq
      have := (List.Nodup.getElem_inj_iff hnd).mp hj_eq; omega
    ext c
    simp only [htake_eq i, Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨hne, hc⟩ => hc.elim id (absurd · hne),
      fun hc => ⟨fun he => hnot (he ▸ hc), Or.inl hc⟩⟩
  let insList : List (Assignment V Q → CostedPMF (Assignment V Q)) :=
    (List.finRange L.length).map fun i =>
      updatePMF Φ ((L.take (i.1 + 1)).toFinset) (L[i.1]'i.2) true
  have hins_len : insList.length = L.length := by simp [insList]
  let laws : Fin (insList.length + 1) → PMF (Assignment V Q) := fun j =>
    solMeasurePMF Φ ((L.take j.1).toFinset) (hpos_C _ (hsub j.1))
  have hupd := updatePMF_correctness_and_efficiency Φ hLLL hD hk
  have htr := seqKernel_transport insList laws (fun _ => 700)
    (fun _ => 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) (fun i => by
      have hi_lt : i.1 < L.length := hins_len ▸ i.2
      have hget : insList[i.1]'i.2 =
          updatePMF Φ ((L.take (i.1 + 1)).toFinset) (L[i.1]'hi_lt) true := by
        simp only [insList, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc, Fin.val_succ]
      rw [← herase ⟨i.1, hi_lt⟩]
      have h := hupd _ (hsub _) _ (hmem_succ ⟨i.1, hi_lt⟩)
      exact ⟨h.1, fun X => h.2.2.1 true X, h.2.2.2.1, h.2.2.2.2.1⟩)
  have hlast : (L.take insList.length).toFinset = 𝒞 := by
    rw [hins_len, List.take_length]; ext c; simp [L]
  have hsol0 : Φ.solSet ∅ = Finset.univ := by ext X; simp [CSPFormula.mem_solSet_iff]
  let gInit : Assignment V Q → Assignment V Q × ℕ × ℕ := fun X => (X, 0, Fintype.card V)
  let initPMF : CostedPMF (Assignment V Q) := (uniformPMF (Assignment V Q)).map gInit
  have hinit_prob : ∀ X, pmfProb initPMF (fun s => s.1 = X) = Φ.solMeasure ∅ X := fun X => by
    unfold initPMF pmfProb
    rw [(pmfExp_map_nonneg (uniformPMF (Assignment V Q)) gInit
      (fun _ => by split_ifs <;> norm_num) (hasSum_fintype _).summable).2]
    unfold pmfExp
    rw [tsum_fintype, Finset.sum_eq_single X (fun _ _ hne => by simp [gInit, hne])
      (fun h => absurd (Finset.mem_univ X) h)]
    simp only [Function.comp_apply, gInit, ↓reduceIte, mul_one, uniformPMF_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    unfold CSPFormula.solMeasure CSPFormula.partitionFun
    rw [hsol0, ite_eq_left (Finset.mem_univ X), Finset.card_univ, one_div]
  have hinit_q := pmfExp_map_nonneg (uniformPMF (Assignment V Q)) gInit
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable
  have hinit_t := pmfExp_map_nonneg (uniformPMF (Assignment V Q)) gInit
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable
  have hq0 : pmfExpQueries initPMF = 0 := by
    change pmfExp initPMF (fun z => (z.2.1 : ℝ)) = 0; rw [hinit_q.2]; unfold pmfExp; simp [gInit]
  have ht0 : pmfExpSteps initPMF = (Fintype.card V : ℝ) := by
    change pmfExp initPMF (fun z => (z.2.2 : ℝ)) = (Fintype.card V : ℝ)
    rw [hinit_t.2]; unfold pmfExp; simp only [Function.comp_apply, gInit]
    rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
  have hb := costBind_fintype_spec initPMF (seqKernel insList) hinit_q.1 hinit_t.1
    (fun X => (htr.2.1 X).1) (fun X => (htr.2.1 X).2)
  have hlaw0 : ∀ X, (laws 0 X).toReal = Φ.solMeasure ∅ X := fun X => by
    simp [laws, solMeasurePMF_toReal]
  have hlawL : ∀ Y, (laws (Fin.last insList.length) Y).toReal = Φ.solMeasure 𝒞 Y := fun Y => by
    simp [laws, solMeasurePMF_toReal, hlast]
  have hcsum : ∀ c : ℝ, ∑ _i : Fin insList.length, c = c * (𝒞.card : ℝ) := fun c => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hins_len, hlen]
    ring
  refine ⟨fun Y => ?_, hb.2.1, ?_, hb.2.2.2.1, ?_⟩
  · change pmfProb (costBind initPMF (seqKernel insList)) (fun s => s.1 = Y) = _
    rw [hb.1 (fun x => x = Y)]; simp_rw [hinit_prob, ← hlaw0]; exact (htr.1 Y).trans (hlawL Y)
  · change pmfExpQueries (costBind initPMF (seqKernel insList)) ≤ _
    rw [hb.2.2.1, hq0, zero_add]; simp_rw [hinit_prob, ← hlaw0]
    exact htr.2.2.1.trans_eq (hcsum 700)
  · change pmfExpSteps (costBind initPMF (seqKernel insList)) ≤ _
    rw [hb.2.2.2.2, ht0]; simp_rw [hinit_prob, ← hlaw0]
    linarith [htr.2.2.2, hcsum (3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2)]

end MainSamplingTheorems

end Papers.arxiv_2608_08616
