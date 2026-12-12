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

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Core): One-Pass Specification of Algorithm 4 (`Update`)

This module establishes the one-pass transport, finite-cost, and expected query/step analysis
for `updatePassPMF` (**Algorithm 4**, `Update`, `alg:samp-update`, Section 6.2) in support of
**Lemma 6.2** (`lem:samp-insert-erase-completed`) and **Theorem 1.4** (`thm:fpaus-sampling-LLL`)
of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Shared solution-measure and parity-sum helpers**: `solMeasure_nonneg`, `sum_solMeasure_eq_one`,
   `solMeasure_erase_if_satisfies`, and `solMeasure_erase_if_violates`.
2. **Post-`Route` averaging (`UpdatePassRouteAvgsSpec` / `updatePass_route_avgs`)**: combines
   **Lemma 6.1** (`parity_balance_identity`), **Lemma 6.4** (`routePMF_correctness`),
   `updatePostRoutePMF_pointwise`, and `redraw_filter_avg` under **Condition 1.1**.
3. **Per-branch kernel specifications (`UpdatePassKernelSpecs` / `updatePass_kernel_specs`)**:
   exact return/continuation probabilities, `HasFiniteCost`, and expected query/step decompositions
   for all branches of `updatePassKernel` and the outer `costBind` with **Algorithm 5** (`Propose`,
   **Lemma 6.3**).
4. **One-pass specification theorem (`UpdatePassSpec` / `updatePassPMF_spec`)**: exact returning
   and continuing distributions, uniform `HasFiniteCost`, and expected one-pass query/step bounds
   `≤ 204 + (1 / 2) W_br Q_upd` and `≤ 1005 (k + 1) (D + 1)^2 + (1 / 2) W_br T_upd`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

private abbrev ChildUpdFn (V : Type*) (Q : V → Type*) (C : Type*) :=
  (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q → CostedPMF (Assignment V Q)

/-! ### 1. Shared Solution-Measure, Costed-Probability, and Parity-Sum Helpers -/

section SharedHelpers

private lemma pmfProb_addCost_val_eq {α : Type*} (dq dt : ℕ) (μ : CostedPMF α) (a : α) :
    pmfProb (addCost dq dt μ) (fun s => s.val = a) = pmfProb μ (fun s => s.val = a) :=
  pmfProb_addCost dq dt μ (fun x => x = a)

private lemma pmfProb_costPure_val_eq {α : Type*} [DecidableEq α] (a b : α) :
    pmfProb (costPure a) (fun s => s.val = b) = if a = b then 1 else 0 :=
  pmfProb_costPure a (fun s => s.val = b)

variable {V : Type*} {Q : V → Type*} {C : Type*}

private lemma sum_twoTrees_even_add_odd [DecidableEq V] (Φ : CSPFormula V Q C) (𝒟 : Finset C)
    (c₀ : C) (f : Finset C → ℝ) :
    (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), f T) +
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card), f T) =
    ∑ T ∈ Φ.twoTrees 𝒟 c₀, f T := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒟 c₀) (fun T => Even T.card)]
  congr 1
  exact Finset.sum_congr (by ext T; simp [Nat.not_even_iff_odd]) (fun _ _ => rfl)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]

/-- Nonnegativity of the uniform solution measure `Φ.solMeasure ℰ X`. -/
lemma solMeasure_nonneg (Φ : CSPFormula V Q C) (ℰ : Finset C) (X : Assignment V Q) :
    0 ≤ Φ.solMeasure ℰ X := by
  unfold CSPFormula.solMeasure; split_ifs
  · positivity
  · exact le_rfl

/-- Total mass of `Φ.solMeasure ℰ` equals `1` whenever `0 < Φ.partitionFun ℰ`. -/
lemma sum_solMeasure_eq_one (Φ : CSPFormula V Q C) {ℰ : Finset C}
    (hpos : 0 < Φ.partitionFun ℰ) :
    ∑ X : Assignment V Q, Φ.solMeasure ℰ X = 1 := by
  have h := pmf_toReal_tsum (solMeasurePMF Φ ℰ hpos)
  rw [tsum_fintype] at h
  simpa only [solMeasurePMF_toReal] using h

/-- Conditioning identity relating `μ_{𝒟 \ {c₀}} 1[c₀]` and `(1 - r_{𝒟, c₀}) μ_𝒟`. -/
lemma solMeasure_erase_if_satisfies [DecidableEq C] (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (hpos_p : 0 < Φ.partitionFun 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (X : Assignment V Q) :
    (if Φ.satisfies c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) =
      (1 - Φ.marginalViolProb 𝒟 c₀) * Φ.solMeasure 𝒟 X := by
  have h1mr := Φ.one_sub_marginalViolProb 𝒟 c₀
  have hZm : (0 : ℝ) < (Φ.partitionFun (𝒟.erase c₀) : ℝ) := by exact_mod_cast hpos_m
  have hZp : (0 : ℝ) < (Φ.partitionFun 𝒟 : ℝ) := by exact_mod_cast hpos_p
  unfold CSPFormula.solMeasure
  by_cases hX : X ∈ Φ.solSet 𝒟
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

/-- Complement conditioning identity relating `μ_{𝒟 \ {c₀}} 1[¬c₀]` and
`μ_{𝒟 \ {c₀}} - (1 - r_{𝒟, c₀}) μ_𝒟`. -/
lemma solMeasure_erase_if_violates [DecidableEq C] (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (hpos_p : 0 < Φ.partitionFun 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (X : Assignment V Q) :
    (if Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) =
      Φ.solMeasure (𝒟.erase c₀) X - (1 - Φ.marginalViolProb 𝒟 c₀) * Φ.solMeasure 𝒟 X := by
  rw [← solMeasure_erase_if_satisfies Φ hc₀ hpos_p hpos_m X]
  cases h : Φ.satisfies c₀ X
  · simp only [CSPFormula.violates, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true, sub_zero]
  · simp only [CSPFormula.violates, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sub_self]

private lemma sum_solMeasure_congr_solSet (Φ : CSPFormula V Q C) (ℰ : Finset C)
    (f g : Assignment V Q → ℝ) (h : ∀ X ∈ Φ.solSet ℰ, f X = g X) :
    ∑ X, Φ.solMeasure ℰ X * f X = ∑ X, Φ.solMeasure ℰ X * g X :=
  Finset.sum_congr rfl fun X _ => by
    by_cases hX : X ∈ Φ.solSet ℰ
    · rw [h X hX]
    · simp only [CSPFormula.solMeasure, hX, ↓reduceIte, zero_mul]

private lemma sum_solMeasure_mul_half (Φ : CSPFormula V Q C) (ℰ : Finset C)
    (f : Assignment V Q → ℝ) :
    ∑ X, Φ.solMeasure ℰ X * ((1 / 2 : ℝ) * f X) = (1 / 2 : ℝ) * ∑ X, Φ.solMeasure ℰ X * f X := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma sum_solMeasure_mul_indicator (Φ : CSPFormula V Q C) (ℰ : Finset C)
    (Y : Assignment V Q) (c : ℝ) :
    ∑ X, Φ.solMeasure ℰ X * (c * (if X = Y then (1 : ℝ) else 0)) = c * Φ.solMeasure ℰ Y := by
  rw [Finset.sum_eq_single Y (fun _ _ hne => by simp only [hne, ↓reduceIte, mul_zero])
    (fun h => absurd (Finset.mem_univ Y) h)]
  simp only [↓reduceIte, mul_one, mul_comm]

private lemma sum_nuOdd_eq_filter [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (f : Finset C → Assignment V Q → ℝ) :
    ∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
        (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) * f T X =
      ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X * f T X :=
  Finset.sum_congr rfl fun X _ => by
    unfold nuOdd; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T hT => by simp only [hT, true_and, ite_zero_mul]

private lemma sum_nuEven_join [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒟)
    (f : Finset C → Assignment V Q → ℝ) :
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X * (if Φ.violates c₀ X = true then f {c₀} X else 0)) +
    (∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
      (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) * f T X) =
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X * f T X := by
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold nuEven; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T hT => by simp only [hT, true_and, ite_zero_mul]
  · rw [Finset.sum_eq_single {c₀}]
    · by_cases hv : Φ.violates c₀ X = true
      · simp only [hv, and_self, ↓reduceIte]
      · rw [ite_eq_right hv, ite_eq_right (fun h => hv h.2), mul_zero, zero_mul]
    · intro _ _ hne; simp only [hne, false_and, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Φ.singleton_mem_twoTrees hc₀) h

private lemma sum_nuEven_eq_sum_nuOdd [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (X : Assignment V Q) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X =
      ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X := by
  have hE : ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X =
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
        treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) +
      (if Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) := by
    unfold nuEven; rw [Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun T hT => by simp only [hT, true_and]
    · rw [Finset.sum_eq_single {c₀} (fun _ _ hne => by simp only [hne, false_and, ↓reduceIte])
        (fun h => absurd (Φ.singleton_mem_twoTrees hc₀) h)]
      simp only [true_and]
  have hO : ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X =
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
        treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X := by
    unfold nuOdd; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T hT => by simp only [hT, true_and]
  rw [hE, hO, add_comm]; exact parity_balance_identity Φ hc₀ hpos_D X

private lemma nuEven_nuOdd_nonneg [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (X : Assignment V Q) :
    0 ≤ nuEven Φ 𝒟 c₀ T X ∧ 0 ≤ nuOdd Φ 𝒟 c₀ T X := by
  have hwn := (treeWeight_le_pow Φ hLLL hD hT).1
  have hcn : 0 ≤ treeCondMeasure Φ 𝒟 c₀ T X := by
    unfold treeCondMeasure; split_ifs
    · positivity
    · exact le_rfl
  refine ⟨add_nonneg ?_ ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg hwn hcn
    · exact le_rfl
  · split_ifs
    · exact solMeasure_nonneg Φ (𝒟.erase c₀) X
    · exact le_rfl
  · unfold nuOdd; split_ifs
    · exact mul_nonneg hwn hcn
    · exact le_rfl

end SharedHelpers

/-! ### 2. Post-Route Averaging (`UpdatePassRouteAvgsSpec`) -/

section RouteAvgs

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

/-- Post-`Route` (`updatePostRoutePMF`) continuing-measure and expected-cost averages weighted by
`nuEven` (`op = true`) and `nuOdd` (`op = false`) for one pass of **Algorithm 4** (`Update`,
`alg:samp-update`, Section 6.2, proof of **Lemma 6.2**). -/
structure UpdatePassRouteAvgsSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ) : Prop where
  /-- Exact `nuEven`-weighted continuing (`Sum.inr`) measure for `op = true`. -/
  true_prob_inr : ∀ Y : Assignment V Q,
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) (fun s => s.val = Sum.inr Y) =
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒟 c₀ T) *
        Φ.solMeasure (𝒟.erase c₀) Y
  /-- `nuEven`-weighted expected oracle queries for `op = true`. -/
  true_expQueries_le :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X *
        pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) ≤
      1 + ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd
  /-- `nuEven`-weighted expected time steps for `op = true`. -/
  true_expSteps_le :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X *
        pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) ≤
      3 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) +
        ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd
  /-- Exact `nuOdd`-weighted continuing (`Sum.inr`) measure for `op = false`. -/
  false_prob_inr : ∀ Y : Assignment V Q,
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) (fun s => s.val = Sum.inr Y) =
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T) *
          Φ.solMeasure (𝒟.erase c₀) Y +
        (Φ.solMeasure (𝒟.erase c₀) Y - (1 - Φ.marginalViolProb 𝒟 c₀) * Φ.solMeasure 𝒟 Y)
  /-- `nuOdd`-weighted expected oracle queries for `op = false`. -/
  false_expQueries_le :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
        pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) ≤
      1 + ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd
  /-- `nuOdd`-weighted expected time steps for `op = false`. -/
  false_expSteps_le :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
        pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) ≤
      3 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) +
        ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd

omit [Finite C] in
private lemma sum_nu_le_treeWeight_add_sing (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (hT : T ∈ Φ.twoTrees 𝒟 c₀) (op : Bool) :
    ∑ X : Assignment V Q, (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X ≤
      treeWeight Φ 𝒟 c₀ T + if T = {c₀} then Φ.marginalViolProb 𝒟 c₀ else 0 := by
  have hmb := Φ.marginalViolProb_bounds hLLL hc₀
  have hwn := (treeWeight_le_pow Φ hLLL hD hT).1
  have hpos_p := hpos_D 𝒟 Finset.Subset.rfl
  have hpos_m := hpos_D _ (Finset.erase_subset c₀ 𝒟)
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold nuOdd
    by_cases ho : Odd T.card
    · simp only [hT, ho, and_self, ↓reduceIte, sum_treeCondMeasure Φ hT hpos_D]
      split_ifs
      · exact le_add_of_nonneg_right hmb.1
      · rw [add_zero]
    · simp only [ho, and_false, ↓reduceIte, Finset.sum_const_zero]
      split_ifs
      · exact add_nonneg hwn hmb.1
      · rw [add_zero]; exact hwn
  · simp only [↓reduceIte]; unfold nuEven; rw [Finset.sum_add_distrib]
    have h1 : ∑ X, (if T ∈ Φ.twoTrees 𝒟 c₀ ∧ Even T.card then
        treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X else 0) ≤ treeWeight Φ 𝒟 c₀ T := by
      by_cases he : Even T.card
      · simp only [hT, he, and_self, ↓reduceIte, sum_treeCondMeasure Φ hT hpos_D, le_refl]
      · simp only [he, and_false, ↓reduceIte, Finset.sum_const_zero]; exact hwn
    have h2 : ∑ X, (if T = {c₀} ∧ Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X
        else 0) = if T = {c₀} then Φ.marginalViolProb 𝒟 c₀ else 0 := by
      by_cases hs : T = {c₀}
      · simp only [hs, true_and, solMeasure_erase_if_violates Φ hc₀ hpos_p hpos_m,
          Finset.sum_sub_distrib, ← Finset.mul_sum, sum_solMeasure_eq_one Φ hpos_m,
          sum_solMeasure_eq_one Φ hpos_p, ↓reduceIte]; ring
      · simp only [hs, false_and, ↓reduceIte, Finset.sum_const_zero]
    linarith

omit [Finite C] in
private lemma route_cost_weighted_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (op : Bool) (f : Finset C → ℝ)
    (cost : CostedPMF (Finset C × Assignment V Q) → ℝ)
    (hf0 : ∀ T ∈ Φ.twoTrees 𝒟 c₀, 0 ≤ f T)
    (hcost_le : ∀ T ∈ Φ.twoTrees 𝒟 c₀, ∀ X, cost (routePMF Φ 𝒟 c₀ T X) ≤ f T) :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X * cost (routePMF Φ 𝒟 c₀ T X) ≤
      (∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T * f T) + Φ.marginalViolProb 𝒟 c₀ * f {c₀} := by
  have hsing : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      (if T = {c₀} then Φ.marginalViolProb 𝒟 c₀ else 0) * f T =
      Φ.marginalViolProb 𝒟 c₀ * f {c₀} := by
    rw [Finset.sum_eq_single {c₀} (fun _ _ hne => by simp only [hne, ↓reduceIte, zero_mul])
      (fun h => absurd (Φ.singleton_mem_twoTrees hc₀) h)]
    simp only [↓reduceIte]
  rw [Finset.sum_comm]
  calc ∑ T ∈ Φ.twoTrees 𝒟 c₀, ∑ X,
          (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X * cost (routePMF Φ 𝒟 c₀ T X)
      ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀, ∑ X,
          (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X * f T :=
        Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun X _ =>
          mul_le_mul_of_nonneg_left (hcost_le T hT X)
            (by cases op
                · exact (nuEven_nuOdd_nonneg Φ hLLL hD hT X).2
                · exact (nuEven_nuOdd_nonneg Φ hLLL hD hT X).1)
    _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          (treeWeight Φ 𝒟 c₀ T + if T = {c₀} then Φ.marginalViolProb 𝒟 c₀ else 0) * f T :=
        Finset.sum_le_sum fun T hT => by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (sum_nu_le_treeWeight_add_sing Φ hLLL hD hc₀ hpos_D hT op) (hf0 T hT)
    _ = (∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T * f T) +
          Φ.marginalViolProb 𝒟 c₀ * f {c₀} := by
        simp_rw [add_mul, Finset.sum_add_distrib]; rw [hsing]

private lemma route_expQueries_avg_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (hroute : RoutePMFSpec Φ 𝒟 c₀ D k) (op : Bool) :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X *
          pmfExpQueries (routePMF Φ 𝒟 c₀ T X) ≤ 1 := by
  have hnum := onePass_numeric_bounds (k := k) Φ hLLL hD hc₀
  refine (route_cost_weighted_le Φ hLLL hD hc₀ hpos_D op
    (fun T => ((D : ℝ) ^ 2 + 1) * (T.card : ℝ)) pmfExpQueries (fun _ _ => by positivity)
    (fun T hT X => hroute.expQueries_le T hT X)).trans ?_
  rw [Finset.card_singleton, Nat.cast_one, mul_one]
  have heq : (∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T * (((D : ℝ) ^ 2 + 1) * (T.card : ℝ))) +
      Φ.marginalViolProb 𝒟 c₀ * ((D : ℝ) ^ 2 + 1) =
      ((D : ℝ) ^ 2 + 1) *
        (Φ.marginalViolProb 𝒟 c₀ + ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) := by
    rw [Finset.sum_congr rfl fun T _ => show treeWeight Φ 𝒟 c₀ T * (((D : ℝ) ^ 2 + 1) *
        (T.card : ℝ)) = ((D : ℝ) ^ 2 + 1) * ((T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) by ring,
      ← Finset.mul_sum]; ring
  rw [heq]; exact hnum.route_queries_avg_le

private lemma route_expSteps_avg_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (hroute : RoutePMFSpec Φ 𝒟 c₀ D k) (op : Bool) :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        (if op then nuEven Φ 𝒟 c₀ else nuOdd Φ 𝒟 c₀) T X *
          pmfExpSteps (routePMF Φ 𝒟 c₀ T X) ≤
      2 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set S : ℝ := ((k : ℝ) + 1) * Γ
  have hnum := onePass_numeric_bounds (k := k) Φ hLLL hD hc₀
  have hw_b := sum_treeWeight_bounds Φ hLLL hD (c₀ := c₀)
  have hmb := Φ.marginalViolProb_bounds hLLL hc₀
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have hr_le : Φ.marginalViolProb 𝒟 c₀ ≤ 1.2 * p :=
    hmb.2.trans (by nlinarith [hLLL.violProb_le c₀ hc₀])
  have hS_ge : (4 : ℝ) ≤ S := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD2 : (4 : ℝ) ≤ Γ := by dsimp only [Γ]; nlinarith
    dsimp only [S]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine (route_cost_weighted_le Φ hLLL hD hc₀ hpos_D op
    (fun T => S * Γ * (T.card : ℝ) + 1) pmfExpSteps (fun _ _ => by positivity)
    fun T hT X => (hroute.expSteps_le T hT X).trans_eq (by dsimp only [S, Γ]; ring)).trans ?_
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.card_singleton, Nat.cast_one, mul_one]
  rw [show ∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T * (S * Γ * (T.card : ℝ)) =
      S * ((∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ) by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  nlinarith [hnum.r_add_cardWeight_mul_gamma_le, hw_b.total_lt_one, hr_le, hp_lt, hS_ge]

omit [Finite C] in
private lemma route_transport_nuEven [Fintype C] (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (hroute : RoutePMFSpec Φ 𝒟 c₀ D k)
    (g : Finset C → Assignment V Q → ℝ) :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuEven Φ 𝒟 c₀ T X *
        (∑ p : Finset C × Assignment V Q,
          pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.val = p) * g p.1 p.2) =
      ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T' => Odd T'.card), treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * g T' X) := by
  simp_rw [fun X => routePMF_transport_fn Φ 𝒟 c₀ X (nuEven Φ 𝒟 c₀) (nuOdd Φ 𝒟 c₀)
    (fun T hT => (nuEven_nuOdd_nonneg Φ hLLL hD hT X).1) (sum_nuEven_eq_sum_nuOdd Φ hc₀ hpos_D X)
    (fun T' hT' => hroute.even_to_odd T' hT' X) g]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T' hT' => ?_
  by_cases ho : Odd T'.card
  · simp only [ho, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      unfold nuOdd; simp only [hT', ho, and_self, ↓reduceIte]; ring
  · simp only [ho, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ => by unfold nuOdd; simp only [ho, and_false, ↓reduceIte,
      zero_mul]

omit [Finite C] in
private lemma route_transport_nuOdd [Fintype C] (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ) (hroute : RoutePMFSpec Φ 𝒟 c₀ D k)
    (g : Finset C → Assignment V Q → ℝ) :
    ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
        (∑ p : Finset C × Assignment V Q,
          pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.val = p) * g p.1 p.2) =
      (∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T' => Even T'.card), treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * g T' X)) +
      ∑ X, (if Φ.violates c₀ X = true then Φ.solMeasure (𝒟.erase c₀) X else 0) * g {c₀} X := by
  simp_rw [fun X => routePMF_transport_fn Φ 𝒟 c₀ X (nuOdd Φ 𝒟 c₀) (nuEven Φ 𝒟 c₀)
    (fun T hT => (nuEven_nuOdd_nonneg Φ hLLL hD hT X).2)
    (sum_nuEven_eq_sum_nuOdd Φ hc₀ hpos_D X).symm
    (fun T' hT' => hroute.odd_to_even T' hT' X) g]
  unfold nuEven; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T' hT' => ?_
    by_cases he : Even T'.card
    · simp only [he, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [hT', and_self, ↓reduceIte]; ring
    · simp only [he, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => by simp only [and_false, ↓reduceIte, zero_mul]
  · refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.sum_eq_single {c₀} (fun _ _ hne => by simp only [hne, false_and, ↓reduceIte,
        zero_mul]) (fun h => absurd (Φ.singleton_mem_twoTrees hc₀) h)]
    simp only [true_and]

private structure RouteAvgsFalseSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ)
    (childUpd : ChildUpdFn V Q C) (Q_upd T_upd : ℝ) : Prop where
  prob_inr : ∀ Y, ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
      pmfProb (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) (fun s => s.val = Sum.inr Y) =
    (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T) *
        Φ.solMeasure (𝒟.erase c₀) Y +
      (Φ.solMeasure (𝒟.erase c₀) Y - (1 - Φ.marginalViolProb 𝒟 c₀) * Φ.solMeasure 𝒟 Y)
  expQueries_le : ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
      pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) ≤
    1 + ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd
  expSteps_le : ∑ X, ∑ T ∈ Φ.twoTrees 𝒟 c₀, nuOdd Φ 𝒟 c₀ T X *
      pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ false childUpd T X) ≤
    3 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) +
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd

private lemma updatePass_route_avgs_false (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hroute : RoutePMFSpec Φ 𝒟 c₀ D k) {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_fin : ChildUpdFiniteCost childUpd) :
    RouteAvgsFalseSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd := by
  let _ : Fintype C := Fintype.ofFinite C
  have hpt := fun T X => updatePostRoutePMF_pointwise Φ 𝒟 c₀ false hchild_fin T X
  have hred_E := redraw_filter_avg Φ hLLL hD hc₀ hk hchild_ih hchild_fin (fun T => Even T.card)
  have htr := route_transport_nuOdd Φ hLLL hD hc₀ hpos_D hroute
  have hpf_odd : ∀ X, updatePostRouteStep Φ 𝒟 c₀ false childUpd ({c₀}, X) = costPure (Sum.inr X) :=
    fun X => by simp [updatePostRouteStep]
  have hpf_ev : ∀ T' ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T' => Even T'.card), ∀ X,
      updatePostRouteStep Φ 𝒟 c₀ false childUpd (T', X) = updateRedrawPMF Φ 𝒟 c₀ childUpd T' X :=
    fun T' hT' X => by
      have hno : ¬Odd T'.card := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hT').2
      simp only [updatePostRouteStep, Bool.not_false, Bool.true_and, hno, decide_false,
        Bool.false_eq_true, ↓reduceIte]
  have hpf_sum : ∀ F : CostedPMF (Assignment V Q ⊕ Assignment V Q) → ℝ,
      ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T' => Even T'.card), treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * F (updatePostRouteStep Φ 𝒟 c₀ false childUpd (T', X))) =
      ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T' => Even T'.card), treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X * F (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) :=
    fun F => Finset.sum_congr rfl fun T' hT' => by simp only [hpf_ev T' hT']
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · simp_rw [(hpt _ _).prob_inr Y]
    rw [htr (fun T' X' => pmfProb (updatePostRouteStep Φ 𝒟 c₀ false childUpd (T', X'))
        (fun s => s.val = Sum.inr Y)),
      hpf_sum (fun μ => pmfProb μ (fun s => s.val = Sum.inr Y))]
    congr 1
    · exact hred_E.prob_inr_avg Y
    · simp_rw [hpf_odd, pmfProb_costPure_val_eq, Sum.inr.injEq,
        solMeasure_erase_if_violates Φ hc₀ (hpos_D 𝒟 Finset.Subset.rfl)
          (hpos_D _ (Finset.erase_subset c₀ 𝒟))]
      rw [Finset.sum_eq_single Y (fun _ _ hne => by simp only [hne, ↓reduceIte, mul_zero])
        (fun h => absurd (Finset.mem_univ Y) h)]
      simp only [↓reduceIte, mul_one]
  · simp_rw [(hpt _ _).expQueries, mul_add, Finset.sum_add_distrib]
    rw [htr (fun T' X' => pmfExpQueries (updatePostRouteStep Φ 𝒟 c₀ false childUpd (T', X')))]
    simp_rw [hpf_odd, pmfExpQueries_costPure, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hpf_sum pmfExpQueries]
    have hq := route_expQueries_avg_le Φ hLLL hD hc₀ hpos_D hroute false
    simp only [Bool.false_eq_true, ↓reduceIte] at hq
    linarith [hq, hred_E.expQueries_avg_le]
  · simp_rw [(hpt _ _).expSteps, mul_add, Finset.sum_add_distrib]
    rw [htr (fun T' X' => pmfExpSteps (updatePostRouteStep Φ 𝒟 c₀ false childUpd (T', X')))]
    simp_rw [hpf_odd, pmfExpSteps_costPure, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hpf_sum pmfExpSteps]
    have ht := route_expSteps_avg_le Φ hLLL hD hc₀ hpos_D hroute false
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    linarith [ht, hred_E.expSteps_avg_le]

/-- Post-`Route` continuing-measure and expected-cost averages under `nuEven` (`op = true`) and
`nuOdd` (`op = false`) for one pass of **Algorithm 4** (`Update`, `alg:samp-update`). -/
lemma updatePass_route_avgs (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_fin : ChildUpdFiniteCost childUpd) :
    UpdatePassRouteAvgsSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd := by
  let _ : Fintype C := Fintype.ofFinite C
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hroute := routePMF_correctness Φ hc₀ hpos_D hLLL.depDeg_le hk
  have hred_O := redraw_filter_avg Φ hLLL hD hc₀ hk hchild_ih hchild_fin (fun T => Odd T.card)
  have hpt := fun T X => updatePostRoutePMF_pointwise Φ 𝒟 c₀ true hchild_fin T X
  have htr := route_transport_nuEven Φ hLLL hD hc₀ hpos_D hroute
  have hstep_true : ∀ p : Finset C × Assignment V Q,
      updatePostRouteStep Φ 𝒟 c₀ true childUpd p = updateRedrawPMF Φ 𝒟 c₀ childUpd p.1 p.2 :=
    fun p => by simp only [updatePostRouteStep, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  have hf := updatePass_route_avgs_false Φ hLLL hD hc₀ hk hpos_D hroute hchild_ih hchild_fin
  refine ⟨fun Y => ?_, ?_, ?_, hf.prob_inr, hf.expQueries_le, hf.expSteps_le⟩
  · simp_rw [(hpt _ _).prob_inr Y, hstep_true]
    rw [htr (fun T' X' => pmfProb (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X')
      (fun s => s.val = Sum.inr Y))]
    exact hred_O.prob_inr_avg Y
  · simp_rw [(hpt _ _).expQueries, hstep_true, mul_add, Finset.sum_add_distrib]
    rw [htr (fun T' X' => pmfExpQueries (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X'))]
    have hq := route_expQueries_avg_le Φ hLLL hD hc₀ hpos_D hroute true
    simp only [↓reduceIte] at hq
    linarith [hq, hred_O.expQueries_avg_le]
  · simp_rw [(hpt _ _).expSteps, hstep_true, mul_add, Finset.sum_add_distrib]
    rw [htr (fun T' X' => pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X'))]
    have ht := route_expSteps_avg_le Φ hLLL hD hc₀ hpos_D hroute true
    simp only [↓reduceIte] at ht
    linarith [ht, hred_O.expSteps_avg_le]

end RouteAvgs

/-! ### 3. Per-Branch Kernel Specifications (`UpdatePassKernelSpecs`) -/

section KernelSpecs

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Tails branch of `updatePassKernel` for insertion (`op = true`) given `optT`. -/
@[expose] noncomputable def updatePassTrueTails (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (X : Assignment V Q) (optT : Option (Finset C)) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  match optT with
  | some T =>
    if Even T.card then updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X else costPure (Sum.inr X)
  | none => costPure (Sum.inr X)

/-- Specification of `updatePassKernel Φ 𝒟 c₀ true childUpd X optT` (**Algorithm 4**,
Section 6.2). -/
structure UpdatePassKernelTrueSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (X : Assignment V Q) (optT : Option (Finset C)) : Prop where
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (updatePassKernel Φ 𝒟 c₀ true childUpd X optT)
  /-- Exact returning (`Sum.inl`) probability. -/
  prob_inl : ∀ Y, pmfProb (updatePassKernel Φ 𝒟 c₀ true childUpd X optT)
      (fun s => s.val = Sum.inl Y) =
    (1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then (if X = Y then 1 else 0) else 0)
  /-- Exact continuing (`Sum.inr`) probability. -/
  prob_inr : ∀ Y, pmfProb (updatePassKernel Φ 𝒟 c₀ true childUpd X optT)
      (fun s => s.val = Sum.inr Y) =
    (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
      pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) (fun s => s.val = Sum.inr Y)
      else 0) +
    (1 / 2 : ℝ) * pmfProb (updatePassTrueTails Φ 𝒟 c₀ childUpd X optT) (fun s => s.val = Sum.inr Y)
  /-- Exact expected oracle queries. -/
  expQueries : pmfExpQueries (updatePassKernel Φ 𝒟 c₀ true childUpd X optT) =
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
      pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
    (1 / 2 : ℝ) * pmfExpQueries (updatePassTrueTails Φ 𝒟 c₀ childUpd X optT)
  /-- Exact expected time steps. -/
  expSteps : pmfExpSteps (updatePassKernel Φ 𝒟 c₀ true childUpd X optT) =
    (1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2) + (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
      pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
    (1 / 2 : ℝ) * pmfExpSteps (updatePassTrueTails Φ 𝒟 c₀ childUpd X optT)

/-- Specification of `updatePassKernel Φ 𝒟 c₀ false childUpd X none` (**Algorithm 4**,
Section 6.2). -/
structure UpdatePassKernelFalseNoneSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (X : Assignment V Q) : Prop where
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (updatePassKernel Φ 𝒟 c₀ false childUpd X none)
  /-- Exact returning (`Sum.inl`) probability. -/
  prob_inl : ∀ Y, pmfProb (updatePassKernel Φ 𝒟 c₀ false childUpd X none)
      (fun s => s.val = Sum.inl Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0)
  /-- Exact continuing (`Sum.inr`) probability. -/
  prob_inr : ∀ Y, pmfProb (updatePassKernel Φ 𝒟 c₀ false childUpd X none)
      (fun s => s.val = Sum.inr Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0)
  /-- Exact expected oracle queries (`0`). -/
  expQueries : pmfExpQueries (updatePassKernel Φ 𝒟 c₀ false childUpd X none) = 0
  /-- Exact expected time steps (`1`). -/
  expSteps : pmfExpSteps (updatePassKernel Φ 𝒟 c₀ false childUpd X none) = 1

/-- Specification of `updatePassKernel Φ 𝒟 c₀ false childUpd X (some T)` for an odd $2$-tree `T`
(**Algorithm 4**, Section 6.2). -/
structure UpdatePassKernelFalseOddSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (X : Assignment V Q) (T : Finset C) : Prop where
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (updatePassKernel Φ 𝒟 c₀ false childUpd X (some T))
  /-- Exact returning (`Sum.inl`) probability (`0`). -/
  prob_inl : ∀ Y, pmfProb (updatePassKernel Φ 𝒟 c₀ false childUpd X (some T))
      (fun s => s.val = Sum.inl Y) = 0
  /-- Exact continuing (`Sum.inr`) probability. -/
  prob_inr : ∀ Y, pmfProb (updatePassKernel Φ 𝒟 c₀ false childUpd X (some T))
      (fun s => s.val = Sum.inr Y) = (1 / 2 : ℝ) * (if X = Y then 1 else 0) +
    (1 / 2 : ℝ) * pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)
      (fun s => s.val = Sum.inr Y)
  /-- Exact expected oracle queries. -/
  expQueries : pmfExpQueries (updatePassKernel Φ 𝒟 c₀ false childUpd X (some T)) =
    (1 / 2 : ℝ) * pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)
  /-- Exact expected time steps. -/
  expSteps : pmfExpSteps (updatePassKernel Φ 𝒟 c₀ false childUpd X (some T)) =
    1 + (1 / 2 : ℝ) * pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)

/-- Bundled per-branch kernel specifications and outer `costBind` decomposition for
`updatePassKernel` and `updatePassPMF` (**Algorithm 4**, Section 6.2). -/
structure UpdatePassKernelSpecs (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) : Prop where
  /-- Branch specification for insertion (`op = true`) on the support of `proposePMF`. -/
  true_spec : ∀ X optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) ≠ 0 →
    UpdatePassKernelTrueSpec Φ 𝒟 c₀ childUpd X optT
  /-- Branch specification for removal (`op = false`) when `proposePMF` returns `none`. -/
  false_none : ∀ X, UpdatePassKernelFalseNoneSpec Φ 𝒟 c₀ childUpd X
  /-- Branch specification for removal (`op = false`) when `proposePMF` returns an odd $2$-tree. -/
  false_odd : ∀ X T, Odd T.card →
    pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = some T) ≠ 0 →
    UpdatePassKernelFalseOddSpec Φ 𝒟 c₀ childUpd X T
  /-- Outer `costBind` decomposition on `Φ.solSet (𝒟.erase c₀)`. -/
  outer_bind : ∀ op X, X ∈ Φ.solSet (𝒟.erase c₀) →
    CostBindFintypeSpec (proposePMF Φ 𝒟 c₀) (updatePassKernel Φ 𝒟 c₀ op childUpd X)

private lemma treeBranch_finiteCost_and_prob_inl (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {D k : ℕ} (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_fin : ChildUpdFiniteCost childUpd)
    (X : Assignment V Q) (op' : Bool) (T : Finset C)
    (hne : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = some T) ≠ 0) :
    HasFiniteCost (updateTreeBranchPMF Φ 𝒟 c₀ op' childUpd T X) ∧
    ∀ Y, pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op' childUpd T X)
      (fun s => s.val = Sum.inl Y) = 0 := by
  rw [hprop.prob_some] at hne
  have hT : T ∈ Φ.twoTrees 𝒟 c₀ := by by_contra hn; exact hne (ite_eq_right hn)
  have hE := treeEvent_nonempty_of_treeWeight_ne_zero Φ (by simpa only [hT, ↓reduceIte] using hne)
  have havg := updateTreeBranchPMF_avg Φ op' hT hpos_D hE hchild_ih hchild_fin
  exact ⟨havg.finiteCost X, havg.prob_inl X⟩

private lemma updatePass_kernel_true_spec (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {D k : ℕ} (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_fin : ChildUpdFiniteCost childUpd)
    (X : Assignment V Q) (optT : Option (Finset C))
    (hne : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) ≠ 0) :
    UpdatePassKernelTrueSpec Φ 𝒟 c₀ childUpd X optT := by
  have hpr0 := updatePostRoutePMF_pointwise Φ 𝒟 c₀ true hchild_fin {c₀} X
  let A := if Φ.satisfies c₀ X then costPure (Sum.inl X)
    else updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X
  let B := updatePassTrueTails Φ 𝒟 c₀ childUpd X optT
  have hA_fin : HasFiniteCost A := by
    dsimp only [A]; split_ifs
    · exact costPure_hasFiniteCost _
    · exact hpr0.finiteCost
  have hB_spec : HasFiniteCost B ∧ ∀ Y, pmfProb B (fun s => s.val = Sum.inl Y) = 0 := by
    cases optT with
    | none =>
      refine ⟨costPure_hasFiniteCost _, fun Y => ?_⟩
      simp only [B, updatePassTrueTails, pmfProb_costPure_val_eq, reduceCtorEq, ↓reduceIte]
    | some T =>
      dsimp only [B, updatePassTrueTails]; split_ifs
      · exact treeBranch_finiteCost_and_prob_inl Φ hpos_D hprop hchild_ih hchild_fin X true T hne
      · refine ⟨costPure_hasFiniteCost _, fun Y => ?_⟩
        simp only [pmfProb_costPure_val_eq, reduceCtorEq, ↓reduceIte]
  let K_f : Bool → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun b =>
    if b then addCost 1 (Φ.maxWidth 𝒟 + 1) A else addCost 0 1 B
  have hK_eq : updatePassKernel Φ 𝒟 c₀ true childUpd X optT = (uniformPMF Bool).bind K_f := by
    dsimp only [K_f, A, B, updatePassTrueTails, updatePassKernel]; cases optT <;> rfl
  have hb := fairCoin_bind_spec K_f fun
    | false => addCost_hasFiniteCost 0 1 hB_spec.1
    | true => addCost_hasFiniteCost 1 (Φ.maxWidth 𝒟 + 1) hA_fin
  refine ⟨by rw [hK_eq]; exact hb.finiteCost, fun Y => ?_, fun Y => ?_, ?_, ?_⟩
  · rw [hK_eq, hb.prob (fun x => x = Sum.inl Y)]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfProb_addCost_val_eq, hB_spec.2 Y, mul_zero,
      add_zero]
    dsimp only [A]; cases hs : Φ.satisfies c₀ X
    · simp only [Bool.false_eq_true, ↓reduceIte, hpr0.prob_inl Y]
    · simp only [↓reduceIte, pmfProb_costPure_val_eq, Sum.inl.injEq]
  · rw [hK_eq, hb.prob (fun x => x = Sum.inr Y)]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfProb_addCost_val_eq, B]; congr 2
    dsimp only [A]; cases hs : Φ.satisfies c₀ X
    · simp only [Bool.false_eq_true, ↓reduceIte, CSPFormula.violates, hs, Bool.not_false]
    · simp only [↓reduceIte, CSPFormula.violates, hs, Bool.not_true, Bool.false_eq_true,
        pmfProb_costPure_val_eq, reduceCtorEq]
  · rw [hK_eq, hb.expQueries]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfExpQueries_addCost _ _ hA_fin,
      pmfExpQueries_addCost _ _ hB_spec.1, Nat.cast_one, Nat.cast_zero, zero_add, B]
    dsimp only [A]; cases hs : Φ.satisfies c₀ X
    · simp only [Bool.false_eq_true, ↓reduceIte, CSPFormula.violates, hs, Bool.not_false]; ring
    · simp only [↓reduceIte, CSPFormula.violates, hs, Bool.not_true, Bool.false_eq_true,
        pmfExpQueries_costPure]; ring
  · rw [hK_eq, hb.expSteps]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfExpSteps_addCost _ _ hA_fin,
      pmfExpSteps_addCost _ _ hB_spec.1, Nat.cast_add, Nat.cast_one, B]
    dsimp only [A]; cases hs : Φ.satisfies c₀ X
    · simp only [Bool.false_eq_true, ↓reduceIte, CSPFormula.violates, hs, Bool.not_false]; ring
    · simp only [↓reduceIte, CSPFormula.violates, hs, Bool.not_true, Bool.false_eq_true,
        pmfExpSteps_costPure]; ring

omit [Fintype C] in
private lemma updatePass_kernel_false_none_spec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (childUpd : ChildUpdFn V Q C) (X : Assignment V Q) :
    UpdatePassKernelFalseNoneSpec Φ 𝒟 c₀ childUpd X := by
  let K_f : Bool → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun b =>
    addCost 0 1 (if b then costPure (Sum.inr X) else costPure (Sum.inl X))
  have hK_eq : updatePassKernel Φ 𝒟 c₀ false childUpd X none = (uniformPMF Bool).bind K_f := rfl
  have hb := fairCoin_bind_spec K_f fun
    | false => addCost_costPure_hasFiniteCost 0 1 (Sum.inl X)
    | true => addCost_costPure_hasFiniteCost 0 1 (Sum.inr X)
  refine ⟨by rw [hK_eq]; exact hb.finiteCost, fun Y => ?_, fun Y => ?_, ?_, ?_⟩
  · rw [hK_eq, hb.prob (fun x => x = Sum.inl Y)]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfProb_addCost_val_eq, pmfProb_costPure_val_eq,
      reduceCtorEq, Sum.inl.injEq, mul_zero, zero_add]
  · rw [hK_eq, hb.prob (fun x => x = Sum.inr Y)]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfProb_addCost_val_eq, pmfProb_costPure_val_eq,
      reduceCtorEq, Sum.inr.injEq, mul_zero, add_zero]
  · rw [hK_eq, hb.expQueries]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfExpQueries_addCost_costPure, Nat.cast_zero]
    norm_num
  · rw [hK_eq, hb.expSteps]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfExpSteps_addCost_costPure, Nat.cast_one]
    norm_num

private lemma updatePass_kernel_false_odd_spec (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {D k : ℕ} (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_fin : ChildUpdFiniteCost childUpd)
    (X : Assignment V Q) (T : Finset C) (hodd : Odd T.card)
    (hne : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = some T) ≠ 0) :
    UpdatePassKernelFalseOddSpec Φ 𝒟 c₀ childUpd X T := by
  have ht := treeBranch_finiteCost_and_prob_inl Φ hpos_D hprop hchild_ih hchild_fin X false T hne
  let Tbr := updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X
  let K_f : Bool → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun b =>
    addCost 0 1 (if b then costPure (Sum.inr X) else Tbr)
  have hK_eq : updatePassKernel Φ 𝒟 c₀ false childUpd X (some T) = (uniformPMF Bool).bind K_f := by
    dsimp only [K_f, Tbr, updatePassKernel]
    exact ite_eq_right (Nat.not_even_iff_odd.mpr hodd)
  have hb := fairCoin_bind_spec K_f fun
    | false => addCost_hasFiniteCost 0 1 ht.1
    | true => addCost_costPure_hasFiniteCost 0 1 (Sum.inr X)
  refine ⟨by rw [hK_eq]; exact hb.finiteCost, fun Y => ?_, fun Y => ?_, ?_, ?_⟩
  · rw [hK_eq, hb.prob (fun x => x = Sum.inl Y)]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfProb_addCost_val_eq, pmfProb_costPure_val_eq,
      reduceCtorEq, Tbr, ht.2 Y, mul_zero, add_zero]
  · rw [hK_eq, hb.prob (fun x => x = Sum.inr Y)]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfProb_addCost_val_eq, pmfProb_costPure_val_eq,
      Sum.inr.injEq, Tbr]
  · rw [hK_eq, hb.expQueries]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfExpQueries_addCost_costPure,
      pmfExpQueries_addCost 0 1 ht.1, Nat.cast_zero, Tbr]; ring
  · rw [hK_eq, hb.expSteps]
    simp only [K_f, ↓reduceIte, Bool.false_eq_true, pmfExpSteps_addCost_costPure,
      pmfExpSteps_addCost 0 1 ht.1, Nat.cast_one, Tbr]; ring

/-- Bundled per-branch kernel specifications and outer `costBind` decomposition for
`updatePassKernel` and `updatePassPMF` (**Algorithm 4**, Section 6.2). -/
lemma updatePass_kernel_specs (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hchild_fin : ChildUpdFiniteCost childUpd) :
    UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd := by
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hprop := proposePMF_correctness_and_efficiency Φ hLLL hD hk 𝒟 Finset.Subset.rfl c₀ hc₀
  have hKt := updatePass_kernel_true_spec Φ hpos_D hprop hchild_ih hchild_fin
  have hKn := updatePass_kernel_false_none_spec Φ 𝒟 c₀ childUpd
  have hKo := updatePass_kernel_false_odd_spec Φ hpos_D hprop hchild_ih hchild_fin
  refine ⟨hKt, hKn, hKo, fun op X _ =>
    costBind_fintype_spec_support (proposePMF Φ 𝒟 c₀) _ hprop.finiteCost fun optT hne => ?_⟩
  cases op
  · cases optT with
    | none => exact (hKn X).finiteCost
    | some T =>
      by_cases he : Even T.card
      · simp only [updatePassKernel, he, ↓reduceIte]
        exact addCost_costPure_hasFiniteCost 0 1 (Sum.inl X)
      · exact (hKo X T (Nat.not_even_iff_odd.mp he) hne).finiteCost
  · exact (hKt X optT hne).finiteCost

end KernelSpecs

/-! ### 4. One-Pass Specification Theorem (`UpdatePassSpec` & `updatePassPMF_spec`) -/

section UpdatePassMain

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- One-pass transport, finite-cost, and expected query/step specification for `updatePassPMF`
(**Algorithm 4**, `Update`, `alg:samp-update`, Section 6.2, proof of **Lemma 6.2**). -/
structure UpdatePassSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ) : Prop where
  /-- Exact `μ_{𝒟 \ {c₀}}`-averaged returning (`Sum.inl`) measure for insertion (`op = true`). -/
  true_prob_inl : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ true childUpd X) (fun s => s.val = Sum.inl Y) =
      ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure 𝒟 Y
  /-- Exact `μ_{𝒟 \ {c₀}}`-averaged continuing (`Sum.inr`) measure for insertion (`op = true`). -/
  true_prob_inr : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ true childUpd X) (fun s => s.val = Sum.inr Y) =
      ((1 + Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure (𝒟.erase c₀) Y
  /-- Pointwise returning (`Sum.inl`) probability for removal (`op = false`) on `Ω_{𝒟 \ {c₀}}`. -/
  false_prob_inl_pt : ∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y : Assignment V Q,
    pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inl Y) =
      if Y = X then (1 - Φ.marginalViolProb 𝒟 c₀) / 2 else 0
  /-- Total returning (`Sum.inl`) probability `(1 - r) / 2` for removal on `Ω_{𝒟 \ {c₀}}`. -/
  false_ret_mass : ∀ X ∈ Φ.solSet (𝒟.erase c₀),
    ∑ Y : Assignment V Q,
      pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inl Y) =
      (1 - Φ.marginalViolProb 𝒟 c₀) / 2
  /-- Total continuing (`Sum.inr`) probability `(1 + r) / 2` for removal on `Ω_{𝒟 \ {c₀}}`. -/
  false_cont_mass : ∀ X ∈ Φ.solSet (𝒟.erase c₀),
    ∑ Y : Assignment V Q,
      pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inr Y) =
      (1 + Φ.marginalViolProb 𝒟 c₀) / 2
  /-- Exact `μ_{𝒟 \ {c₀}}`-averaged returning (`Sum.inl`) measure for removal (`op = false`). -/
  false_prob_inl : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inl Y) =
      ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure (𝒟.erase c₀) Y
  /-- Exact `μ_{𝒟 \ {c₀}}`-averaged continuing (`Sum.inr`) measure for removal (`op = false`). -/
  false_prob_inr : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inr Y) =
      Φ.solMeasure (𝒟.erase c₀) Y - ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure 𝒟 Y
  /-- Uniform finite expected oracle queries and time steps for every `op` and `X`. -/
  finiteCost : ∀ (op : Bool) (X : Assignment V Q),
    HasFiniteCost (updatePassPMF Φ 𝒟 c₀ op childUpd X)
  /-- `μ_{𝒟 \ {c₀}}`-averaged expected one-pass oracle queries bounded by
  `204 + (1/2) W_br Q_upd`. -/
  expQueries_le : ∀ op : Bool,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpQueries (updatePassPMF Φ 𝒟 c₀ op childUpd X) ≤
      204 + (1 / 2 : ℝ) *
        (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T) *
        Q_upd
  /-- `μ_{𝒟 \ {c₀}}`-averaged expected one-pass time steps bounded by
  `1005 (k + 1) (D + 1)^2 + (1/2) W_br T_upd`. -/
  expSteps_le : ∀ op : Bool,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpSteps (updatePassPMF Φ 𝒟 c₀ op childUpd X) ≤
      1005 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + (1 / 2 : ℝ) *
        (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T) *
        T_upd

private lemma propose_sum_split (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    (f : Option (Finset C) → ℝ) (g₀ : ℝ) (gE gO : Finset C → ℝ)
    (h0 : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = none) ≠ 0 → f none = g₀)
    (hE : ∀ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
      treeWeight Φ 𝒟 c₀ T ≠ 0 → f (some T) = gE T)
    (hO : ∀ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
      treeWeight Φ 𝒟 c₀ T ≠ 0 → f (some T) = gO T) :
    ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) * f optT =
      (1 - ∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T) * g₀ +
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T * gE T) +
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒟 c₀ T * gO T) := by
  have hprop_none : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = none) =
      1 - ∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T := by
    have htot := sum_pmfProb_val_eq_one (proposePMF Φ 𝒟 c₀)
    rw [Fintype.sum_option] at htot
    simp_rw [hprop.prob_some, Fintype.sum_ite_mem] at htot; linarith
  rw [Fintype.sum_option, add_assoc]
  rw [show pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = none) * f none =
      (1 - ∑ T ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T) * g₀ by
    by_cases h : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = none) = 0
    · rw [h, zero_mul, ← hprop_none, h, zero_mul]
    · rw [h0 h, hprop_none]]
  congr 1; simp_rw [hprop.prob_some, ite_zero_mul, Fintype.sum_ite_mem]
  rw [← sum_twoTrees_even_add_odd Φ 𝒟 c₀]; congr 1
  · exact Finset.sum_congr rfl fun T hT => by
      by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
      · simp only [hw, zero_mul]
      · rw [hE T hT hw]
  · exact Finset.sum_congr rfl fun T hT => by
      by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
      · simp only [hw, zero_mul]
      · rw [hO T hT hw]

private lemma propose_sum_true (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    (f : Option (Finset C) → ℝ) (c d : ℝ) (g : Finset C → ℝ)
    (h0 : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = none) ≠ 0 → f none = c + (1 / 2) * d)
    (hE : ∀ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
      treeWeight Φ 𝒟 c₀ T ≠ 0 → f (some T) = c + (1 / 2) * g T)
    (hO : ∀ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
      treeWeight Φ 𝒟 c₀ T ≠ 0 → f (some T) = c + (1 / 2) * d) :
    ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) * f optT =
      c + ((1 / 2 : ℝ) *
        (1 - ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T)) * d +
      (1 / 2 : ℝ) * ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
        treeWeight Φ 𝒟 c₀ T * g T := by
  rw [propose_sum_split Φ hprop f (c + (1 / 2) * d) (fun T => c + (1 / 2) * g T)
    (fun _ => c + (1 / 2) * d) h0 hE hO]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc,
    show ∀ x : ℝ, x * (1 / 2 : ℝ) = (1 / 2 : ℝ) * x from fun _ => mul_comm _ _, mul_assoc,
    ← Finset.mul_sum, ← sum_twoTrees_even_add_odd Φ 𝒟 c₀ (treeWeight Φ 𝒟 c₀)]
  ring

private lemma propose_sum_false (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    (f : Option (Finset C) → ℝ) (a b : ℝ) (g : Finset C → ℝ)
    (h0 : pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = none) ≠ 0 → f none = a)
    (hE : ∀ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
      treeWeight Φ 𝒟 c₀ T ≠ 0 → f (some T) = b)
    (hO : ∀ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
      treeWeight Φ 𝒟 c₀ T ≠ 0 → f (some T) = a + (1 / 2) * g T) :
    ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) * f optT =
      (1 - ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T) * a +
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T) * b +
      (1 / 2 : ℝ) * ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
        treeWeight Φ 𝒟 c₀ T * g T := by
  rw [propose_sum_split Φ hprop f a (fun _ => b) (fun T => a + (1 / 2) * g T) h0 hE hO]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc,
    show ∀ x : ℝ, x * (1 / 2 : ℝ) = (1 / 2 : ℝ) * x from fun _ => mul_comm _ _, mul_assoc,
    ← Finset.mul_sum, ← sum_twoTrees_even_add_odd Φ 𝒟 c₀ (treeWeight Φ 𝒟 c₀)]
  ring

private lemma propose_prob_some_ne_zero (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {D k : ℕ} (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hw : treeWeight Φ 𝒟 c₀ T ≠ 0) :
    pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = some T) ≠ 0 := by
  rw [hprop.prob_some, ite_eq_left hT]; exact hw

omit [∀ v, Nonempty (Q v)] [Fintype C] in
private lemma sum_nbrTwo_even_add_odd (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (B : ℝ) :
    (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * B) +
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card),
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * B) =
    (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T) * B := by
  rw [sum_twoTrees_even_add_odd, Finset.sum_mul]

private lemma updatePass_true_prob_inl (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hc₀ : c₀ ∈ 𝒟) (hpos_p : 0 < Φ.partitionFun 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀)) {childUpd : ChildUpdFn V Q C}
    (hK : UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd) (Y : Assignment V Q) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ true childUpd X) (fun s => s.val = Sum.inl Y) =
      ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure 𝒟 Y := by
  rw [sum_solMeasure_congr_solSet Φ (𝒟.erase c₀) _
      (fun X => (1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then (if X = Y then 1 else 0) else 0))
      fun X hX => by
        rw [show updatePassPMF Φ 𝒟 c₀ true childUpd X = _ from ite_eq_left hX,
          (hK.outer_bind true X hX).prob (fun x => x = Sum.inl Y),
          propose_sum_true Φ hprop _
            ((1 / 2 : ℝ) * (if Φ.satisfies c₀ X = true then (if X = Y then 1 else 0) else 0))
            0 (fun _ => 0)
            (fun h => by rw [(hK.true_spec X none h).prob_inl Y]; ring)
            (fun T hT hw => by
              rw [(hK.true_spec X (some T)
                (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)).prob_inl Y]
              ring)
            (fun T hT hw => by
              rw [(hK.true_spec X (some T)
                (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)).prob_inl Y]
              ring)]
        simp only [mul_zero, Finset.sum_const_zero, add_zero],
    sum_solMeasure_mul_half,
    Finset.sum_eq_single Y (fun _ _ hne => by simp only [hne, ↓reduceIte, ite_self, mul_zero])
      (fun h => absurd (Finset.mem_univ Y) h)]
  simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
  rw [show (if Φ.satisfies c₀ Y = true then (1 / 2 : ℝ) * Φ.solMeasure (𝒟.erase c₀) Y else 0) =
      (1 / 2 : ℝ) * (if Φ.satisfies c₀ Y = true then Φ.solMeasure (𝒟.erase c₀) Y else 0) by
    split_ifs <;> ring, solMeasure_erase_if_satisfies Φ hc₀ hpos_p hpos_m Y]
  ring

private lemma updatePass_true_prob_inr (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hc₀ : c₀ ∈ 𝒟) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hK : UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd)
    (hpr : UpdatePassRouteAvgsSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd)
    (hbr_E : TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k true childUpd Q_upd T_upd (fun T => Even T.card))
    (Y : Assignment V Q) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ true childUpd X) (fun s => s.val = Sum.inr Y) =
      ((1 + Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure (𝒟.erase c₀) Y := by
  let cY : Assignment V Q → ℝ := fun X => (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
    pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) (fun s => s.val = Sum.inr Y) else 0)
  rw [sum_solMeasure_congr_solSet Φ (𝒟.erase c₀) _ (fun X => cY X +
      ((1 / 2 : ℝ) *
        (1 - ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T)) *
        (if X = Y then 1 else 0) +
      (1 / 2 : ℝ) * ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T *
        pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X) (fun s => s.val = Sum.inr Y))
    fun X hX => by
      rw [show updatePassPMF Φ 𝒟 c₀ true childUpd X = _ from ite_eq_left hX,
        (hK.outer_bind true X hX).prob (fun x => x = Sum.inr Y),
        propose_sum_true Φ hprop _ (cY X) (if X = Y then 1 else 0)
          (fun T => pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X)
            (fun s => s.val = Sum.inr Y))
          (fun h => by
            rw [(hK.true_spec X none h).prob_inr Y]
            simp only [cY, updatePassTrueTails, pmfProb_costPure_val_eq, Sum.inr.injEq])
          (fun T hT hw => by
            rw [(hK.true_spec X (some T)
              (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)).prob_inr Y]
            simp only [cY, updatePassTrueTails, (Finset.mem_filter.mp hT).2, ↓reduceIte])
          (fun T hT hw => by
            rw [(hK.true_spec X (some T)
              (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)).prob_inr Y]
            simp only [cY, updatePassTrueTails,
              Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hT).2, ↓reduceIte,
              pmfProb_costPure_val_eq, Sum.inr.injEq])]]
  dsimp only [cY]; simp_rw [mul_add, Finset.sum_add_distrib, sum_solMeasure_mul_half]
  rw [sum_solMeasure_mul_indicator, hbr_E.prob_inr_avg Y]
  have hcomb := sum_nuEven_join Φ hc₀ fun T X =>
    pmfProb (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X) (fun s => s.val = Sum.inr Y)
  have hwd := congrArg (· * Φ.solMeasure (𝒟.erase c₀) Y) (sum_odd_sub_even_treeWeight Φ hc₀ hpos_D)
  rw [sub_mul] at hwd
  linarith [hpr.true_prob_inr Y, hwd]

private lemma updatePass_false_prob_inl_pt (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀)) {childUpd : ChildUpdFn V Q C}
    (hK : UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd)
    (X : Assignment V Q) (hX : X ∈ Φ.solSet (𝒟.erase c₀)) (Y : Assignment V Q) :
    pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inl Y) =
      if Y = X then (1 - Φ.marginalViolProb 𝒟 c₀) / 2 else 0 := by
  rw [show updatePassPMF Φ 𝒟 c₀ false childUpd X = _ from ite_eq_left hX,
    (hK.outer_bind false X hX).prob (fun x => x = Sum.inl Y),
    propose_sum_split Φ hprop _ ((1 / 2 : ℝ) * (if X = Y then 1 else 0))
      (fun _ => if X = Y then 1 else 0) (fun _ => 0)
      (fun _ => (hK.false_none X).prob_inl Y)
      (fun T hT _ => by
        simp only [updatePassKernel, (Finset.mem_filter.mp hT).2, ↓reduceIte,
          pmfProb_addCost_val_eq, pmfProb_costPure_val_eq, Sum.inl.injEq])
      (fun T hT hw => (hK.false_odd X T (Finset.mem_filter.mp hT).2
        (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)).prob_inl Y)]
  simp_rw [mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
    ← sum_twoTrees_even_add_odd Φ 𝒟 c₀ (treeWeight Φ 𝒟 c₀)]
  have hw_diff := sum_odd_sub_even_treeWeight Φ hc₀ hpos_D
  by_cases hYX : Y = X
  · subst hYX; simp only [↓reduceIte]; linarith
  · simp only [hYX, Ne.symm hYX, ↓reduceIte, mul_zero, add_zero]

private lemma updatePass_false_prob_inr (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hK : UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd)
    (hpr : UpdatePassRouteAvgsSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd)
    (hbr_O : TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k false childUpd Q_upd T_upd (fun T => Odd T.card))
    (Y : Assignment V Q) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inr Y) =
      Φ.solMeasure (𝒟.erase c₀) Y - ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure 𝒟 Y := by
  rw [sum_solMeasure_congr_solSet Φ (𝒟.erase c₀) _ (fun X =>
      ((1 / 2 : ℝ) *
        (1 - ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T)) *
        (if X = Y then 1 else 0) +
      (1 / 2 : ℝ) * ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒟 c₀ T *
        pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X) (fun s => s.val = Sum.inr Y))
    fun X hX => by
      rw [show updatePassPMF Φ 𝒟 c₀ false childUpd X = _ from ite_eq_left hX,
        (hK.outer_bind false X hX).prob (fun x => x = Sum.inr Y),
        propose_sum_false Φ hprop _ ((1 / 2 : ℝ) * (if X = Y then 1 else 0)) 0
          (fun T => pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)
            (fun s => s.val = Sum.inr Y))
          (fun _ => (hK.false_none X).prob_inr Y)
          (fun T hT _ => by
            simp only [updatePassKernel, (Finset.mem_filter.mp hT).2, ↓reduceIte,
              pmfProb_addCost_val_eq, pmfProb_costPure_val_eq, reduceCtorEq])
          (fun T hT hw => (hK.false_odd X T (Finset.mem_filter.mp hT).2
            (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)).prob_inr Y)]
      ring]
  simp_rw [mul_add, Finset.sum_add_distrib, sum_solMeasure_mul_half]
  rw [sum_solMeasure_mul_indicator, hbr_O.prob_inr_avg Y, sum_nuOdd_eq_filter, hpr.false_prob_inr Y]
  ring

private lemma updatePass_false_cost_avg (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀)) {childUpd : ChildUpdFn V Q C}
    (F : CostedPMF (Assignment V Q ⊕ Assignment V Q) → ℝ) (F_prop c₀_ov : ℝ)
    (houter : ∀ X ∈ Φ.solSet (𝒟.erase c₀), F (updatePassPMF Φ 𝒟 c₀ false childUpd X) =
      F_prop + ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) *
        F (updatePassKernel Φ 𝒟 c₀ false childUpd X optT))
    (hnone : ∀ X, F (updatePassKernel Φ 𝒟 c₀ false childUpd X none) = c₀_ov)
    (heven : ∀ X, F (addCost 0 1 (costPure (Sum.inl X))) = c₀_ov)
    (hodd : ∀ X T, Odd T.card → pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = some T) ≠ 0 →
      F (updatePassKernel Φ 𝒟 c₀ false childUpd X (some T)) =
        c₀_ov + (1 / 2 : ℝ) * F (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X)) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X * F (updatePassPMF Φ 𝒟 c₀ false childUpd X) =
      F_prop + c₀_ov + (1 / 2 : ℝ) * ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒟 c₀ T *
          F (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X) := by
  rw [sum_solMeasure_congr_solSet Φ (𝒟.erase c₀) _ (fun X => F_prop + c₀_ov + (1 / 2 : ℝ) *
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒟 c₀ T *
        F (updateTreeBranchPMF Φ 𝒟 c₀ false childUpd T X))
    fun X hX => by
      rw [houter X hX, propose_sum_false Φ hprop _ c₀_ov c₀_ov _ (fun _ => hnone X)
        (fun T hT _ => by
          simp only [updatePassKernel, (Finset.mem_filter.mp hT).2, ↓reduceIte, heven X])
        (fun T hT hw => hodd X T (Finset.mem_filter.mp hT).2
          (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw))]
      ring]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_solMeasure_eq_one Φ hpos_m,
    one_mul, sum_solMeasure_mul_half]

private lemma updatePass_true_cost_avg (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀)) {childUpd : ChildUpdFn V Q C}
    (F : CostedPMF (Assignment V Q ⊕ Assignment V Q) → ℝ) (F_prop c_ov : ℝ)
    (houter : ∀ X ∈ Φ.solSet (𝒟.erase c₀), F (updatePassPMF Φ 𝒟 c₀ true childUpd X) =
      F_prop + ∑ optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) *
        F (updatePassKernel Φ 𝒟 c₀ true childUpd X optT))
    (hpure : ∀ X, F (costPure (Sum.inr X)) = 0)
    (hker : ∀ X optT, pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.val = optT) ≠ 0 →
      F (updatePassKernel Φ 𝒟 c₀ true childUpd X optT) =
        c_ov + (1 / 2 : ℝ) * (if Φ.violates c₀ X = true then
          F (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
        (1 / 2 : ℝ) * F (updatePassTrueTails Φ 𝒟 c₀ childUpd X optT)) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X * F (updatePassPMF Φ 𝒟 c₀ true childUpd X) =
      F_prop + c_ov +
      (1 / 2 : ℝ) * ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        (if Φ.violates c₀ X = true then F (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0) +
      (1 / 2 : ℝ) * ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T *
          F (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X) := by
  let cX : Assignment V Q → ℝ := fun X => c_ov + (1 / 2 : ℝ) *
    (if Φ.violates c₀ X = true then F (updatePostRoutePMF Φ 𝒟 c₀ true childUpd {c₀} X) else 0)
  rw [sum_solMeasure_congr_solSet Φ (𝒟.erase c₀) _ (fun X => F_prop + (cX X +
      ((1 / 2 : ℝ) *
        (1 - ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T)) * 0 +
      (1 / 2 : ℝ) * ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒟 c₀ T *
        F (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X)))
    fun X hX => by
      rw [houter X hX, propose_sum_true Φ hprop _ (cX X) 0
        (fun T => F (updateTreeBranchPMF Φ 𝒟 c₀ true childUpd T X))
        (fun h => by rw [hker X none h]; simp only [cX, updatePassTrueTails, hpure X])
        (fun T hT hw => by
          rw [hker X (some T) (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)]
          simp only [cX, updatePassTrueTails, (Finset.mem_filter.mp hT).2, ↓reduceIte])
        (fun T hT hw => by
          rw [hker X (some T) (propose_prob_some_ne_zero Φ hprop (Finset.mem_filter.mp hT).1 hw)]
          simp only [cX, updatePassTrueTails,
            Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hT).2, ↓reduceIte, hpure X])]]
  dsimp only [cX]
  simp_rw [mul_zero, add_zero, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_solMeasure_eq_one Φ hpos_m, one_mul, sum_solMeasure_mul_half]
  ring

private lemma updatePass_expQueries_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hc₀ : c₀ ∈ 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hK : UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd)
    (hpr : UpdatePassRouteAvgsSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd)
    (hbr_E : TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k true childUpd Q_upd T_upd (fun T => Even T.card))
    (hbr_O : TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k false childUpd Q_upd T_upd (fun T => Odd T.card))
    (op : Bool) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExpQueries (updatePassPMF Φ 𝒟 c₀ op childUpd X) ≤
      204 + (1 / 2 : ℝ) *
        (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T) *
        Q_upd := by
  have hcq := sum_nbrTwo_even_add_odd Φ 𝒟 c₀ Q_upd
  cases op
  · rw [updatePass_false_cost_avg Φ hpos_m hprop pmfExpQueries (pmfExpQueries (proposePMF Φ 𝒟 c₀)) 0
      (fun X hX => by rw [show updatePassPMF Φ 𝒟 c₀ false childUpd X = _ from ite_eq_left hX]
                      exact (hK.outer_bind false X hX).expQueries)
      (fun X => (hK.false_none X).expQueries)
      (fun X => by simp only [pmfExpQueries_addCost_costPure, Nat.cast_zero])
      (fun X T ho h => by rw [(hK.false_odd X T ho h).expQueries, zero_add])]
    have hbo := hbr_O.expQueries_avg_le; rw [sum_nuOdd_eq_filter] at hbo
    linarith [hprop.expQueries_le, hpr.false_expQueries_le]
  · rw [updatePass_true_cost_avg Φ hpos_m hprop pmfExpQueries (pmfExpQueries (proposePMF Φ 𝒟 c₀))
      (1 / 2)
      (fun X hX => by rw [show updatePassPMF Φ 𝒟 c₀ true childUpd X = _ from ite_eq_left hX]
                      exact (hK.outer_bind true X hX).expQueries)
      (fun X => pmfExpQueries_costPure _) (fun X optT h => (hK.true_spec X optT h).expQueries)]
    have hnu := sum_nuEven_join Φ hc₀ fun T X =>
      pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X)
    linarith [hprop.expQueries_le, hbr_E.expQueries_avg_le, hpr.true_expQueries_le]

private lemma updatePass_expSteps_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟) (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (hprop : ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀))
    {childUpd : ChildUpdFn V Q C} {Q_upd T_upd : ℝ}
    (hK : UpdatePassKernelSpecs Φ 𝒟 c₀ childUpd)
    (hpr : UpdatePassRouteAvgsSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd)
    (hbr_E : TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k true childUpd Q_upd T_upd (fun T => Even T.card))
    (hbr_O : TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k false childUpd Q_upd T_upd (fun T => Odd T.card))
    (op : Bool) :
    ∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExpSteps (updatePassPMF Φ 𝒟 c₀ op childUpd X) ≤
      1005 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + (1 / 2 : ℝ) *
        (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T) *
        T_upd := by
  set S : ℝ := ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD2 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hS_ge : (4 : ℝ) ≤ S := by dsimp only [S]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpt : pmfExpSteps (proposePMF Φ 𝒟 c₀) ≤ 1000 * S :=
    hprop.expSteps_le.trans_eq (by dsimp only [S]; ring)
  have hct := sum_nbrTwo_even_add_odd Φ 𝒟 c₀ T_upd
  rw [show 1005 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 = 1005 * S by dsimp only [S]; ring]
  cases op
  · rw [updatePass_false_cost_avg Φ hpos_m hprop pmfExpSteps (pmfExpSteps (proposePMF Φ 𝒟 c₀)) 1
      (fun X hX => by rw [show updatePassPMF Φ 𝒟 c₀ false childUpd X = _ from ite_eq_left hX]
                      exact (hK.outer_bind false X hX).expSteps)
      (fun X => (hK.false_none X).expSteps)
      (fun X => by simp only [pmfExpSteps_addCost_costPure, Nat.cast_one])
      (fun X T ho h => (hK.false_odd X T ho h).expSteps)]
    have hbo : _ ≤ _ + S + _ := hbr_O.expSteps_avg_le; rw [sum_nuOdd_eq_filter] at hbo
    linarith [hpt, hpr.false_expSteps_le, hS_ge]
  · rw [updatePass_true_cost_avg Φ hpos_m hprop pmfExpSteps (pmfExpSteps (proposePMF Φ 𝒟 c₀))
      ((1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2))
      (fun X hX => by rw [show updatePassPMF Φ 𝒟 c₀ true childUpd X = _ from ite_eq_left hX]
                      exact (hK.outer_bind true X hX).expSteps)
      (fun X => pmfExpSteps_costPure _) (fun X optT h => (hK.true_spec X optT h).expSteps)]
    have hW_le : (Φ.maxWidth 𝒟 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.sup_le fun c hc => hk c hc
    have hov : (1 / 2 : ℝ) * ((Φ.maxWidth 𝒟 : ℝ) + 2) ≤ S := by
      dsimp only [S]; nlinarith [hW_le, Nat.cast_nonneg (α := ℝ) k]
    have hnu := sum_nuEven_join Φ hc₀ fun T X =>
      pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ true childUpd T X)
    have hbe : _ ≤ _ + S + _ := hbr_E.expSteps_avg_le
    linarith [hpt, hbe, hpr.true_expSteps_le]

/-- **One-pass specification of Algorithm 4 (`updatePassPMF_spec`)**:
given `Φ.SatisfiesCountingLLL 𝒟 p D`, `1 ≤ D`, `c₀ ∈ 𝒟`, maximum width `k`, and any recursive
oracle `childUpd` satisfying `ChildUpdOK` and `ChildUpdFiniteCost` on strict subsets of `𝒟`:
1. Exact returning and continuing measures under `μ_{𝒟 \ {c₀}}` for `op = true` and `op = false`,
   plus exact pointwise returning/continuing probabilities for `op = false`;
2. Uniform `HasFiniteCost` for every `op : Bool` and `X : Assignment V Q`;
3. Expected one-pass query and step bounds averaged under `μ_{𝒟 \ {c₀}}` for both `op = true` and
   `op = false` (Section 6.2, proof of **Lemma 6.2**, `lem:samp-insert-erase-completed`). -/
theorem updatePassPMF_spec (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) {Q_upd T_upd : ℝ}
    (hchild_ih : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd)
    (hchild_fin : ChildUpdFiniteCost childUpd) :
    UpdatePassSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd := by
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hpos_p := hpos_D 𝒟 Finset.Subset.rfl
  have hpos_m := hpos_D _ (Finset.erase_subset c₀ 𝒟)
  have hprop := proposePMF_correctness_and_efficiency Φ hLLL hD hk 𝒟 Finset.Subset.rfl c₀ hc₀
  have hpr := updatePass_route_avgs Φ hLLL hD hc₀ hk hchild_ih hchild_fin
  have hK := updatePass_kernel_specs Φ hLLL hD hc₀ hk hchild_ih hchild_fin
  have hbr_E :=
    treeBranch_filter_avg Φ (c₀ := c₀) true hLLL hD hk hchild_ih hchild_fin (fun T => Even T.card)
  have hbr_O :=
    treeBranch_filter_avg Φ (c₀ := c₀) false hLLL hD hk hchild_ih hchild_fin (fun T => Odd T.card)
  have hfalse_inl := updatePass_false_prob_inl_pt Φ hc₀ hpos_D hprop hK
  have hret_mass : ∀ X ∈ Φ.solSet (𝒟.erase c₀),
      ∑ Y, pmfProb (updatePassPMF Φ 𝒟 c₀ false childUpd X) (fun s => s.val = Sum.inl Y) =
        (1 - Φ.marginalViolProb 𝒟 c₀) / 2 := fun X hX => by
    simp_rw [hfalse_inl X hX]
    rw [Finset.sum_eq_single X (fun _ _ hne => by simp only [hne, ↓reduceIte])
      (fun h => absurd (Finset.mem_univ X) h)]
    simp only [↓reduceIte]
  refine
    { true_prob_inl := updatePass_true_prob_inl Φ hc₀ hpos_p hpos_m hprop hK
      true_prob_inr := updatePass_true_prob_inr Φ hc₀ hpos_D hprop hK hpr hbr_E
      false_prob_inl_pt := hfalse_inl
      false_ret_mass := hret_mass
      false_cont_mass := fun X hX => by
        have htot := sum_pmfProb_val_eq_one (updatePassPMF Φ 𝒟 c₀ false childUpd X)
        rw [Fintype.sum_sum_type] at htot; linarith [hret_mass X hX]
      false_prob_inl := fun Y => by
        rw [sum_solMeasure_congr_solSet Φ (𝒟.erase c₀) _ _ fun X hX => hfalse_inl X hX Y,
          Finset.sum_eq_single Y (fun _ _ hne => by simp only [Ne.symm hne, ↓reduceIte, mul_zero])
            (fun h => absurd (Finset.mem_univ Y) h)]
        simp only [↓reduceIte, mul_comm]
      false_prob_inr := updatePass_false_prob_inr Φ hprop hK hpr hbr_O
      finiteCost := fun op X => by
        by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
        · rw [show updatePassPMF Φ 𝒟 c₀ op childUpd X = _ from ite_eq_left hX]
          exact (hK.outer_bind op X hX).finiteCost
        · unfold updatePassPMF; rw [ite_eq_right hX]; exact costPure_hasFiniteCost _
      expQueries_le := updatePass_expQueries_le Φ hc₀ hpos_m hprop hK hpr hbr_E hbr_O
      expSteps_le := updatePass_expSteps_le Φ hD hc₀ hk hpos_m hprop hK hpr hbr_E hbr_O }

end UpdatePassMain

end Papers.arxiv_2608_08616
