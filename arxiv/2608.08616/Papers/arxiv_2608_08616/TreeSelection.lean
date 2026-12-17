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

public import Papers.arxiv_2608_08616.TreeSearchBounds

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2, uniform tree selection

The counting algorithm has one scope draw per examined constraint. Its costed law has finite
support since every search path has bounded length. This property is specific to uniform
selection. The analogous sampler uses rejection loops with unbounded running times.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

section Support

variable {α β : Type*}

private lemma finite_addCost (q t : ℕ) {M : CostedPMF α} (h : M.support.Finite) :
    (addCost q t M).support.Finite := by
  rw [addCost, PMF.support_map]
  exact h.image _

private lemma finite_costMap (t : ℕ) (f : α → β) {M : CostedPMF α} (h : M.support.Finite) :
    (costMap t f M).support.Finite := by
  rw [costMap, PMF.support_map]
  exact h.image _

private lemma finite_costBind {M : CostedPMF α} {K : α → CostedPMF β} (h : M.support.Finite)
    (hk : ∀ x, (K x).support.Finite) : (costBind M K).support.Finite := by
  rw [costBind, PMF.support_bind]
  exact h.biUnion fun s _ => finite_addCost _ _ (hk s.val)

private lemma finite_costFold {body : α → β → CostedPMF β}
    (h : ∀ x s, (body x s).support.Finite) (L : List α) (s : β) :
    (costFold body L s).support.Finite := by
  induction L generalizing s with
  | nil => simp [costFold, costPure, PMF.support_pure]
  | cons x L ih => exact finite_costBind (h x s) ih

end Support

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

omit [DecidableEq V] [DecidableEq C] in
private lemma finite_check (Φ : CSPFormula V Q C) (c : C) (X : Assignment V Q) :
    (checkConstraint Φ c X).support.Finite := by
  apply finite_addCost
  simp [costPure, PMF.support_pure]

variable [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

omit [DecidableEq C] in
private lemma finite_drawVars (L : List V) (X : Assignment V Q) :
    (drawVars L X).support.Finite := by
  apply finite_costFold
  intro v Y
  apply finite_costMap
  rw [costDraw, PMF.support_map]
  exact (Set.toFinite _).image _

private lemma finite_finishTree (Φ : CSPFormula V Q C) (T R : Finset C)
    (s : TreeFrontier C) (X : Assignment V Q) :
    (finishTree Φ T R s X).support.Finite := by
  apply finite_addCost
  refine finite_costBind (finite_drawVars _ X) fun Y => ?_
  apply finite_costMap
  exact finite_costFold (fun c _ => finite_costMap _ _ (finite_check Φ c Y)) _ _

variable [LinearOrder C]

/-- Run the lazy search with a fresh uniform draw on each newly visited scope. -/
@[expose] noncomputable def selectTreePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    CostedPMF (Option (Finset C)) :=
  lazyTreePMF Φ 𝒞 c₀ (fun c => drawChecked Φ c (blankAssign V Q))

/-- The tree-selection stage of Algorithm 2 has finite support including the costs. -/
lemma selectTreePMF_support_finite (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    (selectTreePMF Φ 𝒞 c₀).support.Finite := by
  let draw := fun c => drawChecked Φ c (blankAssign V Q)
  have hd (c : C) : (draw c).support.Finite := by
    apply finite_costBind (finite_drawVars _ _)
    exact fun Y => finite_costMap _ _ (finite_check Φ c Y)
  have hg (n : ℕ) (T R : Finset C) (s : TreeFrontier C) (X : Assignment V Q) :
      (growTree Φ 𝒞 draw drawVars n T R s X).support.Finite := by
    induction n generalizing T R s X with
    | zero => exact finite_finishTree Φ T R s X
    | succ n ih =>
      rw [growTree]
      split
      · refine finite_costBind (hd _) fun z => ?_
        dsimp only
        split <;> exact finite_addCost _ _ (ih _ _ _ _)
      · exact finite_finishTree Φ T R s X
  rw [selectTreePMF, lazyTreePMF]
  refine finite_costBind (hd c₀) fun z => ?_
  dsimp only
  split
  · exact finite_addCost _ _ (hg _ _ _ _ _)
  · apply finite_addCost
    simp [costPure, PMF.support_pure]

section Tape

variable [Fintype V] [Fintype C]

omit [LinearOrder C] in
/-- The independent tape for one-shot uniform draws. -/
theorem uniformTapeSpec (Φ : CSPFormula V Q C) :
    LocalTapeSpec Φ (fun c => drawChecked Φ c (blankAssign V Q))
      (uniformPMF (LocalSampleSpace V Q C))
      (fun _ _ => (Fintype.card (Assignment V Q) : ℝ)⁻¹) where
  nonneg _ _ := by positivity
  factor ω := by
    rw [uniformPMF_toReal, card_localSampleSpace, Nat.cast_mul, Nat.cast_prod,
      mul_inv, Finset.prod_inv_distrib]
  observation c g := by
    rw [costExp_drawChecked, zero_mul, add_zero, zero_add, unifAvg]
    simp only [ENNReal.ofReal_inv_of_pos (by positivity : 0 < (Fintype.card (Assignment V Q) : ℝ)),
      ENNReal.ofReal_natCast, localObservation]

/-- Expected local search work before the recursive estimation stage. -/
theorem selectTreePMF_cost (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {D k : ℕ}
    (hc₀ : c₀ ∈ 𝒞) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    let e := pmfExp (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))
    pmfExpQueries (selectTreePMF Φ 𝒞 c₀) ≤ 1 + ((D : ℝ) + 1) ^ 2 * e ∧
    pmfExpSteps (selectTreePMF Φ 𝒞 c₀) ≤
      2 * ((k : ℝ) + 1) + 7 * (k + 1) * ((D : ℝ) + 1) ^ 2 * e := by
  have hq (c : C) (_ : c ∈ 𝒞) : examineCost 1 0
      (fun d => drawChecked Φ d (blankAssign V Q)) c ≤ ↑(1 : ℕ) := by
    simp [examineCost, costExp_drawChecked, unifAvg_const]
  have ht (c : C) (hc : c ∈ 𝒞) : examineCost 0 1
      (fun d => drawChecked Φ d (blankAssign V Q)) c ≤ ↑(2 * (k + 1) : ℕ) := by
    rw [examineCost, costExp_drawChecked, unifAvg_const, add_zero, zero_add, one_mul]
    exact_mod_cast (show 2 * (Φ.vbl c).card + 1 + 1 ≤ 2 * (k + 1) by have := hk c hc; omega)
  convert ((uniformTapeSpec Φ).cost hc₀ hD hk 1 2 le_rfl hq ht).2 using 1 <;>
    norm_num [selectTreePMF]

end Tape

variable [Finite C]

/-- Every successful outcome belongs to the family of rooted two-trees. -/
lemma selectTreePMF_support_some_mem [Finite V] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) {s : CostedOutcome (Option (Finset C))}
    (hs : s ∈ (selectTreePMF Φ 𝒞 c₀).support) {T : Finset C} (hT : s.val = some T) :
    T ∈ Φ.twoTrees 𝒞 c₀ := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite C
  exact (uniformTapeSpec Φ).support_some_mem hc₀ hs hT

variable [Fintype V]

/-- Probability of selecting a particular rooted tree in Algorithm 2. -/
theorem selectTreePMF_prob_some [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.val = some T) =
      uniformProb (treeEvent Φ 𝒞 c₀ T) *
        ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 - Φ.violProb b) := by
  let := Fintype.ofFinite C
  obtain ⟨hsub, hmem, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  exact ((uniformTapeSpec Φ).prob (hsub hmem) (fun t => t = some T)).trans
    (uniform_treeChoice_prob_some Φ hT)

/-- Reaching the recursive stage requires the initial root violation. -/
lemma selectTreePMF_prob_ne_none_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) :
    pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.val ≠ none) ≤ Φ.violProb c₀ := by
  classical
  let := Fintype.ofFinite C
  exact ((uniformTapeSpec Φ).prob hc₀ (fun t => t ≠ none)).le.trans
    (uniform_treeChoice_prob_ne_none_le Φ hc₀)

end Papers.arxiv_2608_08616
