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

public import Papers.arxiv_2608_08616.UpdatePassCore
public import Papers.arxiv_2608_08616.UpdatePlan
public import Papers.arxiv_2608_08616.SamplingPropose
public import Papers.arxiv_2608_08616.SamplingRoute

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2: One-Pass Kernel Definitions and Component-Level Averaging (`UpdatePass`)

This module re-exports `Papers.arxiv_2608_08616.UpdatePassCore` (solution `PMF`s, prefix-erasure
helpers, finite-domain costed bind and fair-coin combinators, and loop linearity) and formalizes
the one-pass kernel and component-level averaging lemmas for **Algorithm 4** (`Update`,
`alg:samp-update`, Section 6.2, **Lemma 6.2** `lem:samp-insert-erase-completed`, and
**Theorem 1.4** `thm:fpaus-sampling-LLL`) of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang,
and Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **One-pass kernel definitions**: `updateRedrawPMF` (Lines 14–15), `updatePostRouteStep` and
   `updatePostRoutePMF` (Lines 12–15), `updateTreeBranchPMF` (Lines 8–15), `updatePassKernel`,
   and `updatePassPMF`.
   Every pass calls the proposal routine and uses only the prescribed local tests.
2. **Inductive child specifications, `Route` pushforward, and post-`Route` analysis**:
   `ChildUpdOK`, `ChildUpdFiniteCost`, `treeEvent_nonempty_of_treeWeight_ne_zero`,
   `routePMF_transport_fn`, `UpdatePostRoutePointwiseSpec`, and `updatePostRoutePMF_pointwise`.
3. **Component-level averaging lemmas**: `OnePassNumericBounds` / `onePass_numeric_bounds`,
   `UpdateTreeBranchAvgSpec` / `updateTreeBranchPMF_avg`,
   `RedrawFilterAvgSpec` / `redraw_filter_avg`, and
   `TreeBranchFilterAvgSpec` / `treeBranch_filter_avg` (combining **Lemma 6.1**, **Lemma 6.3**,
   **Lemma 6.4**, and `sum_treeWeight_mul_localCondDraw_queries` under **Condition 1.1**).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. One-Pass Kernel Definitions (`updatePassPMF`) -/

section UpdatePassDef

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Algorithm 7 with a choice of implementation of the final indexed draw. -/
abbrev RouteKernel (V : Type*) (Q : V → Type*) (C : Type*) :=
  Finset C → C → Finset C → Assignment V Q → CostedPMF (Finset C × Assignment V Q)

/-- Local uniform redraw and recursive insertions stage of **Algorithm 4** (`Update`,
`alg:samp-update`, Lines 14–15, Section 6.2). -/
@[expose] noncomputable def updateRedrawPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T' : Finset C) (X' : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  let A := prepareUpdate Φ 𝒞 c₀ T' true
  let L := A.calls.map fun p => childUpd p.1 p.2 true
  addCost 0 A.steps <| costBind (redraw A.vars.toList X') fun X₁ =>
    costMap 0 Sum.inr (seqKernel L X₁)

/-- Post-`Route` continuation branch of **Algorithm 4** (`Update`, `alg:samp-update`,
Lines 13–15, Section 6.2) given the routed pair `p = (T', X')`. -/
@[expose] noncomputable def updatePostRouteStep (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (p : Finset C × Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  if !op && Odd p.1.card then costPure (Sum.inr p.2)
  else updateRedrawPMF Φ 𝒞 c₀ childUpd p.1 p.2 redraw

/-- Post-`Route` stage of **Algorithm 4** (`Update`, `alg:samp-update`, Lines 12–15,
Section 6.2), composing `routePMF` (**Algorithm 7**) with `updatePostRouteStep`. -/
@[expose] noncomputable def updatePostRoutePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T : Finset C) (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) (route : RouteKernel V Q C := routePMF Φ) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  costBind (route 𝒞 c₀ T X) fun p => updatePostRouteStep Φ 𝒞 c₀ op childUpd p redraw

/-- Forward-transport stage of **Algorithm 4** (`Update`, `alg:samp-update`, Lines 8–15,
Section 6.2) for a fixed proposed $2$-tree `T`. -/
@[expose] noncomputable def updateTreeBranchPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T : Finset C) (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) (route : RouteKernel V Q C := routePMF Φ) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  let A := prepareUpdate Φ 𝒞 c₀ T false
  let L := A.calls.reverse.map fun p => childUpd p.1 p.2 false
  addCost 0 A.steps <| costBind (seqKernel L X) fun X₁ =>
    costBind (rejectLoop X₁ (localAttemptOn Φ T A.boundary A.vars X₁ redraw)) fun X₂ =>
      updatePostRoutePMF Φ 𝒞 c₀ op childUpd T X₂ redraw route

/-- Post-`Propose` branching kernel of one outer iteration of **Algorithm 4** (`Update`,
`alg:samp-update`, Section 6.2). -/
@[expose] noncomputable def updatePassKernel (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (X : Assignment V Q) (optT : Option (Finset C))
    (redraw : ScopeDraw V Q := drawVars) (route : RouteKernel V Q C := routePMF Φ) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  match op, optT with
  | false, some T =>
    if Even T.card then addCost 0 1 (costPure (Sum.inl X))
    else (uniformPMF Bool).bind fun heads =>
      addCost 0 1 (if heads then costPure (Sum.inr X)
        else updateTreeBranchPMF Φ 𝒞 c₀ false childUpd T X redraw route)
  | false, none =>
    (uniformPMF Bool).bind fun heads =>
      addCost 0 1 (if heads then costPure (Sum.inr X) else costPure (Sum.inl X))
  | true, _ =>
    (uniformPMF Bool).bind fun heads =>
      if heads then
        addCost 1 ((Φ.vbl c₀).card + 2) (if Φ.satisfies c₀ X then costPure (Sum.inl X)
          else updatePostRoutePMF Φ 𝒞 c₀ true childUpd {c₀} X redraw route)
      else
        addCost 0 1 (match optT with
          | some T => if Even T.card then updateTreeBranchPMF Φ 𝒞 c₀ true childUpd T X redraw route
              else costPure (Sum.inr X)
          | none => costPure (Sum.inr X))

/-- One outer iteration of **Algorithm 4** (`Update`, `alg:samp-update`, Section 6.2). -/
@[expose] noncomputable def updatePassPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) (route : RouteKernel V Q C := routePMF Φ) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  costBind (proposePMF Φ 𝒞 c₀ redraw) fun o =>
    updatePassKernel Φ 𝒞 c₀ op childUpd X o redraw route

omit [Fintype V] [∀ v, DecidableEq (Q v)] [Fintype C] in
/-- Every child produced by a plan has a root in its active family, which is contained in
the parent. Thus the recursive implementation only needs to test a size counter. -/
lemma updatePassPMF_congr (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (op : Bool)
    {K L : Finset C → C → Bool → Assignment V Q → CostedPMF (Assignment V Q)}
    (h : ∀ A ⊆ 𝒞, ∀ c ∈ A, K A c = L A c) :
    updatePassPMF Φ 𝒞 c₀ op K = updatePassPMF Φ 𝒞 c₀ op L := by
  have hlist (T : Finset C) (b f : Bool) :
      (prepareUpdate Φ 𝒞 c₀ T b).calls.map (fun e => K e.1 e.2 f) =
        (prepareUpdate Φ 𝒞 c₀ T b).calls.map (fun e => L e.1 e.2 f) := by
    apply List.map_congr_left
    intro e he
    simp only [prepareUpdate, buildChildren_val] at he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    have hs : nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1) ⊆ 𝒞 := by
      refine Finset.union_subset Finset.sdiff_subset ?_
      intro c hc
      have hm := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1
    exact congrFun (h _ hs _ (nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i)) f
  have hpost (b : Bool) (T : Finset C) (X : Assignment V Q) :
      updatePostRoutePMF Φ 𝒞 c₀ b K T X = updatePostRoutePMF Φ 𝒞 c₀ b L T X := by
    apply congrArg (costBind (routePMF Φ 𝒞 c₀ T X))
    funext p
    simp only [updatePostRouteStep, updateRedrawPMF, hlist]
  have htree (b : Bool) (T : Finset C) (X : Assignment V Q) :
      updateTreeBranchPMF Φ 𝒞 c₀ b K T X = updateTreeBranchPMF Φ 𝒞 c₀ b L T X := by
    simp only [updateTreeBranchPMF, List.map_reverse, hlist, hpost]
  funext X
  apply congrArg (costBind (proposePMF Φ 𝒞 c₀))
  funext t
  cases op <;> cases t <;> simp only [updatePassKernel, hpost, htree]

end UpdatePassDef

/-! ### 2. Inductive Child Specifications, Route Pushforward, and Post-Route Pointwise Analysis -/

section UpdatePassPointwise

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Inductive correctness and expected-cost specification for a recursive `childUpd` oracle on all
strict subfamilies `ℰ ⊂ 𝒟` (**Lemma 6.2**, `lem:samp-insert-erase-completed`, Section 6.2). -/
structure ChildUpdOK [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [DecidableEq C] (Φ : CSPFormula V Q C) (𝒟 : Finset C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ) : Prop where
  /-- Exact insertion transport `μ_{ℰ \ {d}} → μ_ℰ` on every strict subfamily `ℰ ⊂ 𝒟`. -/
  insert_transport : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ, ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (ℰ.erase d) X *
      pmfProb (childUpd ℰ d true X) (fun s => s.val = Y) = Φ.solMeasure ℰ Y
  /-- Exact removal transport `μ_ℰ → μ_{ℰ \ {d}}` on every strict subfamily `ℰ ⊂ 𝒟`. -/
  remove_transport : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ, ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure ℰ X *
      pmfProb (childUpd ℰ d false X) (fun s => s.val = Y) = Φ.solMeasure (ℰ.erase d) Y
  /-- Expected oracle queries for insertion bounded by `Q_upd`. -/
  insert_queries_le : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ,
    ∑ X : Assignment V Q, Φ.solMeasure (ℰ.erase d) X *
      pmfExpQueries (childUpd ℰ d true X) ≤ Q_upd
  /-- Expected time steps for insertion bounded by `T_upd`. -/
  insert_steps_le : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ,
    ∑ X : Assignment V Q, Φ.solMeasure (ℰ.erase d) X *
      pmfExpSteps (childUpd ℰ d true X) ≤ T_upd
  /-- Expected oracle queries for removal bounded by `Q_upd`. -/
  remove_queries_le : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ,
    ∑ X : Assignment V Q, Φ.solMeasure ℰ X *
      pmfExpQueries (childUpd ℰ d false X) ≤ Q_upd
  /-- Expected time steps for removal bounded by `T_upd`. -/
  remove_steps_le : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ,
    ∑ X : Assignment V Q, Φ.solMeasure ℰ X *
      pmfExpSteps (childUpd ℰ d false X) ≤ T_upd

/-- Uniform finite-cost hypothesis for a recursive `childUpd` oracle across all arguments. -/
@[expose] def ChildUpdFiniteCost (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) →
    Assignment V Q → CostedPMF (Assignment V Q)) : Prop :=
  ∀ ℰ d op' X, HasFiniteCost (childUpd ℰ d op' X)

lemma treeEvent_nonempty_of_treeWeight_ne_zero [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hw : treeWeight Φ 𝒞 c₀ T ≠ 0) : (treeEvent Φ 𝒞 c₀ T).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact hw (by simp only [treeWeight, uniformProb, hemp, Finset.card_empty, Nat.cast_zero,
    zero_div, zero_mul])

private lemma sum_swap_push {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (K : α → β → ℝ) (ν : β → ℝ)
    (htrans : ∀ y, ∑ x, μ x * K x y = ν y) (g : β → ℝ) :
    ∑ x, μ x * (∑ y, K x y * g y) = ∑ y, ν y * g y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← htrans y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma routePMF_sum_pair [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q)
    (g : Finset C × Assignment V Q → ℝ) :
    ∑ p : Finset C × Assignment V Q,
      pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val = p) * g p =
    ∑ T' : Finset C, pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') * g (T', X) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T' _ => (Finset.sum_eq_single X (fun X' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ X) h)).trans ?_
  · have hz : pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val = (T', X')) = 0 := by
      rw [pmfProb_eq_pmfExp, pmfExp_def]
      refine (tsum_congr fun s => ?_).trans tsum_zero
      by_cases hs : s ∈ (routePMF Φ 𝒞 c₀ T X).support
      · have hne_s : s.val ≠ (T', X') := fun h =>
          hne ((congrArg Prod.snd h).symm.trans (routePMF_assignment_invariant Φ 𝒞 c₀ T X hs))
        simp only [hne_s, ↓reduceIte, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hs
        simp only [hs, ENNReal.toReal_zero, zero_mul]
    rw [hz, zero_mul]
  · congr 1
    rw [pmfProb_eq_pmfExp, pmfProb_eq_pmfExp, pmfExp_def, pmfExp_def]
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ (routePMF Φ 𝒞 c₀ T X).support
    · have hiff : s.val = (T', X) ↔ s.val.1 = T' :=
        ⟨fun h => congrArg Prod.fst h,
         fun h => Prod.ext h (routePMF_assignment_invariant Φ 𝒞 c₀ T X hs)⟩
      by_cases h1 : s.val.1 = T'
      · simp only [hiff, h1, ↓reduceIte]
      · simp only [hiff, h1, ↓reduceIte]
    · rw [PMF.mem_support_iff, not_not] at hs
      simp only [hs, ENNReal.toReal_zero, zero_mul]

/-- Pushforward of any function `g` on routed pairs `(T', X')` through `routePMF`
(**Algorithm 7**, **Lemma 6.4**), given balanced input/output weights `ν_in, ν_out`. -/
lemma routePMF_transport_fn [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (X : Assignment V Q)
    (ν_in ν_out : Finset C → Assignment V Q → ℝ)
    (hnn : ∀ T ∈ Φ.twoTrees 𝒞 c₀, 0 ≤ ν_in T X)
    (hbal : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ν_in T X = ∑ T' ∈ Φ.twoTrees 𝒞 c₀, ν_out T' X)
    (htrans : ∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') = ν_out T' X)
    (g : Finset C → Assignment V Q → ℝ) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, ν_in T X * (∑ p : Finset C × Assignment V Q,
      pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val = p) * g p.1 p.2) =
    ∑ T' ∈ Φ.twoTrees 𝒞 c₀, ν_out T' X * g T' X := by
  have hsum1 : ∀ T, ∑ T' : Finset C, pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') = 1 :=
    fun T => by
      have h := routePMF_sum_pair Φ 𝒞 c₀ T X (fun _ => 1)
      simp only [mul_one] at h
      rw [← h]
      exact sum_pmfProb_val_eq_one _
  have hout_zero : ∀ T' ∉ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') = 0 := by
    have htot : ∑ T' : Finset C, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
        ∑ T' ∈ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') := by
      rw [Finset.sum_comm,
        Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum, hsum1 T, mul_one], hbal]
      exact (Finset.sum_congr rfl fun T' hT' => htrans T' hT').symm
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ (Φ.twoTrees 𝒞 c₀))
      (f := fun T' => ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T'))
    have hsdiff_zero : ∑ T' ∈ Finset.univ \ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') = 0 := by linarith
    intro T' hT'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun T hT => mul_nonneg (hnn T hT) (pmfProb_nonneg _ _))).mp hsdiff_zero
      T' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ T', hT'⟩)
  have hstep : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ν_in T X * (∑ p : Finset C × Assignment V Q,
        pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val = p) * g p.1 p.2) =
      ∑ T' : Finset C, (∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T')) * g T' X := by
    rw [Finset.sum_congr rfl fun T _ => by
      rw [routePMF_sum_pair Φ 𝒞 c₀ T X (fun p => g p.1 p.2), Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun T' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only; ring
  rw [hstep, ← Finset.sum_subset (Finset.subset_univ (Φ.twoTrees 𝒞 c₀))]
  · exact Finset.sum_congr rfl fun T' hT' => by rw [htrans T' hT']
  · intro T' _ hT'; rw [hout_zero T' hT', zero_mul]

/-- Pointwise finite-cost, return-vanishing, continuation-probability, and expected-cost
decomposition for `updatePostRoutePMF` (**Algorithm 4**, Lines 12–15, Section 6.2). -/
structure UpdatePostRoutePointwiseSpec [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (op : Bool)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T : Finset C) (X : Assignment V Q) : Prop where
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)
  /-- Zero returning (`Sum.inl`) probability from the post-`Route` stage. -/
  prob_inl : ∀ Y : Assignment V Q,
    pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.val = Sum.inl Y) = 0
  /-- Exact continuing (`Sum.inr`) probability decomposed over the `Route` output `(T', X')`. -/
  prob_inr : ∀ Y : Assignment V Q,
    pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.val = Sum.inr Y) =
      ∑ p : Finset C × Assignment V Q,
        pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.val = p) *
          pmfProb (updatePostRouteStep Φ 𝒟 c₀ op childUpd p) (fun s => s.val = Sum.inr Y)
  /-- Exact expected oracle queries decomposed into `Route` plus post-`Route` redraw/insert. -/
  expQueries :
    pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) =
      pmfExpQueries (routePMF Φ 𝒟 c₀ T X) +
        ∑ p : Finset C × Assignment V Q,
          pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.val = p) *
            pmfExpQueries (updatePostRouteStep Φ 𝒟 c₀ op childUpd p)
  /-- Exact expected time steps decomposed into `Route` plus post-`Route` redraw/insert. -/
  expSteps :
    pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) =
      pmfExpSteps (routePMF Φ 𝒟 c₀ T X) +
        ∑ p : Finset C × Assignment V Q,
          pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.val = p) *
            pmfExpSteps (updatePostRouteStep Φ 𝒟 c₀ op childUpd p)

private lemma updatePostRouteStep_finiteCost_and_prob_inl [Finite V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (op : Bool)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} (hsumm : ChildUpdFiniteCost childUpd)
    (p : Finset C × Assignment V Q) :
    HasFiniteCost (updatePostRouteStep Φ 𝒟 c₀ op childUpd p) ∧
    ∀ Y : Assignment V Q,
      pmfProb (updatePostRouteStep Φ 𝒟 c₀ op childUpd p) (fun s => s.val = Sum.inl Y) = 0 := by
  let _ := Fintype.ofFinite V
  classical
  unfold updatePostRouteStep
  split_ifs
  · refine ⟨costPure_hasFiniteCost _, fun Y => ?_⟩
    rw [pmfProb_costPure]
    simp only [reduceCtorEq, ↓reduceIte]
  · let A := prepareUpdate Φ 𝒟 c₀ p.1 true
    have hs := seqKernel_hasFiniteCost (A.calls.map fun e => childUpd e.1 e.2 true)
      (fun K hK => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hK; exact hsumm _ _ true)
    let inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q := Sum.inr
    have hb := costBind_fintype_spec (drawVars A.vars.toList p.2)
      (fun X₁ => costMap 0 inr (seqKernel _ X₁))
      (drawVars_cost A.vars p.2).1 (fun X₁ => costMap_hasFiniteCost 0 inr (hs X₁))
    refine ⟨addCost_hasFiniteCost 0 A.steps hb.finiteCost, fun Y => ?_⟩
    rw [updateRedrawPMF, pmfProb_addCost (P := fun x => x = Sum.inl Y),
      hb.prob (fun x => x = Sum.inl Y)]
    refine Finset.sum_eq_zero fun X₁ _ => mul_eq_zero_of_right _ ?_
    rw [pmfProb_costMap (P := fun x => x = Sum.inl Y), pmfProb_eq_pmfExp]
    simp only [inr, reduceCtorEq, ↓reduceIte, pmfExp_const]

lemma updatePostRoutePMF_pointwise [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (op : Bool)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} (hsumm : ChildUpdFiniteCost childUpd)
    (T : Finset C) (X : Assignment V Q) :
    UpdatePostRoutePointwiseSpec Φ 𝒟 c₀ op childUpd T X := by
  have hpost := updatePostRouteStep_finiteCost_and_prob_inl Φ 𝒟 c₀ op hsumm
  have hb := costBind_fintype_spec (routePMF Φ 𝒟 c₀ T X) (updatePostRouteStep Φ 𝒟 c₀ op childUpd)
    (routePMF_hasFiniteCost Φ 𝒟 c₀ T X) (fun p => (hpost p).1)
  refine ⟨hb.finiteCost, fun Y => ?_, fun Y => hb.prob (fun x => x = Sum.inr Y),
    hb.expQueries, hb.expSteps⟩
  unfold updatePostRoutePMF
  rw [hb.prob (fun x => x = Sum.inl Y)]
  exact Finset.sum_eq_zero fun p _ => by rw [(hpost p).2 Y, mul_zero]

end UpdatePassPointwise

/-! ### 3. Component-Level Averaging Lemmas (Section 6.2, Proof of Lemma 6.2) -/

section UpdatePassComponents

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [DecidableEq C] [LinearOrder C]

omit [DecidableEq C] [LinearOrder C] in
/-- Total mass of `Φ.solMeasure ℰ` equals `1` whenever `0 < Φ.partitionFun ℰ`. -/
lemma sum_solMeasure_eq_one (Φ : CSPFormula V Q C) {ℰ : Finset C}
    (hpos : 0 < Φ.partitionFun ℰ) :
    ∑ X : Assignment V Q, Φ.solMeasure ℰ X = 1 := by
  have h := pmf_toReal_tsum (solMeasurePMF Φ ℰ hpos)
  rw [tsum_fintype] at h
  simpa only [solMeasurePMF_toReal] using h

private structure PrefixKernelListSpec (Φ : CSPFormula V Q C)
    (L : List (Assignment V Q → CostedPMF (Assignment V Q)))
    (𝒞_in 𝒞_out : Finset C) (len : ℕ) (Q_upd T_upd : ℝ) : Prop where
  transport : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure 𝒞_in X * pmfProb (seqKernel L X) (fun s => s.val = Y) =
      Φ.solMeasure 𝒞_out Y
  finiteCost : ∀ X : Assignment V Q, HasFiniteCost (seqKernel L X)
  expQueries_le :
    ∑ X : Assignment V Q, Φ.solMeasure 𝒞_in X * pmfExpQueries (seqKernel L X) ≤
      (len : ℝ) * Q_upd
  expSteps_le :
    ∑ X : Assignment V Q, Φ.solMeasure 𝒞_in X * pmfExpSteps (seqKernel L X) ≤
      (len : ℝ) * T_upd

private lemma insList_transport (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd) :
    let L := nbrTwoList Φ 𝒟 c₀ T
    let insList := (List.finRange L.length).map fun i =>
      childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (L[i.1]'i.2) true
    PrefixKernelListSpec Φ insList (nbrTwoBase Φ 𝒟 T) (𝒟.erase c₀) L.length Q_upd T_upd := by
  intro L insList
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hlen : insList.length = L.length := by
    simp only [insList, List.length_map, List.length_finRange]
  have hpref_len : nbrTwoPrefix Φ 𝒟 c₀ T L.length = 𝒟.erase c₀ :=
    nbrTwoPrefix_length Φ hc₀T hT_sub
  let laws : Fin (insList.length + 1) → PMF (Assignment V Q) := fun j =>
    solMeasurePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T j.1)
      (hpos_D _ ((nbrTwoPrefix_subset Φ hc₀T hT_sub j.1).trans (Finset.erase_subset _ _)))
  have htr := seqKernel_transport insList laws (fun _ => Q_upd) (fun _ => T_upd) fun i => by
    have hi_lt : i.1 < L.length := hlen ▸ i.2
    have hget : insList[i.1]'i.2 =
        childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (L[i.1]'hi_lt) true := by
      simp only [insList, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hsub := (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
    have hlt := nbrTwoPrefix_card_lt Φ hc₀T hT_sub (i.1 + 1)
    have hmem := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T ⟨i.1, hi_lt⟩
    refine ⟨fun Y => ?_, fun X => by rw [hget]; exact hsumm _ _ true X, ?_, ?_⟩
    · simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc, Fin.val_succ]
      rw [← nbrTwoPrefix_erase_getElem Φ 𝒟 c₀ T ⟨i.1, hi_lt⟩]
      exact hchild.insert_transport _ hsub hlt _ hmem Y
    · simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc]
      rw [← nbrTwoPrefix_erase_getElem Φ 𝒟 c₀ T ⟨i.1, hi_lt⟩]
      exact hchild.insert_queries_le _ hsub hlt _ hmem
    · simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc]
      rw [← nbrTwoPrefix_erase_getElem Φ 𝒟 c₀ T ⟨i.1, hi_lt⟩]
      exact hchild.insert_steps_le _ hsub hlt _ hmem
  refine ⟨fun Y => ?_, htr.finiteCost, ?_, ?_⟩
  · simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, Fin.val_last, hlen, nbrTwoPrefix_zero,
      hpref_len] using htr.transport Y
  · simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, hlen, nbrTwoPrefix_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using htr.expQueries_le
  · simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, hlen, nbrTwoPrefix_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using htr.expSteps_le

private lemma remList_transport (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd) :
    let L := nbrTwoList Φ 𝒟 c₀ T
    let remList := (List.finRange L.length).reverse.map fun i =>
      childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (L[i.1]'i.2) false
    PrefixKernelListSpec Φ remList (𝒟.erase c₀) (nbrTwoBase Φ 𝒟 T) L.length Q_upd T_upd := by
  intro L remList
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hlen : remList.length = L.length := by
    simp only [remList, List.length_map, List.length_reverse, List.length_finRange]
  have hpref_len : nbrTwoPrefix Φ 𝒟 c₀ T L.length = 𝒟.erase c₀ :=
    nbrTwoPrefix_length Φ hc₀T hT_sub
  let laws : Fin (remList.length + 1) → PMF (Assignment V Q) := fun j =>
    solMeasurePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (remList.length - j.1))
      (hpos_D _ ((nbrTwoPrefix_subset Φ hc₀T hT_sub _).trans (Finset.erase_subset _ _)))
  have htr := seqKernel_transport remList laws (fun _ => Q_upd) (fun _ => T_upd) fun i => by
    have hi_lt : i.1 < L.length := hlen ▸ i.2
    have hidx : L.length - 1 - i.1 < L.length := by omega
    have hget : remList[i.1]'i.2 =
        childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (L.length - 1 - i.1 + 1))
          (L[L.length - 1 - i.1]'hidx) false := by
      simp only [remList, List.getElem_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange, Fin.val_cast]
    have hsub :=
      (nbrTwoPrefix_subset Φ hc₀T hT_sub (L.length - 1 - i.1 + 1)).trans (Finset.erase_subset _ _)
    have hlt := nbrTwoPrefix_card_lt Φ hc₀T hT_sub (L.length - 1 - i.1 + 1)
    have hmem := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T ⟨L.length - 1 - i.1, hidx⟩
    have hc1 : remList.length - i.castSucc.1 = L.length - 1 - i.1 + 1 := by
      simp only [Fin.val_castSucc, hlen]; omega
    have hc2 : remList.length - i.succ.1 = L.length - 1 - i.1 := by
      simp only [Fin.val_succ, hlen]; omega
    refine ⟨fun Y => ?_, fun X => by rw [hget]; exact hsumm _ _ false X, ?_, ?_⟩
    · simp only [hget, laws, solMeasurePMF_toReal, hc1, hc2]
      rw [← nbrTwoPrefix_erase_getElem Φ 𝒟 c₀ T ⟨L.length - 1 - i.1, hidx⟩]
      exact hchild.remove_transport _ hsub hlt _ hmem Y
    · simp only [hget, laws, solMeasurePMF_toReal, hc1]
      exact hchild.remove_queries_le _ hsub hlt _ hmem
    · simp only [hget, laws, solMeasurePMF_toReal, hc1]
      exact hchild.remove_steps_le _ hsub hlt _ hmem
  refine ⟨fun Y => ?_, htr.finiteCost, ?_, ?_⟩
  · simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self,
      hlen, nbrTwoPrefix_zero, hpref_len] using htr.transport Y
  · simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, Nat.sub_zero, hlen, hpref_len,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using htr.expQueries_le
  · simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, Nat.sub_zero, hlen, hpref_len,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using htr.expSteps_le

/-- Numerical one-pass averaging bounds under **Condition 1.1** (`cond:sym-counting-LLL`,
Section 6.2, proof of **Lemma 6.2** using **Lemma 6.3** tree-weight estimates). -/
structure OnePassNumericBounds [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ) : Prop where
  /-- Weighted tree-size sum scaled by `(D + 1)^2` is at most `1 / 6`. -/
  cardWeight_mul_gamma_le :
    (∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * ((D : ℝ) + 1) ^ 2 ≤ 1 / 6
  /-- Marginal violation plus weighted tree-size sum scaled by `(D + 1)^2` is at most `1`. -/
  r_add_cardWeight_mul_gamma_le :
    (Φ.marginalViolProb 𝒟 c₀ +
      ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * ((D : ℝ) + 1) ^ 2 ≤ 1
  /-- Expected `Route` oracle query bound `≤ 1` (**Lemma 6.4**). -/
  route_queries_avg_le :
    ((D : ℝ) ^ 2 + 1) * (Φ.marginalViolProb 𝒟 c₀ +
      ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) ≤ 1

lemma onePass_numeric_bounds [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟) :
    OnePassNumericBounds Φ 𝒟 c₀ D k := by
  set r : ℝ := Φ.marginalViolProb 𝒟 c₀ with hr_def
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨hpΓ, _, hH_lt, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  rw [← hΓ_def] at hpΓ
  rw [← hH_def] at hH_lt
  have hmb := Φ.marginalViolProb_bounds hLLL hc₀
  have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL.violProb_le c₀ hc₀])
  have hcard_le : ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T ≤ (7 / 5) * p * H :=
    (Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left
      (treeWeight_le_pow Φ hLLL hD hT).2.2 (Nat.cast_nonneg _)).trans
      (sum_card_mul_pow_le Φ hLLL hD)
  have hpΓH : p * Γ * H ≤ (1 / 10.87) * (9 / 8) := by
    have := mul_le_mul_of_nonneg_left hH_lt.le
      (mul_nonneg hLLL.p_nonneg (sq_nonneg ((D : ℝ) + 1)))
    nlinarith
  have h1 : (∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg ((D : ℝ) + 1))
    linarith [show (7 / 5) * p * H * Γ = (7 / 5) * (p * Γ * H) by ring]
  have h2 : (r + ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr_le (sq_nonneg ((D : ℝ) + 1))
    linarith
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hsum_nn : 0 ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T :=
    Finset.sum_nonneg fun T hT => mul_nonneg (Nat.cast_nonneg _) (treeWeight_le_pow Φ hLLL hD hT).1
  exact ⟨h1, h2, by nlinarith [hmb.1, show (D : ℝ) ^ 2 + 1 ≤ Γ by rw [hΓ_def]; nlinarith]⟩

private lemma plan_steps_avg_le [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} (c₀ : C) {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k) (P : Finset C → Prop) [DecidablePred P] (b : Bool) :
    ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
      (((prepareUpdate Φ 𝒟 c₀ T b).steps +
        (Φ.vblSet (T ∪ freeOne Φ 𝒟 c₀ T)).card : ℕ) : ℝ) ≤
      ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
  by_cases hc : c₀ ∈ 𝒟
  · have hm := (onePass_numeric_bounds (k := k) Φ hLLL hD hc).cardWeight_mul_gamma_le
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hD2 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
    refine le_trans (b := (8 + 2 * (k : ℝ)) *
      ((∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) *
        ((D : ℝ) + 1) ^ 2)) ?_ ?_
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun T hT _ => ?_)
      · intro T hT
        have ht := (Finset.mem_filter.mp hT).1
        have h := prepareUpdate_steps_le Φ hLLL.depDeg_le hk ht b
        refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h)
          (treeWeight_le_pow Φ hLLL hD ht).1).trans_eq ?_
        push_cast
        ring
      · have := (treeWeight_le_pow Φ hLLL hD hT).1
        positivity
    · nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · have he : Φ.twoTrees 𝒟 c₀ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T h
      obtain ⟨hs, ht, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp h
      exact hc (hs ht)
    rw [he, Finset.filter_empty, Finset.sum_empty]
    positivity

/-- Pointwise finite cost, return-vanishing, and `μ_{𝒟 \ {c₀}}`-averaged transport and cost
bounds for `updateTreeBranchPMF` (**Algorithm 4**, Lines 8–15, Section 6.2). -/
structure UpdateTreeBranchAvgSpec [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒟 T : Finset C) (c₀ : C) (op : Bool)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ) : Prop where
  /-- Finite expected oracle queries and time steps from every assignment `X`. -/
  finiteCost : ∀ X : Assignment V Q, HasFiniteCost (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)
  /-- Zero returning (`Sum.inl`) probability from every assignment `X`. -/
  prob_inl : ∀ X Y : Assignment V Q,
    pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.val = Sum.inl Y) = 0
  /-- Exact `μ_{𝒟 \ {c₀}}`-averaged pushforward into `treeCondMeasure` followed by
  `updatePostRoutePMF`. -/
  prob_inr_avg : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.val = Sum.inr Y) =
      ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T X *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.val = Sum.inr Y)
  /-- Average expected oracle queries bounded by removal recursion + local draw + post-`Route`. -/
  expQueries_avg_le :
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) ≤
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * Q_upd + localCondDrawExpQueries Φ 𝒟 c₀ T +
        ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T X *
          pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)
  /-- Average expected time steps bounded by removal recursion + local draw + post-`Route`. -/
  expSteps_avg_le :
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) ≤
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * T_upd +
        (prepareUpdate Φ 𝒟 c₀ T false).steps + localCondDrawExpSteps Φ 𝒟 c₀ T +
        ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T X *
          pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)

lemma updateTreeBranchPMF_avg [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C} (op : Bool)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hE : (treeEvent Φ 𝒟 c₀ T).Nonempty)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd) :
    UpdateTreeBranchAvgSpec Φ 𝒟 T c₀ op childUpd Q_upd T_upd := by
  let _ : Fintype C := Fintype.ofFinite C
  have hrem := remList_transport Φ hT hpos_D hchild hsumm
  have hloc := localCondDrawPMF_spec Φ hT hpos_D hE
  have hpr := fun X => updatePostRoutePMF_pointwise Φ 𝒟 c₀ op hsumm T X
  let remList := (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
    childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) false
  have hin := fun X₁ => costBind_fintype_spec (localCondDrawPMF Φ 𝒟 c₀ T X₁)
    (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T) (hloc.finiteCost X₁) (fun X₂ => (hpr X₂).finiteCost)
  have hout := fun X => costBind_fintype_spec (seqKernel remList X)
    (fun X₁ => costBind (localCondDrawPMF Φ 𝒟 c₀ T X₁) (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T))
    (hrem.finiteCost X) (fun X₁ => (hin X₁).finiteCost)
  have hbase1 := sum_solMeasure_eq_one Φ (hpos_D (nbrTwoBase Φ 𝒟 T) Finset.sdiff_subset)
  have hmass := sum_solMeasure_eq_one Φ (hpos_D (𝒟.erase c₀) (Finset.erase_subset _ _))
  have hp1 := sum_swap_push (Φ.solMeasure (𝒟.erase c₀))
    (fun X X₁ => pmfProb (seqKernel remList X) (fun s => s.val = X₁)) _ hrem.transport
  have hp2 := sum_swap_push (Φ.solMeasure (nbrTwoBase Φ 𝒟 T))
    (fun X₁ X₂ => pmfProb (localCondDrawPMF Φ 𝒟 c₀ T X₁) (fun s => s.val = X₂)) _ hloc.transport
  let dt := (prepareUpdate Φ 𝒟 c₀ T false).steps
  have hdef : ∀ X, updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X =
      addCost 0 dt (costBind (seqKernel remList X) fun X₁ =>
        costBind (localCondDrawPMF Φ 𝒟 c₀ T X₁) (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T)) := by
    intro X
    simp only [updateTreeBranchPMF, prepareUpdate_vars Φ hT, Bool.false_eq_true, ↓reduceIte]
    simp only [prepareUpdate, findBoundary_val Φ hT, buildChildren_val, ← List.map_reverse,
      List.map_map, Function.comp_def, remList, localCondDrawPMF, localCondTrial, dt]
  refine ⟨fun X => (hdef X).symm ▸ addCost_hasFiniteCost 0 dt (hout X).finiteCost,
    fun X Y => ?_, fun Y => ?_, ?_, ?_⟩
  · rw [hdef X, pmfProb_addCost (P := fun x => x = Sum.inl Y),
      (hout X).prob (fun x => x = Sum.inl Y)]
    exact Finset.sum_eq_zero fun X₁ _ => by
      rw [(hin X₁).prob (fun x => x = Sum.inl Y),
        Finset.sum_eq_zero fun X₂ _ => by rw [(hpr X₂).prob_inl Y, mul_zero], mul_zero]
  · simp_rw [hdef, pmfProb_addCost (P := fun x => x = Sum.inr Y),
      (hout _).prob (fun x => x = Sum.inr Y), (hin _).prob (fun x => x = Sum.inr Y)]
    rw [hp1, hp2]
  · simp_rw [hdef, fun X => pmfExpQueries_addCost 0 dt (hout X).finiteCost, Nat.cast_zero,
      zero_add, (hout _).expQueries, (hin _).expQueries, hloc.expQueries]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hp1 (fun _ => localCondDrawExpQueries Φ 𝒟 c₀ T), hp1, hp2, ← Finset.sum_mul, hbase1,
      one_mul]
    linarith [hrem.expQueries_le]
  · simp_rw [hdef, fun X => pmfExpSteps_addCost 0 dt (hout X).finiteCost,
      (hout _).expSteps, (hin _).expSteps, hloc.expSteps]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hmass, one_mul, hp1 (fun _ => localCondDrawExpSteps Φ 𝒟 c₀ T),
      hp1, hp2, ← Finset.sum_mul, hbase1, one_mul]
    linarith [hrem.expSteps_le]

/-- Filtered tree-weight-averaged pushforward and expected query/step bounds for
`updateRedrawPMF` (**Algorithm 4**, Lines 14–15, Section 6.2). -/
structure RedrawFilterAvgSpec [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ)
    (P : Finset C → Prop) [DecidablePred P] : Prop where
  /-- Exact pushforward of the `P`-filtered tree-conditioned mixture to `μ_{𝒟 \ {c₀}}`. -/
  prob_inr_avg : ∀ Y : Assignment V Q,
    ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfProb (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) (fun s => s.val = Sum.inr Y)) =
      (∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T') * Φ.solMeasure (𝒟.erase c₀) Y
  /-- Expected oracle queries bounded by the weighted recursive insertion budget. -/
  expQueries_avg_le :
    ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpQueries (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) ≤
      ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * treeWeight Φ 𝒟 c₀ T' * Q_upd
  /-- Expected time steps bounded by `(k + 1) (D + 1)^2` plus weighted recursive insertions. -/
  expSteps_avg_le :
    ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) ≤
      ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P,
          ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * treeWeight Φ 𝒟 c₀ T' * T_upd

private structure RedrawSingleAvgSpec [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒟 T' : Finset C) (c₀ : C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ) : Prop where
  prob_inr : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
      pmfProb (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) (fun s => s.val = Sum.inr Y) =
    Φ.solMeasure (𝒟.erase c₀) Y
  expQueries_le :
    ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
      pmfExpQueries (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) ≤
    ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * Q_upd
  expSteps_le :
    ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
      pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) ≤
    (((prepareUpdate Φ 𝒟 c₀ T' true).steps +
      (Φ.vblSet (T' ∪ freeOne Φ 𝒟 c₀ T')).card : ℕ) : ℝ) +
      ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * T_upd

private lemma updateRedrawPMF_single_avg [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) {𝒟 T' : Finset C} {c₀ : C}
    (hT' : T' ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hw : treeWeight Φ 𝒟 c₀ T' ≠ 0)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd) :
    RedrawSingleAvgSpec Φ 𝒟 T' c₀ childUpd Q_upd T_upd := by
  have hred := localUnifRedrawPMF_spec Φ hT' hpos_D
    (treeEvent_nonempty_of_treeWeight_ne_zero Φ hw)
  have hins := insList_transport Φ hT' hpos_D hchild hsumm
  have hsum1 : ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X = 1 := by
    have h := sum_treeCondMeasure Φ hT' hpos_D
    rw [← Finset.mul_sum] at h
    exact mul_left_cancel₀ hw (h.trans (mul_one _).symm)
  have hb := fun X => costBind_fintype_spec (localUnifRedrawPMF Φ 𝒟 c₀ T' X)
    (fun X₁ => costMap 0 (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q)
      (seqKernel _ X₁))
    (hred.finiteCost X)
    (fun X₁ => costMap_hasFiniteCost 0
      (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q) (hins.finiteCost X₁))
  have hpush := sum_swap_push (treeCondMeasure Φ 𝒟 c₀ T')
    (fun X X₁ => pmfProb (localUnifRedrawPMF Φ 𝒟 c₀ T' X) (fun s => s.val = X₁)) _ hred.transport
  let dt := (prepareUpdate Φ 𝒟 c₀ T' true).steps
  have hdef : ∀ X, updateRedrawPMF Φ 𝒟 c₀ childUpd T' X =
      addCost 0 dt (costBind (localUnifRedrawPMF Φ 𝒟 c₀ T' X) fun X₁ =>
        costMap 0 Sum.inr (seqKernel ((List.finRange (nbrTwoList Φ 𝒟 c₀ T').length).map fun i =>
          childUpd (nbrTwoPrefix Φ 𝒟 c₀ T' (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T')[i.1]'i.2) true) X₁)) := by
    intro X
    simp only [updateRedrawPMF, prepareUpdate_vars Φ hT', ↓reduceIte]
    simp only [prepareUpdate, buildChildren_val, List.map_map, Function.comp_def,
      localUnifRedrawPMF, dt]
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · simp_rw [hdef, pmfProb_addCost (P := fun x => x = Sum.inr Y),
      (hb _).prob (fun x => x = Sum.inr Y),
      pmfProb_costMap (P := fun x => x = Sum.inr Y), Sum.inr.injEq]
    rw [hpush]
    exact hins.transport Y
  · simp_rw [hdef, fun X => pmfExpQueries_addCost 0 dt (hb X).finiteCost, Nat.cast_zero,
      (hb _).expQueries, hred.expQueries, zero_add,
      fun X₁ => (costMap_queries 0 (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q)
        (hins.finiteCost X₁).summable_queries).2]
    rw [hpush]
    exact hins.expQueries_le
  · simp_rw [hdef, fun X => pmfExpSteps_addCost 0 dt (hb X).finiteCost,
      (hb _).expSteps, hred.expSteps,
      fun X₁ => (costMap_steps 0 (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q)
        (hins.finiteCost X₁).summable_steps).2,
      Nat.cast_zero, add_zero, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hpush]
    rw [Nat.cast_add]
    linarith [hins.expSteps_le]

private lemma redraw_filter_steps_avg_le [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hsingle : ∀ T' ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T' ≠ 0 →
      RedrawSingleAvgSpec Φ 𝒟 T' c₀ childUpd Q_upd T_upd)
    (P : Finset C → Prop) [DecidablePred P] :
    ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) ≤
      ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P,
          ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * treeWeight Φ 𝒟 c₀ T' * T_upd := by
  have hp := plan_steps_avg_le Φ c₀ hLLL hD hk P true
  refine le_trans ?_ (add_le_add_left hp _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
  · simp [hw]
  have ht := (Finset.mem_filter.mp hT).1
  exact (mul_le_mul_of_nonneg_left (hsingle T ht hw).expSteps_le
    (treeWeight_le_pow Φ hLLL hD ht).1).trans_eq (by ring)

lemma redraw_filter_avg [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd)
    (P : Finset C → Prop) [DecidablePred P] :
    RedrawFilterAvgSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd P := by
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hsingle : ∀ T' ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T' ≠ 0 →
      RedrawSingleAvgSpec Φ 𝒟 T' c₀ childUpd Q_upd T_upd := fun _ hT' hw =>
    updateRedrawPMF_single_avg Φ hT' hpos_D hw hchild hsumm
  refine ⟨fun Y => ?_, ?_, redraw_filter_steps_avg_le Φ hLLL hD hk hsingle P⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T' hT' => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T' = 0
    · simp only [hw, zero_mul]
    · rw [(hsingle T' (Finset.mem_filter.mp hT').1 hw).prob_inr Y]
  · refine Finset.sum_le_sum fun T' hT' => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T' = 0
    · simp only [hw, zero_mul, mul_zero, le_refl]
    · have hT'm := (Finset.mem_filter.mp hT').1
      have := mul_le_mul_of_nonneg_left (hsingle T' hT'm hw).expQueries_le
        (treeWeight_le_pow Φ hLLL hD hT'm).1
      linarith

/-- Filtered `μ_{𝒟 \ {c₀}}`-averaged transport and expected query/step bounds for
`updateTreeBranchPMF` (**Algorithm 4**, Lines 8–15, Section 6.2). -/
structure TreeBranchFilterAvgSpec [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ) (op : Bool)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ)
    (P : Finset C → Prop) [DecidablePred P] : Prop where
  /-- Exact `μ_{𝒟 \ {c₀}}`-averaged pushforward of the `P`-filtered tree-branch sum into
  post-`Route` weighted by `treeWeight * treeCondMeasure`. -/
  prob_inr_avg : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)
          (fun s => s.val = Sum.inr Y)) =
      ∑ X : Assignment V Q, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) *
          pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.val = Sum.inr Y)
  /-- Average expected oracle queries bounded by recursive removals + `3` + post-`Route`. -/
  expQueries_avg_le :
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd) + 3 +
      ∑ X : Assignment V Q, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) *
          pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)
  /-- Average expected time steps bounded by recursive removals + `2(k + 1)(D + 1)^2` +
  post-`Route`. -/
  expSteps_avg_le :
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd) +
        2 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) +
      ∑ X : Assignment V Q, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) *
          pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)

private lemma filter_treeWeight_mul_localCondDraw_queries_le [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (P : Finset C → Prop) [DecidablePred P] :
    ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
      (if (treeEvent Φ 𝒟 c₀ T).Nonempty then localCondDrawExpQueries Φ 𝒟 c₀ T else 0) ≤ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
    mul_nonneg (treeWeight_le_pow Φ hLLL hD hT).1 (by
      split_ifs
      · exact localCondDrawExpQueries_nonneg Φ 𝒟 c₀ T
      · exact le_rfl)).trans
    (sum_treeWeight_mul_localCondDraw_queries Φ hLLL hD)

private lemma treeBranch_filter_queries_avg_le [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D : ℕ} (op : Bool)
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd)
    (P : Finset C → Prop) [DecidablePred P] :
    ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
          pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd) + 3 +
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
          pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
  have hq_loc := filter_treeWeight_mul_localCondDraw_queries_le Φ hLLL hD (c₀ := c₀) P
  have hle : ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
          pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd +
          treeWeight Φ 𝒟 c₀ T * (if (treeEvent Φ 𝒟 c₀ T).Nonempty then
            localCondDrawExpQueries Φ 𝒟 c₀ T else 0) +
          treeWeight Φ 𝒟 c₀ T * ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
            pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
    refine Finset.sum_le_sum fun T hT => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
    · simp only [hw, zero_mul, mul_zero, add_zero, le_refl]
    · have hTm := (Finset.mem_filter.mp hT).1
      have hE := treeEvent_nonempty_of_treeWeight_ne_zero Φ hw
      exact (mul_le_mul_of_nonneg_left
        (updateTreeBranchPMF_avg Φ op hTm hpos_D hE hchild hsumm).expQueries_avg_le
        (treeWeight_le_pow Φ hLLL hD hTm).1).trans_eq (by rw [ite_eq_left hE]; ring)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  linarith

private lemma treeBranch_filter_steps_avg_le [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ} (op : Bool)
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd)
    (P : Finset C → Prop) [DecidablePred P] :
    ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
          pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd) +
        2 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) +
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
          pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
  have hq_loc := filter_treeWeight_mul_localCondDraw_queries_le Φ hLLL hD (c₀ := c₀) P
  have hle : ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
          pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd +
          (2 * (k : ℝ) + 1) * (treeWeight Φ 𝒟 c₀ T * (if (treeEvent Φ 𝒟 c₀ T).Nonempty then
            localCondDrawExpQueries Φ 𝒟 c₀ T else 0)) +
          treeWeight Φ 𝒟 c₀ T * (((prepareUpdate Φ 𝒟 c₀ T false).steps +
            (Φ.vblSet (T ∪ freeOne Φ 𝒟 c₀ T)).card : ℕ) : ℝ) +
          treeWeight Φ 𝒟 c₀ T * ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
            pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
    refine Finset.sum_le_sum fun T hT => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
    · simp only [hw, zero_mul, mul_zero, add_zero, le_refl]
    · have hTm := (Finset.mem_filter.mp hT).1
      have hE := treeEvent_nonempty_of_treeWeight_ne_zero Φ hw
      have h1 : ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
            pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) ≤
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * T_upd +
            (2 * (k : ℝ) + 1) * localCondDrawExpQueries Φ 𝒟 c₀ T +
            (((prepareUpdate Φ 𝒟 c₀ T false).steps +
              (Φ.vblSet (T ∪ freeOne Φ 𝒟 c₀ T)).card : ℕ) : ℝ) +
            ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
              pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) :=
        (updateTreeBranchPMF_avg Φ op hTm hpos_D hE hchild hsumm).expSteps_avg_le.trans
          (by
            have hsub := ((Φ.mem_twoTrees_iff _ _ _).mp hTm).1
            rw [Nat.cast_add]
            linarith [localCondDrawExpSteps_le (c₀ := c₀) Φ hsub hk,
              Nat.cast_nonneg (α := ℝ) (Φ.vblSet (T ∪ freeOne Φ 𝒟 c₀ T)).card])
      exact (mul_le_mul_of_nonneg_left h1
        (treeWeight_le_pow Φ hLLL hD hTm).1).trans_eq (by rw [ite_eq_left hE]; ring)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hle
  have hp := plan_steps_avg_le Φ c₀ hLLL hD hk P false
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD2 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hq2 := mul_le_mul_of_nonneg_left hq_loc (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)
  have h4k : (2 * (k : ℝ) + 1) * 2 + 1 ≤ ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

lemma treeBranch_filter_avg [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ} (op : Bool)
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdFiniteCost childUpd)
    (P : Finset C → Prop) [DecidablePred P] :
    TreeBranchFilterAvgSpec Φ 𝒟 c₀ D k op childUpd Q_upd T_upd P := by
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hswap : ∀ f : Finset C → Assignment V Q → ℝ,
      ∑ X, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * f T X) =
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        ∑ X, Φ.solMeasure (𝒟.erase c₀) X * f T X := fun f => by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hrew_nu : ∀ f : Finset C → Assignment V Q → ℝ,
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T X * f T X) =
      ∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) * f T X := fun f => by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · rw [hswap, ← hrew_nu]
    refine Finset.sum_congr rfl fun T hT => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
    · simp only [hw, zero_mul]
    · rw [(updateTreeBranchPMF_avg Φ op (Finset.mem_filter.mp hT).1 hpos_D
        (treeEvent_nonempty_of_treeWeight_ne_zero Φ hw) hchild hsumm).prob_inr_avg Y]
  · rw [hswap, ← hrew_nu]
    exact treeBranch_filter_queries_avg_le Φ op hLLL hD hpos_D hchild hsumm P
  · rw [hswap, ← hrew_nu]
    exact treeBranch_filter_steps_avg_le Φ op hLLL hD hk hpos_D hchild hsumm P

end UpdatePassComponents

end Papers.arxiv_2608_08616
