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

public import Papers.arxiv_2608_08616.IndexedChoice
public import Papers.arxiv_2608_08616.SamplingPropose

import Mathlib.Data.List.Forall2

/-!
# Fair-bit implementation of Algorithm 5

The coordinate draws are replaced inside the local experiment, the completion
of the lazy search and all recursive checks. The bound is uniform over starting
families, including the ones chosen adaptively by the reciprocal walk.
-/

public section

namespace Papers.arxiv_2608_08616

namespace TimeRefinement

variable {α β C : Type*} {F : ℕ}

/-- A shared decision (in particular, an unbiased bit) followed by the respective
continuations. -/
lemma mix (p : PMF α) {f g : α → CostedPMF β}
    (h : ∀ x, TimeRefinement F (f x) (g x)) :
    TimeRefinement F (p.bind f) (p.bind g) := by
  constructor
  · intro w
    rw [costExp, costExp, tsum_bind_mul, tsum_bind_mul]
    exact tsum_congr fun x => congrArg (p x * ·) ((h x).law w)
  · intro a b w
    rw [weightedWork, weightedWork, tsum_bind_mul, tsum_bind_mul]
    exact tsum_le_tsum fun x => mul_le_mul' le_rfl ((h x).work _ _ _)

lemma reciprocal {μ ν : CostedPMF Bool} (h : TimeRefinement F μ ν) (hF : 1 ≤ F) :
    TimeRefinement F (reciprocalTestCosted μ) (reciprocalTestCosted ν) := by
  have coin : TimeRefinement F (coinLoop μ) (coinLoop ν) := by
    rw [coinLoop, coinLoop]
    exact loop (fun _ => h.bind fun _ => .refl hF _) _ _
  have walk (s : ℕ × ℕ) : TimeRefinement F (walkStep μ s) (walkStep ν s) := by
    rcases s with ⟨_ | i, j⟩
    · exact .refl hF _
    rw [walkStep, walkStep]
    refine charge (coin.bind fun b => ?_) hF _ _
    cases b with
    | false => exact .pure _ _
    | true =>
      simp only [↓reduceIte]
      exact coin.bind fun _ => .refl hF _
  rw [reciprocalTestCosted, reciprocalTestCosted]
  refine (refl hF fairBit).bind fun b => ?_
  cases b with
  | true => exact .pure _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine coin.bind fun c => ?_
    cases c with
    | false => exact loop walk _ _
    | true =>
      simp only [↓reduceIte]
      refine (refl hF fairBit).bind fun d => ?_
      cases d with
      | true => exact .pure _ _
      | false => exact loop walk _ _

lemma shortCircuit {L R : List (CostedPMF Bool)}
    (h : List.Forall₂ (TimeRefinement F) L R) :
    TimeRefinement F (shortCircuitPassPMF L) (shortCircuitPassPMF R) := by
  induction h with
  | nil => exact .pure _ _
  | cons hh _ ih =>
    rw [shortCircuitPassPMF, shortCircuitPassPMF]
    refine hh.bind fun b => ?_
    cases b with
    | false => exact ih
    | true => exact .pure _ _

lemma listMap (L : List α) {f g : α → CostedPMF β}
    (h : ∀ x, TimeRefinement F (f x) (g x)) :
    List.Forall₂ (TimeRefinement F) (L.map f) (L.map g) := by
  induction L with
  | nil => exact .nil
  | cons x _ ih => exact .cons (h x) ih

lemma twoProp {μ ν : CostedPMF (Option (Finset C))}
    (h : TimeRefinement F μ ν) (hF : 1 ≤ F) :
    TimeRefinement F (twoPropCheckPMF μ) (twoPropCheckPMF ν) := by
  rw [twoPropCheckPMF, twoPropCheckPMF]
  refine h.bind fun z => ?_
  cases z with
  | none => exact .pure _ _
  | some _ => exact h.map hF _ _

end TimeRefinement

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] {q : ℕ}

/-- A single scope, including the constraint evaluation. -/
lemma drawChecked_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (c : C) (X : Assignment V Q) :
    TimeRefinement (indexFactor q) (drawChecked Φ c X) (drawChecked Φ c X drawVarsBits) := by
  rw [drawChecked, drawChecked]
  exact (drawVarsBits_spec _ _ (fun v _ => hq v)).bind fun _ => .refl (one_le_indexFactor _) _

/-- Replacing the variable draws inside the unbounded local experiment. -/
lemma localExpPMF_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (c : C) :
    TimeRefinement (indexFactor q) (localExpPMF Φ c) (localExpPMF Φ c drawVarsBits) := by
  rw [localExpPMF, localExpPMF, localExpTrial, localExpTrial]
  exact ((drawChecked_bits hq _ _ _).bind fun _ =>
    .refl (one_le_indexFactor q) _).reject (one_le_indexFactor q) _

variable [DecidableEq C] [LinearOrder C]

lemma initialPropPMF_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    TimeRefinement (indexFactor q) (initialPropPMF Φ 𝒞 c₀)
      (initialPropPMF Φ 𝒞 c₀ drawVarsBits) := by
  have hF := one_le_indexFactor q
  have finish (T R : Finset C) (s : TreeFrontier C) (X : Assignment V Q) :
      TimeRefinement (indexFactor q) (finishTree Φ T R s X)
        (finishTree Φ T R s X drawVarsBits) := by
    rw [finishTree, finishTree]
    exact ((drawVarsBits_spec _ _ (fun v _ => hq v)).bind fun _ => .refl hF _).charge hF _ _
  have grow (n : ℕ) (T R : Finset C) (s : TreeFrontier C) (X : Assignment V Q) :
      TimeRefinement (indexFactor q)
        (growTree Φ 𝒞 (localExpPMF Φ) drawVars n T R s X)
        (growTree Φ 𝒞 (fun c => localExpPMF Φ c drawVarsBits) drawVarsBits n T R s X) := by
    induction n generalizing T R s X with
    | zero => exact finish _ _ _ _
    | succ n ih =>
      rw [growTree, growTree]
      by_cases hs : s.queue.Nonempty
      · simp only [dite_eq_left hs]
        refine (localExpPMF_bits hq _ _).bind fun z => ?_
        split_ifs <;> exact (ih _ _ _ _).charge hF _ _
      · simp only [dite_eq_right hs]
        exact finish _ _ _ _
  rw [initialPropPMF, initialPropPMF, lazyTreePMF, lazyTreePMF]
  refine (localExpPMF_bits hq _ _).bind fun z => ?_
  split
  · exact (grow _ _ _ _ _).charge hF _ _
  · exact .refl hF _

omit [DecidableEq C] in
private lemma plan_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (T : Finset C) (A : ProposalPlan C)
    {f g : Finset C × C → CostedPMF (Option (Finset C))}
    (hc : ∀ e, TimeRefinement (indexFactor q) (f e) (g e)) :
    TimeRefinement (indexFactor q) (runProposalPlan Φ T A f)
      (runProposalPlan Φ T A g drawVarsBits) := by
  have hF := one_le_indexFactor q
  have sat (c : C) : TimeRefinement (indexFactor q) (localSatCheckPMF Φ c)
      (localSatCheckPMF Φ c drawVarsBits) := (localExpPMF_bits hq Φ c).map hF _ _
  have half (c : C) : TimeRefinement (indexFactor q) (halfLocalSatPMF Φ c)
      (halfLocalSatPMF Φ c drawVarsBits) := by
    rw [halfLocalSatPMF, halfLocalSatPMF]
    refine TimeRefinement.charge (.mix _ fun b => ?_) hF _ _
    cases b with
    | true => exact .pure _ _
    | false => exact sat c
  rw [runProposalPlan, runProposalPlan]
  refine TimeRefinement.charge (.bind (.shortCircuit ?_) (fun _ => .refl hF _)) hF _ _
  refine List.rel_append (TimeRefinement.listMap _ fun c => ?_)
    (TimeRefinement.listMap _ fun e => ?_)
  · refine TimeRefinement.map (TimeRefinement.reciprocal (.shortCircuit ?_) hF) hF _ _
    refine List.rel_append (List.rel_append (.cons (half c) .nil)
      (TimeRefinement.listMap _ sat)) (TimeRefinement.listMap _ fun e => ?_)
    exact ((hc e).charge hF _ _).twoProp hF
  · exact ((hc e).charge hF _ _).map hF _ _

/-- Algorithm 5 with fair-bit coordinate draws on every recursive path. -/
theorem proposePMF_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    TimeRefinement (indexFactor q) (proposePMF Φ 𝒞 c₀) (proposePMF Φ 𝒞 c₀ drawVarsBits) := by
  rw [proposePMF, proposePMF]
  split
  · refine (initialPropPMF_bits hq Φ 𝒞 c₀).bind fun o => ?_
    cases o with
    | none => exact .pure _ _
    | some T =>
      refine plan_bits hq _ _ _ fun e => ?_
      split
      · exact proposePMF_bits hq Φ e.1 e.2
      · exact .pure _ _
  · exact .pure _ _
termination_by 𝒞.card

end Papers.arxiv_2608_08616
