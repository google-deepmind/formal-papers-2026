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

public import Papers.arxiv_2608_08616.ExactSampling
public import Papers.arxiv_2608_08616.IndexedChoice

import Papers.arxiv_2608_08616.CountSetup
import Papers.arxiv_2608_08616.FairProposal
import Papers.arxiv_2608_08616.LoopAgreement

/-!
# Algorithm 4 and Theorem 1.4 using only fair random bits

A safe choice in the route can involve as many vertices as the active family.
Coordinates and routing indices are drawn by rejection from binary words. In
particular, the time bound applies to the actual numbers of bits and comparisons
on these paths, including paths taken by a recursive update.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [DecidableEq V] [DecidableEq C] [LinearOrder C] {q : ℕ}

section Route

private lemma trace_entries (Φ : CSPFormula V Q C) (𝒞 S T R : Finset C) (rev : List C)
    (c₀ : C) (hrev : ∀ c ∈ rev, c ≠ c₀ → c ∈ 𝒞) :
    ∀ c ∈ (canonicalTreeLoop Φ 𝒞 S T R rev).revTrace, c ≠ c₀ → c ∈ 𝒞 := by
  induction T, R, rev using canonicalTreeLoop.induct Φ 𝒞 S with
  | case1 T R rev h c hc ih =>
    rw [canonicalTreeLoop, dite_eq_left h, ite_eq_left hc]
    refine ih fun d hd hn => ?_
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ((mem_distTwoCandidates_iff Φ 𝒞 T R _).mp (min'_mem _ h)).1
    · exact hrev d hd hn
  | case2 T R rev h c hc ih =>
    rw [canonicalTreeLoop, dite_eq_left h, ite_eq_right hc]
    refine ih fun d hd hn => ?_
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ((mem_distTwoCandidates_iff Φ 𝒞 T R _).mp (min'_mem _ h)).1
    · exact hrev d hd hn
  | case3 T R rev h =>
    rw [canonicalTreeLoop, dite_eq_right h]
    exact hrev

/-- The safe vertices are members of the current family, even without assumptions on T. -/
lemma safeSet_subset (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (T : Finset C) :
    safeSet Φ 𝒞 c₀ X T ⊆ 𝒞 := by
  have h (L : List C) (hL : ∀ c ∈ L, c ≠ c₀ → c ∈ 𝒞) :
      safeSetOfList Φ 𝒞 c₀ L ⊆ 𝒞 := by
    induction L with
    | nil => simp [safeSetOfList]
    | cons c L ih =>
      have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      rw [safeSetOfList]
      split
      · rename_i hc
        exact insert_subset (hL c List.mem_cons_self hc.1) ht
      · exact ht
  refine h _ fun c hc hn => ?_
  have hm := List.mem_reverse.mp (List.mem_filter.mp hc).1
  exact trace_entries Φ 𝒞 T {c₀} ∅ [c₀] c₀ (by simp) c hm hn

/-- The final draw of Algorithm 7, including the actual lengths of all rejected words. -/
@[expose] noncomputable def routeFromBits (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) (X : Assignment V Q) : CostedPMF (Finset C × Assignment V Q) :=
  let r := routeWork Φ 𝒞 c₀ T X
  if h : r.val.Nonempty then
    have : Nonempty {c // c ∈ r.val} := ⟨⟨h.choose, h.choose_spec⟩⟩
    addCost r.queries r.steps (costMap 0 (fun c => (toggleElem T c.1, X))
      (chooseIndex {c // c ∈ r.val}))
  else
    PMF.pure ⟨(T, X), r.queries, r.steps + 1⟩

lemma routeFromBits_refines (Φ : CSPFormula V Q C) {𝒞 : Finset C} (hm : 𝒞.card ≤ q)
    (c₀ : C) (T : Finset C) (X : Assignment V Q) :
    TimeRefinement (indexFactor q) (routePMF Φ 𝒞 c₀ T X) (routeFromBits Φ 𝒞 c₀ T X) := by
  let r := routeWork Φ 𝒞 c₀ T X
  have hsub : r.val ⊆ 𝒞 := by rw [routeWork_val]; exact safeSet_subset _ _ _ _ _
  have hF := one_le_indexFactor q
  unfold routePMF routeFromBits routeChoice
  dsimp only
  by_cases h : r.val.Nonempty
  · rw [dite_eq_left h, dite_eq_left h]
    let A := {c // c ∈ r.val}
    have : Nonempty A := ⟨⟨h.choose, h.choose_spec⟩⟩
    have ha : Fintype.card A ≤ q := by
      rw [Fintype.card_coe]
      exact (card_le_card hsub).trans hm
    have hi := chooseIndex_refines A (F := indexFactor q) (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.clog_mono_right 2 ha) 1))
    have hh := (hi.map hF 0 (fun c => (toggleElem T c.1, X))).charge hF r.queries r.steps
    simpa only [addCost, costMap, costDraw, PMF.map_comp, Function.comp_def, Nat.add_zero,
      Nat.zero_add, Nat.add_comm 1] using hh
  · rw [dite_eq_right h, dite_eq_right h]
    exact .refl hF _

end Route

lemma TimeRefinement.sequence {α β : Type*} {F : ℕ} (L : List β)
    {f g : β → α → CostedPMF α} (h : ∀ e ∈ L, ∀ x, TimeRefinement F (f e x) (g e x))
    (x : α) :
    TimeRefinement F (seqKernel (L.map f) x) (seqKernel (L.map g) x) := by
  induction L generalizing x with
  | nil => exact .pure _ _
  | cons e L ih =>
    exact (h e List.mem_cons_self x).bind fun y =>
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) y

variable [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

omit [DecidableEq C] [LinearOrder C] in
/-- Rejection on each disjoint scope followed by the free-boundary test. -/
lemma localAttemptOn_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (T B : Finset C) (W : Finset V) (X : Assignment V Q) :
    TimeRefinement (indexFactor q) (localAttemptOn Φ T B W X)
      (localAttemptOn Φ T B W X drawVarsBits) := by
  have hF := one_le_indexFactor q
  have hv (c : C) (Y : Assignment V Q) : TimeRefinement (indexFactor q)
      (drawViolation Φ c Y) (drawViolation Φ c Y drawVarsBits) := by
    rw [drawViolation, drawViolation, violationTrial, violationTrial]
    exact ((drawChecked_bits hq Φ c Y).map hF _ _).reject hF Y
  rw [localAttemptOn, localAttemptOn]
  refine TimeRefinement.bind (.fold _ _ fun c _ => hv c) fun Y => ?_
  exact (drawVarsBits_spec _ _ (fun v _ => hq v)).bind fun _ => .refl hF _

private lemma pass_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} (hm : 𝒞.card ≤ q) (c₀ : C) (op : Bool)
    {K L : Finset C → C → Bool → Assignment V Q → CostedPMF (Assignment V Q)}
    (h : ∀ A d b X, TimeRefinement (indexFactor q) (K A d b X) (L A d b X))
    (X : Assignment V Q) :
    TimeRefinement (indexFactor q) (updatePassPMF Φ 𝒞 c₀ op K X)
      (updatePassPMF Φ 𝒞 c₀ op L X drawVarsBits (routeFromBits Φ)) := by
  have hF := one_le_indexFactor q
  have hpost (op : Bool) (T : Finset C) (Y : Assignment V Q) :
      TimeRefinement (indexFactor q) (updatePostRoutePMF Φ 𝒞 c₀ op K T Y)
        (updatePostRoutePMF Φ 𝒞 c₀ op L T Y drawVarsBits (routeFromBits Φ)) := by
    rw [updatePostRoutePMF, updatePostRoutePMF]
    refine (routeFromBits_refines Φ hm c₀ T Y).bind fun p => ?_
    rw [updatePostRouteStep, updatePostRouteStep]
    split
    · exact .pure _ _
    rw [updateRedrawPMF, updateRedrawPMF]
    refine TimeRefinement.charge (.bind (drawVarsBits_spec _ _ (fun v _ => hq v)) ?_) hF _ _
    intro Y₁
    exact (TimeRefinement.sequence _ (fun e _ => h e.1 e.2 true) Y₁).map hF _ _
  have htree (op : Bool) (T : Finset C) :
      TimeRefinement (indexFactor q) (updateTreeBranchPMF Φ 𝒞 c₀ op K T X)
        (updateTreeBranchPMF Φ 𝒞 c₀ op L T X drawVarsBits (routeFromBits Φ)) := by
    rw [updateTreeBranchPMF, updateTreeBranchPMF]
    refine TimeRefinement.charge (.bind (.sequence _ (fun e _ => h e.1 e.2 false) X) ?_) hF _ _
    intro Y
    exact ((localAttemptOn_bits hq Φ _ _ _ Y).reject hF Y).bind (hpost op T)
  rw [updatePassPMF, updatePassPMF]
  refine (proposePMF_bits hq Φ 𝒞 c₀).bind fun opt => ?_
  cases op with
  | false =>
    cases opt with
    | none => exact .refl hF _
    | some T =>
      rw [updatePassKernel, updatePassKernel]
      split
      · exact .refl hF _
      refine TimeRefinement.mix _ fun heads => .charge ?_ hF _ _
      split
      · exact .pure _ _
      · exact htree false T
  | true =>
    simp only [updatePassKernel]
    refine TimeRefinement.mix _ fun heads => ?_
    split
    · refine TimeRefinement.charge ?_ hF _ _
      split
      · exact .pure _ _
      · exact hpost true _ _
    · refine TimeRefinement.charge ?_ hF _ _
      cases opt with
      | none => exact .pure _ _
      | some T =>
        dsimp only
        split
        · exact htree true T
        · exact .pure _ _

/-- All child calls have smaller families. The comparison is valid before imposing
the local lemma condition, for both operations and every starting assignment. -/
theorem updatePMF_bits (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} (hm : 𝒞.card ≤ q) (c₀ : C) (op : Bool)
    (X : Assignment V Q) :
    TimeRefinement (indexFactor q) (updatePMF Φ 𝒞 c₀ op X)
      (updatePMF Φ 𝒞 c₀ op X drawVarsBits (routeFromBits Φ)) := by
  rw [updatePMF, updatePMF, iterLoopOrPure_eq_loopPMF, iterLoopOrPure_eq_loopPMF]
  refine TimeRefinement.loop (fun Y => pass_bits hq Φ hm c₀ op ?_ Y) _ _
  intro A d b Z
  split
  · rename_i hlt
    exact updatePMF_bits hq Φ (hlt.le.trans hm) d b Z
  · exact .pure _ _
termination_by 𝒞.card

variable [Fintype V]

/-- Algorithm 4 applied at every insertion, using fair bits for variable values,
routing indices and all auxiliary decisions. -/
@[expose] noncomputable def exactSamplerFromBits (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    CostedPMF (Assignment V Q) :=
  exactSamplerPMF Φ 𝒞 drawVarsBits (routeFromBits Φ)

theorem exactSamplerFromBits_refines (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    TimeRefinement (indexFactor (max q 𝒞.card)) (exactSamplerPMF Φ 𝒞)
      (exactSamplerFromBits Φ 𝒞) := by
  have hq' := fun v => (hq v).trans (le_max_left q 𝒞.card)
  rw [exactSamplerFromBits, exactSamplerPMF, exactSamplerPMF]
  refine TimeRefinement.charge (.bind (drawVarsBits_spec _ _ (fun v _ => hq' v)) ?_)
    (one_le_indexFactor _) _ _
  intro X
  refine TimeRefinement.sequence _ (fun e he Y => ?_) X
  exact updatePMF_bits hq' Φ ((card_le_card (childScan_root_mem 𝒞 he).1).trans
    (le_max_right q 𝒞.card)) _ _ Y

variable [∀ v, DecidableEq (Q v)] [Finite C]

/-- Theorem 1.4 with every finite choice made by unbiased bits. Variables have at most q
values and a route has at most m choices, where m is the original number of constraints. -/
theorem exact_sampling_fair_bits (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ} (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    let μ := exactSamplerFromBits Φ 𝒞
    (∀ Y : Assignment V Q, pmfProb μ (fun s => s.val = Y) = Φ.solMeasure 𝒞 Y) ∧
    HasFiniteCost μ ∧ pmfExpQueries μ ≤ 700 * (𝒞.card : ℝ) ∧
    pmfExpSteps μ ≤ (2 * (Nat.clog 2 (max q 𝒞.card) + 1) : ℝ) *
      ((Fintype.card V : ℝ) + 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (𝒞.card : ℝ)) := by
  intro μ
  have h := exactSamplerFromBits_refines hq Φ 𝒞
  obtain ⟨hlaw, hf, hq₀, ht₀⟩ := exact_sampling_near_linear_time Φ hLLL hD hk
  obtain ⟨hfin, hq', ht'⟩ := h.cost hf
  refine ⟨fun Y => (h.prob (· = Y)).trans (hlaw Y), hfin, hq'.trans hq₀, ?_⟩
  have hstep := ht'.trans (mul_le_mul_of_nonneg_left ht₀ (Nat.cast_nonneg _))
  simpa only [indexFactor, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hstep

end Papers.arxiv_2608_08616
