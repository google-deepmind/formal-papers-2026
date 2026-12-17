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

public import Papers.arxiv_2608_08616.LazyTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost and output law of lazy tree generation

Keep an account of the vertices already examined and expanded. The final account is bounded
using the canonical rejected set and the one-hop boundary. On termination, every coordinate
needed to test the boundary agrees with the full product-space completion.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

private def agreesOnTree (Φ : CSPFormula V Q C) (T : Finset C)
    (X : Assignment V Q) (ω : LocalSampleSpace V Q C) : Prop :=
  ∀ c ∈ T, ∀ v ∈ Φ.vbl c, X v = ω.localAssign c v

private lemma agreesOnTree_insert (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c : C}
    (hc : c ∈ 𝒞) (hcT : c ∉ T) (hT : T ⊆ 𝒞) (hadj : ∀ d ∈ T, ¬(Φ.depGraph 𝒞).Adj c d)
    {X : Assignment V Q} {ω : LocalSampleSpace V Q C} (hX : agreesOnTree Φ T X ω) :
    agreesOnTree Φ (insert c T) (patchAssign (Φ.vbl c) (ω.localAssign c) X) ω := by
  intro d hd v hv
  rcases Finset.mem_insert.mp hd with rfl | hd
  · simp [patchAssign, hv]
  have hv' : v ∉ Φ.vbl c := fun h =>
    hadj d hd ⟨hc, hT hd, fun he => hcT (he ▸ hd), ⟨v, Finset.mem_inter.mpr ⟨h, hv⟩⟩⟩
  simpa only [patchAssign, ite_eq_right hv'] using hX d hd v hv

omit [DecidableEq C] in
private noncomputable def account (u v : ℝ≥0∞) (T R : Finset C) : ℝ≥0∞ :=
  u * (↑T.card + ↑R.card) + v * T.card

variable [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [LinearOrder C]

private lemma grow_bound (a b u v : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (draw : C → CostedPMF (Bool × Assignment V Q))
    (hu : ∀ c ∈ 𝒞, examineCost a b draw c ≤ u)
    (hv : ∀ c ∈ 𝒞, ∀ T R, b * acceptSteps Φ 𝒞 T R c ≤ v)
    (ω : LocalSampleSpace V Q C) (n : ℕ) (T R : Finset C) (rev : List C)
    (X : Assignment V Q) (hX : agreesOnTree Φ T X ω) (hT : T ⊆ 𝒞)
    (hn : (𝒞 \ (T ∪ R)).card ≤ n) (Z : CanonicalTreeState C)
    (hZ : canonicalTreeLoop Φ 𝒞 (violSetOfLocal Φ 𝒞 ω.localAssign) T R rev = Z) :
    ∃ Y, agreesOnTree Φ Z.accepted Y ω ∧
      account u v T R + treePayoff a b g Φ 𝒞 draw n T R X ω ≤
        account u v Z.accepted Z.rejected +
          finishPayoff a b g Φ Z.accepted Z.rejected
            (treeFrontierOf Φ 𝒞 Z.accepted Z.rejected) Y ω.completion := by
  induction n generalizing T R rev X with
  | zero =>
    have he : ¬(distTwoCandidates Φ 𝒞 T R).Nonempty := by
      rintro ⟨c, hc⟩
      obtain ⟨hc, hcR, hcT, _⟩ := (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp hc
      exact Nat.not_lt_zero _ ((card_sdiff_insert_union_lt hc hcR hcT).trans_le hn)
    rw [canonicalTreeLoop_of_not_nonempty _ _ _ _ _ _ he] at hZ
    subst Z
    exact ⟨X, hX, by rw [treePayoff]⟩
  | succ n ih =>
    rw [treePayoff]
    split
    · rename_i he
      let c := (distTwoCandidates Φ 𝒞 T R).min' he
      obtain ⟨hc, hcR, hcT, hadj, _⟩ := (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp
        (Finset.min'_mem _ he)
      dsimp only
      by_cases hviol : Φ.violates c (ω.localAssign c) = true
      · have hs : c ∈ violSetOfLocal Φ 𝒞 ω.localAssign := Finset.mem_filter.mpr ⟨hc, hviol⟩
        rw [canonicalTreeLoop_step_mem _ _ _ _ _ _ he hs] at hZ
        have hn' := Nat.le_of_lt_succ ((card_sdiff_insert_union_lt hc hcR hcT).trans_le hn)
        obtain ⟨Y, hY, h⟩ := ih (insert c T) R (c :: rev) _
          (agreesOnTree_insert Φ hc hcT hT hadj hX) (Finset.insert_subset hc hT) hn' hZ
        refine ⟨Y, hY, le_trans ?_ h⟩
        rw [ite_eq_left hviol, ← add_assoc, ← add_assoc]
        refine add_le_add_left ?_ _
        refine (add_le_add (add_le_add le_rfl (hu c hc)) (hv c hc T R)).trans_eq ?_
        rw [account, account, Finset.card_insert_of_notMem hcT]
        push_cast
        ring
      · have hs : c ∉ violSetOfLocal Φ 𝒞 ω.localAssign := fun h =>
          hviol (Finset.mem_filter.mp h).2
        rw [canonicalTreeLoop_step_notMem _ _ _ _ _ _ he hs] at hZ
        have hn' := Nat.le_of_lt_succ ((card_sdiff_union_insert_lt hc hcR hcT).trans_le hn)
        obtain ⟨Y, hY, h⟩ := ih T (insert c R) (c :: rev) X hX hT hn' hZ
        refine ⟨Y, hY, le_trans ?_ h⟩
        rw [ite_eq_right hviol, ← add_assoc]
        refine add_le_add_left ?_ _
        refine (add_le_add le_rfl (hu c hc)).trans_eq ?_
        rw [account, account, Finset.card_insert_of_notMem hcR]
        push_cast
        ring
    · rename_i he
      rw [canonicalTreeLoop_of_not_nonempty _ _ _ _ _ _ he] at hZ
      subst Z
      exact ⟨X, hX, le_rfl⟩

omit [DecidableEq C] [LinearOrder C] [∀ v, DecidableEq (Q v)] in
private lemma completion_agrees (Φ : CSPFormula V Q C) (T F : Finset C)
    {Y : Assignment V Q} {ω : LocalSampleSpace V Q C} (hY : agreesOnTree Φ T Y ω) :
    patchAssign (Φ.vblSet F \ Φ.vblSet T) ω.completion Y ∈ Φ.solSet F ↔
      completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet F := by
  apply dependsOnlyOn_solSet Φ F
  intro x hx
  by_cases h : x ∈ Φ.vblSet T
  · have hex : ∃ c ∈ T, x ∈ Φ.vbl c := Finset.mem_biUnion.mp h
    rw [completeAssign, dite_eq_left hex]
    simpa only [patchAssign, Finset.mem_sdiff, h, not_true_eq_false, and_false, ↓reduceIte]
      using hY _ (Classical.choose_spec hex).1 x (Classical.choose_spec hex).2
  · have hn : ¬∃ c ∈ T, x ∈ Φ.vbl c := fun h' => h (Finset.mem_biUnion.mpr h')
    simp [patchAssign, completeAssign, hn, hx, h]

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] in
private lemma finish_counts (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D k : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    T.card + (canonicalRejected Φ 𝒞 c₀ T).card + (freeOne Φ 𝒞 c₀ T).card ≤
      (D + 1) ^ 2 * T.card ∧
    (Φ.inclNbr 𝒞 T).card + (scopePlan Φ T (freeOne Φ 𝒞 c₀ T) false).2 +
      (Φ.vblSet (freeOne Φ 𝒞 c₀ T) \ Φ.vblSet T).card +
      (∑ c ∈ freeOne Φ 𝒞 c₀ T, ((Φ.vbl c).card + 1)) ≤ 2 * (k + 1) * (D + 1) ^ 2 * T.card := by
  obtain ⟨hsub, hmem, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hpos := Finset.card_pos.mpr ⟨c₀, hmem⟩
  let F := freeOne Φ 𝒞 c₀ T
  have hF : F.card ≤ D * T.card := by
    have := card_freeOne_add_le Φ hD hT
    unfold F
    omega
  constructor
  · nlinarith [card_canonicalRejected_le Φ hD hT]
  · have hkF : ∀ c ∈ F, (Φ.vbl c).card ≤ k :=
      fun c hc => hk c (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
    have hW := (Finset.card_le_card (Finset.sdiff_subset (t := Φ.vblSet T))).trans
      (card_vblSet_le_width Φ hkF)
    have hs : (∑ c ∈ F, ((Φ.vbl c).card + 1)) ≤ (k + 1) * F.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using
        Finset.sum_le_sum (s := F) (f := fun c => (Φ.vbl c).card + 1) (g := fun _ => k + 1)
          (fun c hc => Nat.add_le_add_right (hkF c hc) 1)
    have hw := Nat.add_le_add (scopeVisits_length_le Φ (T := T) fun c h => hk c (hsub h))
      ((scopeVisits_length_le Φ hkF).trans (Nat.mul_le_mul_left k hF))
    rw [scopePlan_steps]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (card_inclNbr_le Φ hD hsub) hw)
      (hW.trans (Nat.mul_le_mul_left k hF))) (hs.trans (Nat.mul_le_mul_left (k + 1) hF))).trans ?_
    ring_nf
    omega

private lemma final_account (a b u : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D k : ℕ}
    (ha : a ≤ u) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    {Y : Assignment V Q} {ω : LocalSampleSpace V Q C} (hY : agreesOnTree Φ T Y ω) :
    let R := canonicalRejected Φ 𝒞 c₀ T
    account u (b * ↑(3 * (k + 1) * (D + 1) ^ 2 : ℕ)) T R +
      finishPayoff a b g Φ T R (treeFrontierOf Φ 𝒞 T R) Y ω.completion ≤
      (u * ↑((D + 1) ^ 2 : ℕ) + b * ↑(5 * (k + 1) * (D + 1) ^ 2 : ℕ)) * T.card +
        g (if completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet (freeOne Φ 𝒞 c₀ T)
          then some T else none) := by
  obtain ⟨hq, hs⟩ := finish_counts Φ hD hk hT
  dsimp only [account, finishPayoff]
  rw [boundaryScan_val, if_congr (completion_agrees Φ _ _ hY) rfl rfl]
  let F := freeOne Φ 𝒞 c₀ T
  let R := canonicalRejected Φ 𝒞 c₀ T
  have h1 : u * (↑T.card + ↑R.card) + a * F.card ≤ u * ↑((D + 1) ^ 2 * T.card : ℕ) := by
    refine (add_le_add le_rfl (mul_le_mul_left ha (F.card : ℝ≥0∞))).trans ?_
    rw [← mul_add, ← Nat.cast_add, ← Nat.cast_add]
    exact mul_le_mul_right (Nat.cast_le.mpr hq) u
  have h2 := mul_le_mul_right (Nat.cast_le (α := ℝ≥0∞) |>.mpr hs) b
  simp only [Nat.cast_add] at h2
  have h3 := add_le_add h1 h2
  refine le_trans ?_ (le_trans (add_le_add_left (add_le_add_left h3
    (b * ↑(3 * (k + 1) * (D + 1) ^ 2 : ℕ) * T.card))
      (g (if completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet (freeOne Φ 𝒞 c₀ T)
        then some T else none))) ?_)
  · dsimp only [treeFrontierOf, F, R]
    rw [Nat.cast_add]
    exact le_of_eq (by ring)
  · exact le_of_eq (by push_cast; ring)

variable [∀ v, Nonempty (Q v)]

/-- Per-tape bound including the final boundary test. The parameter is the expected cost of
examining one constraint, including removal from the queue. -/
theorem rootPayoff_le (a b u : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {D k : ℕ}
    (draw : C → CostedPMF (Bool × Assignment V Q)) (hc₀ : c₀ ∈ 𝒞)
    (ha : a ≤ u) (hu : ∀ c ∈ 𝒞, examineCost a b draw c ≤ u)
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (ω : LocalSampleSpace V Q C) :
    rootPayoff a b g Φ 𝒞 c₀ draw ω ≤
      u + (u * ↑((D + 1) ^ 2 : ℕ) + b * ↑(5 * (k + 1) * (D + 1) ^ 2 : ℕ)) *
        selectedTreeSize Φ 𝒞 c₀ ω + g (treeChoice Φ 𝒞 c₀ ω) := by
  let v := b * (↑(3 * (k + 1) * (D + 1) ^ 2 : ℕ) : ℝ≥0∞)
  have hv : ∀ c ∈ 𝒞, ∀ T R, b * acceptSteps Φ 𝒞 T R c ≤ v := by
    intro c hc T R
    apply mul_le_mul_right
    apply Nat.cast_le.mpr
    unfold acceptSteps
    refine (Nat.add_le_add (expandFrontier_steps_le Φ hD hc _ _) (hk c hc)).trans ?_
    ring_nf
    omega
  dsimp only [rootPayoff, treeChoice, selectedTreeSize]
  by_cases h : Φ.violates c₀ (ω.localAssign c₀) = true
  · let S := violSetOfLocal Φ 𝒞 ω.localAssign
    have h₀ : c₀ ∈ S := Finset.mem_filter.mpr ⟨hc₀, h⟩
    rw [ite_eq_left h, ite_eq_left h₀, ite_eq_left h₀]
    let X := patchAssign (Φ.vbl c₀) (ω.localAssign c₀) (blankAssign V Q)
    have hX : agreesOnTree Φ {c₀} X ω := by
      intro c hc x hx
      obtain rfl := Finset.mem_singleton.mp hc
      simp [X, patchAssign, hx]
    obtain ⟨Y, hY, hcost⟩ := grow_bound a b u v g Φ 𝒞 draw hu hv ω 𝒞.card {c₀} ∅ [c₀] X
      hX (Finset.singleton_subset_iff.mpr hc₀) (Finset.card_le_card Finset.sdiff_subset)
      (canonicalTreeState Φ 𝒞 c₀ S) rfl
    have htree := canonicalTree_mem_twoTrees Φ hc₀ h₀
    have heq : canonicalRejected Φ 𝒞 c₀ (canonicalTree Φ 𝒞 c₀ S) = canonicalRejected Φ 𝒞 c₀ S :=
      congrArg CanonicalTreeState.rejected (canonicalTreeState_congr Φ hc₀ h₀ Finset.Subset.rfl
        (canonicalTreeState_spec Φ hc₀ h₀).disjoint_accepted_rejected.symm)
    have hf := final_account a b u g Φ ha hD hk htree hY
    rw [heq] at hf
    rw [← add_assoc]
    refine le_trans ?_ (le_trans hcost (le_trans hf ?_))
    · refine add_le_add_left ?_ _
      simpa only [account, Finset.card_singleton, Finset.card_empty, Nat.cast_one,
        Nat.cast_zero, add_zero, mul_one] using add_le_add (hu c₀ hc₀) (hv c₀ hc₀ ∅ ∅)
    · exact add_le_add_left le_add_self _
  · have h₀ : c₀ ∉ violSetOfLocal Φ 𝒞 ω.localAssign := fun h' => h (Finset.mem_filter.mp h').2
    rw [ite_eq_right h, ite_eq_right h₀, ite_eq_right h₀, Nat.cast_zero, mul_zero, add_zero]
    exact add_le_add_left (hu c₀ hc₀) _

variable [Fintype C] {Φ : CSPFormula V Q C} {draw : C → CostedPMF (Bool × Assignment V Q)}
  {μ : PMF (LocalSampleSpace V Q C)} {w : C → Assignment V Q → ℝ}
  {𝒞 : Finset C} {c₀ : C}

private lemma prob_le (h : LocalTapeSpec Φ draw μ w) (hc₀ : c₀ ∈ 𝒞)
    (P : Option (Finset C) → Prop) :
    pmfProb (lazyTreePMF Φ 𝒞 c₀ draw) (fun z => P z.val) ≤
      pmfProb μ (fun ω => P (treeChoice Φ 𝒞 c₀ ω)) := by
  classical
  let g := fun z => if P z then (1 : ℝ≥0∞) else 0
  have hu : ∀ c ∈ 𝒞, examineCost 0 0 draw c ≤ 0 := by
    intro c _
    simp [examineCost, costExp_zero_const]
  have hb := tapeAvg_mono μ (rootPayoff_le 0 0 0 g Φ draw hc₀ le_rfl hu
    (fun _ hc => Φ.depDeg_le_maxDepDeg hc)
    (fun _ hc => Finset.le_sup (f := fun c => (Φ.vbl c).card) hc))
  simp only [zero_mul, add_zero, zero_add, g] at hb
  rw [tapeAvg_ite μ (fun ω => P (treeChoice Φ 𝒞 c₀ ω))] at hb
  rw [pmfProb_eq_costExp _ P, lazyTreePMF_eq h 0 0 _ hc₀]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (pmfProb_nonneg _ _))

/-- The output law of the lazy search is the tree-choice law on the full product space. -/
theorem LocalTapeSpec.prob (h : LocalTapeSpec Φ draw μ w) (hc₀ : c₀ ∈ 𝒞)
    (P : Option (Finset C) → Prop) :
    pmfProb (lazyTreePMF Φ 𝒞 c₀ draw) (fun z => P z.val) =
      pmfProb μ (fun ω => P (treeChoice Φ 𝒞 c₀ ω)) := by
  refine le_antisymm (prob_le h hc₀ P) ?_
  have hp := prob_le h hc₀ (fun z => ¬P z)
  rw [pmfProb_compl (lazyTreePMF Φ 𝒞 c₀ draw) (fun z => P z.val),
    pmfProb_compl μ (fun ω => P (treeChoice Φ 𝒞 c₀ ω))] at hp
  linarith

omit [∀ v, DecidableEq (Q v)] in
/-- An output in the support that is a tree belongs to the canonical family. -/
theorem LocalTapeSpec.support_some_mem (h : LocalTapeSpec Φ draw μ w) (hc₀ : c₀ ∈ 𝒞)
    {s : CostedOutcome (Option (Finset C))} (hs : s ∈ (lazyTreePMF Φ 𝒞 c₀ draw).support)
    {T : Finset C} (hT : s.val = some T) : T ∈ Φ.twoTrees 𝒞 c₀ := by
  classical
  by_contra hn
  have hno : ∀ ω, treeChoice Φ 𝒞 c₀ ω ≠ some T := by
    intro ω he
    dsimp only [treeChoice] at he
    split_ifs at he with hv
    · exact hn (Option.some.inj he ▸ canonicalTree_mem_twoTrees Φ hc₀ hv)
  let M := lazyTreePMF Φ 𝒞 c₀ draw
  let P : CostedOutcome (Option (Finset C)) → Prop := fun z => z.val = some T
  have hzero : pmfProb M P = 0 := by
    rw [h.prob hc₀ (fun t => t = some T), pmfProb_eq_pmfExp]
    simp only [hno, ↓reduceIte, pmfExp_const]
  have he : (M s).toReal ≤ pmfProb M P := by
    rw [pmfProb_eq_pmfExp, pmfExp_def]
    simpa only [P, hT, ↓reduceIte, mul_one] using
      (pmf_indicator_summable M P).le_tsum s (fun z _ => by split <;> simp)
  rw [PMF.mem_support_iff] at hs
  exact (ENNReal.toReal_pos hs (M.apply_ne_top s)).not_ge
    (he.trans_eq hzero)

omit [∀ v, DecidableEq (Q v)] in
/-- The cost of subsequent stages can be bounded by charging also trees that fail the final
boundary test. No finite-support hypothesis on the costed search is needed. -/
theorem LocalTapeSpec.sum_le_exp (h : LocalTapeSpec Φ draw μ w) (hc₀ : c₀ ∈ 𝒞)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        pmfProb (lazyTreePMF Φ 𝒞 c₀ draw) (fun s => s.val = some T) * f T.card ≤
      pmfExp μ (fun ω => f (selectedTreeSize Φ 𝒞 c₀ ω)) := by
  classical
  have hlaw (T : Finset C) := h.prob hc₀ (fun t => t = some T)
  simp_rw [hlaw, pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  dsimp only [treeChoice, selectedTreeSize]
  by_cases hv : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
  · simp only [hv, ↓reduceIte]
    let T := canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)
    by_cases he : completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet (freeOne Φ 𝒞 c₀ T)
    · unfold T at he
      simp only [he, ↓reduceIte, Option.some.injEq]
      rw [Finset.sum_eq_single_of_mem T (canonicalTree_mem_twoTrees Φ hc₀ hv)]
      · simp [T]
      · intro U _ hne
        unfold T at hne
        rw [ite_eq_right (Ne.symm hne), mul_zero, zero_mul]
    · unfold T at he
      simp only [he, ↓reduceIte, reduceCtorEq, mul_zero, zero_mul, Finset.sum_const_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (hf _)
  · simp only [hv, ↓reduceIte, reduceCtorEq, mul_zero, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (hf _)

omit [∀ v, DecidableEq (Q v)] in
/-- Expected query and step bounds for the two choices of local procedure. The constants
are the query and step bounds for one examination including the queue operation. -/
theorem LocalTapeSpec.cost (h : LocalTapeSpec Φ draw μ w) (hc₀ : c₀ ∈ 𝒞)
    {D k : ℕ} (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (l r : ℕ) (hl : 1 ≤ l) (hq : ∀ c ∈ 𝒞, examineCost 1 0 draw c ≤ l)
    (ht : ∀ c ∈ 𝒞, examineCost 0 1 draw c ≤ ↑(r * (k + 1) : ℕ)) :
    let e := pmfExp μ (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))
    HasFiniteCost (lazyTreePMF Φ 𝒞 c₀ draw) ∧
    pmfExpQueries (lazyTreePMF Φ 𝒞 c₀ draw) ≤
      (l : ℝ) + l * ((D : ℝ) + 1) ^ 2 * e ∧
    pmfExpSteps (lazyTreePMF Φ 𝒞 c₀ draw) ≤
      (r : ℝ) * (k + 1) + (r + 5 : ℝ) * (k + 1) * ((D : ℝ) + 1) ^ 2 * e := by
  classical
  let e := pmfExp μ (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))
  have he : 0 ≤ e := pmfExp_nonneg μ fun _ => Nat.cast_nonneg _
  have hev : tapeAvg μ (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ≥0∞)) = ENNReal.ofReal e := by
    simpa only [ENNReal.ofReal_natCast] using
      tapeAvg_ofReal μ (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hq' : costExp 1 0 (lazyTreePMF Φ 𝒞 c₀ draw) (fun _ => 0) ≤
      ENNReal.ofReal ((l : ℝ) + l * ((D : ℝ) + 1) ^ 2 * e) := by
    rw [lazyTreePMF_eq h 1 0 _ hc₀]
    have hb := tapeAvg_mono μ (rootPayoff_le 1 0 l (fun _ => 0) Φ draw hc₀
      (by exact_mod_cast hl) hq hD hk)
    simp only [zero_mul, add_zero, tapeAvg_add, tapeAvg_const, tapeAvg_mul, hev] at hb
    refine hb.trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  have ht' : costExp 0 1 (lazyTreePMF Φ 𝒞 c₀ draw) (fun _ => 0) ≤
      ENNReal.ofReal ((r : ℝ) * (k + 1) + (r + 5 : ℝ) * (k + 1) * ((D : ℝ) + 1) ^ 2 * e) := by
    rw [lazyTreePMF_eq h 0 1 _ hc₀]
    have hb := tapeAvg_mono μ (rootPayoff_le 0 1 ↑(r * (k + 1) : ℕ) (fun _ => 0) Φ draw hc₀
      (by positivity) ht hD hk)
    simp only [one_mul, add_zero, tapeAvg_add, tapeAvg_const, tapeAvg_mul, hev] at hb
    refine hb.trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
    ring
  exact ⟨hasFiniteCost_of_costExp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq')
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht'),
    pmfExpQueries_le_of_costExp_le (by positivity) hq',
    pmfExpSteps_le_of_costExp_le (by positivity) ht'⟩

omit [∀ v, DecidableEq (Q v)] in
/-- Integrate a continuation over the possible trees. Only the output space needs to be
finite. The number of local trials, and hence the cost, may have infinite support. -/
theorem LocalTapeSpec.collapse (h : LocalTapeSpec Φ draw μ w) (hc₀ : c₀ ∈ 𝒞)
    (g : Option (Finset C) → ℝ) (hg : g none = 0) :
    pmfExp (lazyTreePMF Φ 𝒞 c₀ draw) (fun s => g s.val) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        pmfProb (lazyTreePMF Φ 𝒞 c₀ draw) (fun s => s.val = some T) * g (some T) := by
  classical
  let M := lazyTreePMF Φ 𝒞 c₀ draw
  have hpart : ∀ s : CostedOutcome (Option (Finset C)),
      (M s).toReal * g s.val =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ((M s).toReal * (if s.val = some T then (1 : ℝ) else 0)) * g (some T) := by
    intro s
    by_cases hs : s ∈ M.support
    · cases h1 : s.val with
      | none => simp [hg]
      | some T₀ =>
        rw [Finset.sum_eq_single_of_mem T₀ (h.support_some_mem hc₀ hs h1)]
        · simp
        · intro T _ hne
          simp [hne.symm]
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  change pmfExp M (fun s => g s.val) = _
  rw [pmfExp_def]
  simp_rw [hpart]
  rw [Summable.tsum_finsetSum fun T _ =>
    (pmf_indicator_summable M (fun s => s.val = some T)).mul_right (g (some T))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [tsum_mul_right, pmfProb_eq_pmfExp, pmfExp_def]

end Papers.arxiv_2608_08616
