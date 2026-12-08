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
public import Papers.arxiv_2608_08616.RandomizedCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3 (Biased Local Sampling and Check Subroutines)

This module formalizes the biased local-experiment sampling stage and check subroutines
used by Algorithm 5 (`Propose`, Lemma 17) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `biasedLocalPMF`, `initialPropPMF`, and `initialPropPMF_prob_some` (`main.tex:2635-2640`).
- `biased_selectedTreeSize_moments` (**Eq. 40 & Eq. 41**): expected tentative tree size
  $\mathbb{E}[|T|] \le \frac{2p}{1 - 2pD^2}$ and second moment $\mathbb{E}[|T|^2] \le 24p$.
- `twoPropCheckPMF`, `finalCheckPMF`, `halfLocalSatPMF`, `localSatCheckPMF`, and their
  exact pass probabilities and expected cost specs.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔
      T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma pmfProb_eq_pmfExp {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P = pmfExp μ (fun x => if P x then (1 : ℝ) else 0) := by
  unfold pmfProb pmfExp
  exact tsum_congr fun x => by by_cases hx : P x <;> simp [hx]

section LocalExpWeights

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]

/-- Single-constraint post-redraw distribution on `Assignment V Q`:
violates `c` with probability `2 p_c / (1 + p_c)` (uniform on `violSet c`),
satisfies `c` with probability `(1 - p_c) / (1 + p_c)`. -/
@[expose] noncomputable def localExpWeight (Φ : CSPFormula V Q C) (c : C)
    (a : Assignment V Q) : ℝ :=
  (if Φ.violates c a = true then (2 : ℝ) else 1) /
    ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))

private lemma localExpWeight_nonneg (Φ : CSPFormula V Q C) (c : C) (a : Assignment V Q) :
    0 ≤ localExpWeight Φ c a := by
  unfold localExpWeight
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  split_ifs <;> positivity

section NonemptyDomain

variable [∀ v, Nonempty (Q v)]

private lemma sum_localExpWeight (Φ : CSPFormula V Q C) (c : C) :
    ∑ a : Assignment V Q, localExpWeight Φ c a = 1 := by
  unfold localExpWeight
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  rw [← Finset.sum_div]
  have hnum : ∑ a : Assignment V Q, (if Φ.violates c a = true then (2 : ℝ) else 1) =
      (Fintype.card (Assignment V Q) : ℝ) + ((Φ.violSet c).card : ℝ) := by
    have hsplit : ∀ a : Assignment V Q,
        (if Φ.violates c a = true then (2 : ℝ) else 1) =
        1 + (if Φ.violates c a = true then (1 : ℝ) else 0) := fun a => by split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_boole]; rfl
  rw [hnum]; unfold CSPFormula.violProb uniformProb
  field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
    (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]

private lemma sum_localExpWeight_viol (Φ : CSPFormula V Q C) (c : C) :
    ∑ a ∈ Φ.violSet c, localExpWeight Φ c a = 2 * Φ.violProb c / (1 + Φ.violProb c) := by
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hcongr : ∑ a ∈ Φ.violSet c, localExpWeight Φ c a =
      ∑ _a ∈ Φ.violSet c,
        (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ)) :=
    Finset.sum_congr rfl fun a ha => by
      have hv : Φ.violates c a = true := (Finset.mem_filter.mp ha).2
      simp [localExpWeight, hv]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  unfold CSPFormula.violProb uniformProb
  field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
    (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]

private lemma sum_localExpWeight_sat (Φ : CSPFormula V Q C) (c : C) :
    ∑ a ∈ Finset.univ.filter (fun a => Φ.satisfies c a = true), localExpWeight Φ c a =
      (1 - Φ.violProb c) / (1 + Φ.violProb c) := by
  classical
  have hpart : (Finset.univ : Finset (Assignment V Q)) =
      Finset.univ.filter (fun a => Φ.satisfies c a = true) ∪ Φ.violSet c := by
    ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      CSPFormula.mem_violSet_iff, true_iff]
    cases Φ.satisfies c a <;> simp
  have hdisj :
      Disjoint (Finset.univ.filter (fun a => Φ.satisfies c a = true)) (Φ.violSet c) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have ha1 := (Finset.mem_filter.mp h1).2
    have ha2 := (CSPFormula.mem_violSet_iff Φ c a).mp h2
    rw [ha1] at ha2; exact Bool.noConfusion ha2
  have hsplit :
      (∑ a ∈ Finset.univ.filter (fun a => Φ.satisfies c a = true), localExpWeight Φ c a) +
      (∑ a ∈ Φ.violSet c, localExpWeight Φ c a) = 1 := by
    rw [← Finset.sum_union hdisj, ← hpart]; exact sum_localExpWeight Φ c
  rw [sum_localExpWeight_viol] at hsplit
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have h1p : 1 + Φ.violProb c ≠ 0 := by linarith
  field_simp [h1p] at hsplit ⊢; linarith

end NonemptyDomain

end LocalExpWeights

section ProposeAlgorithm

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C]

/-- Biased product distribution on `LocalSampleSpace V Q C` where each `σ c` follows the
local-experiment distribution `localExpWeight Φ c` and `τ` is uniform on `Assignment V Q`. -/
@[expose] noncomputable def biasedLocalPMF (Φ : CSPFormula V Q C) :
    PMF (LocalSampleSpace V Q C) :=
  PMF.ofFintype (fun ω : LocalSampleSpace V Q C =>
    ENNReal.ofReal ((∏ c : C, localExpWeight Φ c (ω.1 c)) *
      (Fintype.card (Assignment V Q) : ℝ)⁻¹)) (by
    have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Assignment V Q)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
      mul_nonneg (Finset.prod_nonneg fun c _ => localExpWeight_nonneg Φ c _) (by positivity))]
    have hsum : ∑ ω : LocalSampleSpace V Q C,
        (∏ c : C, localExpWeight Φ c (ω.1 c)) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹ = 1 := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun c a => localExpWeight Φ c a)]
      simp_rw [sum_localExpWeight]
      rw [Finset.prod_const_one, mul_one, mul_inv_cancel₀ (ne_of_gt hQpos)]
    rw [hsum, ENNReal.ofReal_one])

variable [∀ v, DecidableEq (Q v)] [LinearOrder C]

/-- Exact biased-selection identity via `swapComplete Φ T` (`main.tex:2635-2640`). -/
private lemma biasedLocalPMF_prob_event (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (E : Finset (Assignment V Q)) :
    let R := canonicalRejected Φ 𝒞 c₀ T
    pmfProb (biasedLocalPMF Φ) (fun ω =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.1) R ∧
        completeAssign Φ T ω.1 ω.2 ∈ E) =
      uniformProb (Φ.allViolSet T ∩ E) *
        (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
        (∏ b ∈ R, (1 - Φ.violProb b) / (1 + Φ.violProb b)) := by
  classical
  intro R
  have ⟨hT_sub, hc₀T, _, hindep, _⟩ := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hdisjTR : Disjoint T R := by have := hspec.2.2.2.1; simpa [hfix, R] using this
  have hR_sub : R ⊆ 𝒞 := hspec.2.2.1
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  rw [pmfProb_eq_pmfExp]; unfold pmfExp; rw [tsum_fintype]
  let S₁ : Finset (LocalSampleSpace V Q C) := Finset.univ.filter (fun ω =>
    T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧ Disjoint (violSetOfLocal Φ 𝒞 ω.1) R ∧
      completeAssign Φ T ω.1 ω.2 ∈ E)
  let S₂ : Finset (LocalSampleSpace V Q C) := Finset.univ.filter (fun ω =>
    (∀ b ∈ R, Φ.satisfies b (ω.1 b) = true) ∧ ω.2 ∈ Φ.allViolSet T ∩ E)
  have hEq0 : ∑ ω : LocalSampleSpace V Q C, (biasedLocalPMF Φ ω).toReal *
        (if T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧ Disjoint (violSetOfLocal Φ 𝒞 ω.1) R ∧
            completeAssign Φ T ω.1 ω.2 ∈ E then (1 : ℝ) else 0) =
      ∑ ω ∈ S₁, (∏ c : C, localExpWeight Φ c (ω.1 c)) *
        (Fintype.card (Assignment V Q) : ℝ)⁻¹ := by
    have hite : ∀ ω : LocalSampleSpace V Q C, (biasedLocalPMF Φ ω).toReal *
          (if T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧ Disjoint (violSetOfLocal Φ 𝒞 ω.1) R ∧
              completeAssign Φ T ω.1 ω.2 ∈ E then (1 : ℝ) else 0) =
        if ω ∈ S₁ then (biasedLocalPMF Φ ω).toReal else 0 := fun ω => by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ S₁) = S₁ from by ext ω; simp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [biasedLocalPMF, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal
      (mul_nonneg (Finset.prod_nonneg fun c _ => localExpWeight_nonneg Φ c _) (by positivity))
  rw [hEq0]
  have hinv : Function.Involutive (swapComplete Φ T) := fun ⟨σ, τ⟩ => by
    refine Prod.ext ?_ ?_
    · ext c v; dsimp [swapComplete]; split_ifs with h
      · have hex : ∃ c' ∈ T, v ∈ Φ.vbl c' := ⟨c, h.1, h.2⟩
        simp only [completeAssign, hex, ↓reduceDIte]
        have hspec' := Classical.choose_spec hex
        have huniq : Classical.choose hex = c := by
          by_contra hne
          exact hindep _ hspec'.1 c h.1 ⟨hT_sub hspec'.1, hT_sub h.1, hne,
            ⟨v, Finset.mem_inter.mpr ⟨hspec'.2, h.2⟩⟩⟩
        rw [huniq]
      · rfl
    · ext v; dsimp [swapComplete]
      by_cases hex : ∃ c ∈ T, v ∈ Φ.vbl c
      · rcases hex with ⟨c, hc, hv⟩
        have hex1 : ∃ c' ∈ T, v ∈ Φ.vbl c' := ⟨c, hc, hv⟩
        simp only [completeAssign, hex1, ↓reduceDIte]
        have hspec' := Classical.choose_spec hex1
        have huniq : Classical.choose hex1 = c := by
          by_contra hne
          exact hindep _ hspec'.1 c hc ⟨hT_sub hspec'.1, hT_sub hc, hne,
            ⟨v, Finset.mem_inter.mpr ⟨hspec'.2, hv⟩⟩⟩
        rw [huniq]; simp [hc, hv]
      · simp only [completeAssign, hex, ↓reduceDIte]
  -- Apply the involution `swapComplete Φ T : S₁ → S₂`.
  have hbij : ∑ ω ∈ S₁, (∏ c : C, localExpWeight Φ c (ω.1 c)) *
        (Fintype.card (Assignment V Q) : ℝ)⁻¹ =
      ∑ ω' ∈ S₂,
        ((∏ c ∈ T, (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))) *
          (∏ c ∈ Finset.univ \ T, localExpWeight Φ c (ω'.1 c))) *
        (Fintype.card (Assignment V Q) : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun ω _ => swapComplete Φ T ω) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        CSPFormula.mem_allViolSet_iff] at hω ⊢
      rcases hω with ⟨hTsub, hdisjR, hE⟩
      refine ⟨fun b hb => ?_, fun c hc => ?_, hE⟩
      · have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
        have hEq : (swapComplete Φ T ω).1 b = ω.1 b := by ext v; simp [swapComplete, hbT]
        rw [hEq]
        have hnot : b ∉ violSetOfLocal Φ 𝒞 ω.1 := Finset.disjoint_right.mp hdisjR hb
        cases hs : Φ.satisfies b (ω.1 b) with
        | true => rfl
        | false =>
          exact absurd
            (Finset.mem_filter.mpr ⟨hR_sub hb, by simp [CSPFormula.violates, hs]⟩) hnot
      · have hrestr : restrictAssign (completeAssign Φ T ω.1 ω.2) (Φ.vbl c) =
            restrictAssign (ω.1 c) (Φ.vbl c) := by
          ext ⟨v, hv⟩
          have hex : ∃ c' ∈ T, v ∈ Φ.vbl c' := ⟨c, hc, hv⟩
          simp only [restrictAssign, completeAssign, hex, ↓reduceDIte]
          have hspec' := Classical.choose_spec hex
          have huniq : Classical.choose hex = c := by
            by_contra hne
            exact hindep _ hspec'.1 c hc ⟨hT_sub hspec'.1, hT_sub hc, hne,
              ⟨v, Finset.mem_inter.mpr ⟨hspec'.2, hv⟩⟩⟩
          rw [huniq]
        have hv := (Finset.mem_filter.mp (hTsub hc)).2
        simpa [swapComplete, CSPFormula.violates, CSPFormula.satisfies, hrestr] using hv
    · intro _ _ _ _ heq
      exact hinv.injective heq
    · intro ω' hω'
      refine ⟨swapComplete Φ T ω', ?_, hinv ω'⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        CSPFormula.mem_allViolSet_iff] at hω' ⊢
      rcases hω' with ⟨hRsat, hTviol, hE⟩
      have hcomp :
          completeAssign Φ T (swapComplete Φ T ω').1 (swapComplete Φ T ω').2 = ω'.2 :=
        congrArg Prod.snd (hinv ω')
      refine ⟨fun c hc => ?_, ?_, by rwa [hcomp]⟩
      · refine Finset.mem_filter.mpr ⟨hT_sub hc, ?_⟩
        have hrestr : restrictAssign ((swapComplete Φ T ω').1 c) (Φ.vbl c) =
            restrictAssign ω'.2 (Φ.vbl c) := by
          ext ⟨v, hv⟩; simp [restrictAssign, swapComplete, hc, hv]
        simp only [CSPFormula.violates, CSPFormula.satisfies, hrestr]
        simpa [CSPFormula.satisfies] using congrArg Bool.not (hTviol c hc)
      · rw [Finset.disjoint_right]; intro b hb hmem
        have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
        have hEq : (swapComplete Φ T ω').1 b = ω'.1 b := by ext v; simp [swapComplete, hbT]
        have hv := (Finset.mem_filter.mp hmem).2; rw [hEq] at hv
        simp [CSPFormula.violates, hRsat b hb] at hv
    · intro ω hω
      have hTsub := (Finset.mem_filter.mp hω).2.1
      congr 1
      rw [← Finset.prod_sdiff (Finset.subset_univ T), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun c hc => ?_
        have hv : Φ.violates c (ω.1 c) = true := (Finset.mem_filter.mp (hTsub hc)).2
        simp [localExpWeight, hv]
      · refine Finset.prod_congr rfl fun c hc => ?_
        have hcT : c ∉ T := (Finset.mem_sdiff.mp hc).2
        have hEq : (swapComplete Φ T ω).1 c = ω.1 c := by ext v; simp [swapComplete, hcT]
        rw [hEq]
  rw [hbij]
  -- Evaluate the sum over `S₂ = Fintype.piFinset Fset ×ˢ (Φ.allViolSet T ∩ E)`.
  let Fset : C → Finset (Assignment V Q) := fun c =>
    if c ∈ R then Finset.univ.filter (fun a => Φ.satisfies c a = true) else Finset.univ
  have hS₂ : S₂ = (Fintype.piFinset Fset) ×ˢ (Φ.allViolSet T ∩ E) := by
    ext ⟨σ, τ⟩
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Fintype.mem_piFinset, Fset]
    constructor
    · rintro ⟨hR, hE⟩
      refine ⟨fun c => ?_, hE⟩
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR c hc⟩
      · exact Finset.mem_univ _
    · rintro ⟨hpi, hE⟩
      refine ⟨fun b hb => ?_, hE⟩
      have h := hpi b; simp only [hb, ↓reduceIte] at h; exact (Finset.mem_filter.mp h).2
  rw [hS₂, Finset.sum_product]
  let g : C → Assignment V Q → ℝ := fun c a =>
    if c ∈ T then (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))
    else localExpWeight Φ c a
  have hprod_eq : ∀ σ : C → Assignment V Q,
      (∏ c ∈ T, (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))) *
        (∏ c ∈ Finset.univ \ T, localExpWeight Φ c (σ c)) =
      ∏ c : C, g c (σ c) := fun σ => by
    rw [← Finset.prod_sdiff (Finset.subset_univ T), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun c hc => by simp [g, (Finset.mem_sdiff.mp hc).2]
    · refine Finset.prod_congr rfl fun c hc => by simp [g, hc]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hprod_eq]
  have hfac : ∀ σ : C → Assignment V Q,
      ((Φ.allViolSet T ∩ E).card : ℝ) *
        ((∏ c : C, g c (σ c)) * (Fintype.card (Assignment V Q) : ℝ)⁻¹) =
      (((Φ.allViolSet T ∩ E).card : ℝ) * (Fintype.card (Assignment V Q) : ℝ)⁻¹) *
        ∏ c : C, g c (σ c) := fun _ => by ring
  simp_rw [hfac, ← Finset.mul_sum]
  rw [(Finset.prod_univ_sum (t := Fset) (f := g)).symm]
  have hcol : ∏ c : C, ∑ a ∈ Fset c, g c a =
      (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
      (∏ b ∈ R, (1 - Φ.violProb b) / (1 + Φ.violProb b)) := by
    have hsplit : (Finset.univ : Finset C) = (T ∪ R) ∪ (Finset.univ \ (T ∪ R)) := by
      ext c; simp
    have hdisj1 : Disjoint (T ∪ R) (Finset.univ \ (T ∪ R)) := disjoint_sdiff_self_right
    rw [hsplit, Finset.prod_union hdisj1, Finset.prod_union hdisjTR]
    have h3 : ∏ c ∈ Finset.univ \ (T ∪ R), ∑ a ∈ Fset c, g c a = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      have hcT : c ∉ T := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ h)
      have hcR : c ∉ R := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ h)
      simp only [Fset, g, hcR, hcT, ↓reduceIte]
      exact sum_localExpWeight Φ c
    rw [h3, mul_one]
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hcR : c ∉ R := Finset.disjoint_left.mp hdisjTR hc
      have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
      simp only [Fset, g, hcR, hc, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [ne_of_gt hQpos, show 1 + Φ.violProb c ≠ 0 by linarith]
    · refine Finset.prod_congr rfl fun b hb => ?_
      have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
      simp only [Fset, g, hb, hbT, ↓reduceIte]
      exact sum_localExpWeight_sat Φ b
  rw [hcol]
  unfold uniformProb
  ring

/-- Stage 1 outcome of Algorithm 5 (`Propose`): local-experiment tree generation + completion. -/
@[expose] noncomputable def initialPropOutcome (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (ω : LocalSampleSpace V Q C) : Option (Finset C) × ℕ × ℕ :=
  let S := violSetOfLocal Φ 𝒞 ω.1
  if c₀ ∈ S then
    let T := canonicalTree Φ 𝒞 c₀ S
    let R := canonicalRejected Φ 𝒞 c₀ S
    let F := freeOne Φ 𝒞 c₀ T
    let q := 2 * (T.card + R.card) + F.card
    let t := (Φ.maxWidth 𝒞 + 1) * ((Φ.maxDepDeg 𝒞 + 1) ^ 2 * T.card + 2)
    if completeAssign Φ T ω.1 ω.2 ∈ Φ.solSet F then (some T, q, t) else (none, q, t)
  else
    (none, 2, 2)

/-- Cost-tracked Stage 1 distribution of Algorithm 5 (`Propose`). -/
@[expose] noncomputable def initialPropPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    CostedPMF (Option (Finset C)) :=
  (biasedLocalPMF Φ).map (initialPropOutcome Φ 𝒞 c₀)

/-- Exact selection-and-completion law of Stage 1 (`main.tex:2635-2640`). -/
theorem initialPropPMF_prob_some (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (initialPropPMF Φ 𝒞 c₀) (fun s => s.1 = some T) =
      uniformProb (treeEvent Φ 𝒞 c₀ T) *
        (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
        (∏ b ∈ canonicalRejected Φ 𝒞 c₀ T,
          (1 - Φ.violProb b) / (1 + Φ.violProb b)) := by
  classical
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hmap : pmfProb (initialPropPMF Φ 𝒞 c₀) (fun s => s.1 = some T) =
      pmfProb (biasedLocalPMF Φ) (fun ω => (initialPropOutcome Φ 𝒞 c₀ ω).1 = some T) := by
    rw [pmfProb_eq_pmfExp, pmfProb_eq_pmfExp]
    exact (pmfExp_map_nonneg (biasedLocalPMF Φ) (initialPropOutcome Φ 𝒞 c₀)
      (f := fun s => if s.1 = some T then (1 : ℝ) else 0)
      (fun _ => by split_ifs <;> norm_num) Summable.of_finite).2
  rw [hmap, treeEvent, ← biasedLocalPMF_prob_event Φ hT (Φ.solSet (freeOne Φ 𝒞 c₀ T))]
  unfold pmfProb pmfExp
  refine tsum_congr fun ω => ?_
  congr 1
  have hSub : violSetOfLocal Φ 𝒞 ω.1 ⊆ 𝒞 := Finset.filter_subset _ _
  have hchar : (c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
        canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) ↔
      (T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.1) (canonicalRejected Φ 𝒞 c₀ T)) := by
    rw [show (c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) ↔
        (violSetOfLocal Φ 𝒞 ω.1 ⊆ 𝒞 ∧ c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) from
        ⟨fun h => ⟨hSub, h⟩, fun h => h.2⟩, canonicalTree_eq_iff Φ hT]
    constructor
    · rintro ⟨S, hS, hEq⟩
      refine ⟨hEq ▸ Finset.subset_union_right, ?_⟩
      rw [hEq, Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_left.mpr fun c hcS hcR =>
          (Finset.mem_sdiff.mp (hS hcS)).2 (Finset.mem_union_right _ hcR), ?_⟩
      have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
      simpa [canonicalTree_fixed_point Φ hT] using hspec.2.2.2.1
    · rintro ⟨hTsub, hdisj⟩
      refine ⟨violSetOfLocal Φ 𝒞 ω.1 \ T, ?_, (Finset.sdiff_union_of_subset hTsub).symm⟩
      intro c hc; rw [Finset.mem_sdiff] at hc
      exact Finset.mem_sdiff.mpr ⟨hSub hc.1, by simp [hc.2, Finset.disjoint_left.mp hdisj hc.1]⟩
  have hiff : (initialPropOutcome Φ 𝒞 c₀ ω).1 = some T ↔
      T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧
      Disjoint (violSetOfLocal Φ 𝒞 ω.1) (canonicalRejected Φ 𝒞 c₀ T) ∧
      completeAssign Φ T ω.1 ω.2 ∈ Φ.solSet (freeOne Φ 𝒞 c₀ T) := by
    dsimp [initialPropOutcome]
    split_ifs with h0 hcomp
    · simp only [Option.some.injEq]
      constructor
      · intro hEq; have ⟨h1, h2⟩ := hchar.mp ⟨h0, hEq⟩; exact ⟨h1, h2, hEq ▸ hcomp⟩
      · rintro ⟨h1, h2, _⟩; exact (hchar.mpr ⟨h1, h2⟩).2
    · simp only [false_iff]
      rintro ⟨h1, h2, h3⟩; exact hcomp ((hchar.mpr ⟨h1, h2⟩).2.symm ▸ h3)
    · simp only [false_iff]
      rintro ⟨h1, _, _⟩; exact h0 (h1 hT'.2.1)
  simp [hiff]

omit [∀ v, DecidableEq (Q v)] in
/-- **Eq. (40) & Eq. (41)**: expected tentative tree size `E[|T|] ≤ 2 p / (1 - 2 p D^2)` and
second moment `E[|T|^2] ≤ 24 p` under `biasedLocalPMF Φ`. -/
theorem biased_selectedTreeSize_moments (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D)
    (hD : 1 ≤ D) :
    pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
      2 * p / (1 - 2 * p * (D : ℝ) ^ 2) ∧
    pmfExp (biasedLocalPMF Φ) (fun ω => ((selectedTreeSize Φ 𝒞 c₀ ω : ℝ) ^ 2)) ≤
      24 * p := by
  classical
  have hp0 := hLLL.p_nonneg
  obtain ⟨hpΓ, _, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  change p * ((D : ℝ) + 1) ^ 2 < 1 / 10.87 at hpΓ
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  -- Raw probability of tentative tree `T`: `≤ (2 p)^{|T|}`!
  have hraw_le : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) ≤ (2 * p) ^ T.card := by
    intro T hT
    have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
    have hSub : ∀ ω : LocalSampleSpace V Q C, violSetOfLocal Φ 𝒞 ω.1 ⊆ 𝒞 :=
      fun _ => Finset.filter_subset _ _
    have heq : pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) =
        pmfProb (biasedLocalPMF Φ) (fun ω => T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧
          Disjoint (violSetOfLocal Φ 𝒞 ω.1) (canonicalRejected Φ 𝒞 c₀ T) ∧
          completeAssign Φ T ω.1 ω.2 ∈ (Finset.univ : Finset (Assignment V Q))) := by
      unfold pmfProb pmfExp
      refine tsum_congr fun ω => ?_; congr 1
      have hiff : (c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) ↔
          (T ⊆ violSetOfLocal Φ 𝒞 ω.1 ∧
            Disjoint (violSetOfLocal Φ 𝒞 ω.1) (canonicalRejected Φ 𝒞 c₀ T) ∧
            completeAssign Φ T ω.1 ω.2 ∈ (Finset.univ : Finset (Assignment V Q))) := by
        simp only [Finset.mem_univ, and_true]
        rw [show (c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
              canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) ↔
            (violSetOfLocal Φ 𝒞 ω.1 ⊆ 𝒞 ∧ c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
              canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) from
            ⟨fun h => ⟨hSub ω, h⟩, fun h => h.2⟩, canonicalTree_eq_iff Φ hT]
        constructor
        · rintro ⟨S, hS, hEq⟩
          refine ⟨hEq ▸ Finset.subset_union_right, ?_⟩
          rw [hEq, Finset.disjoint_union_left]
          refine ⟨Finset.disjoint_left.mpr fun c hcS hcR =>
              (Finset.mem_sdiff.mp (hS hcS)).2 (Finset.mem_union_right _ hcR), ?_⟩
          have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
          simpa [canonicalTree_fixed_point Φ hT] using hspec.2.2.2.1
        · rintro ⟨hTsub, hdisj⟩
          refine ⟨violSetOfLocal Φ 𝒞 ω.1 \ T, ?_,
            (Finset.sdiff_union_of_subset hTsub).symm⟩
          intro c hc; rw [Finset.mem_sdiff] at hc
          exact Finset.mem_sdiff.mpr
            ⟨hSub ω hc.1, by simp [hc.2, Finset.disjoint_left.mp hdisj hc.1]⟩
      simp [hiff]
    rw [heq, biasedLocalPMF_prob_event Φ hT Finset.univ, Finset.inter_univ,
      uniformProb_allViolSet_of_indep Φ hT'.1 hT'.2.2.2.1, ← Finset.prod_mul_distrib]
    have hR_le1 :
        ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T,
          (1 - Φ.violProb b) / (1 + Φ.violProb b) ≤ 1 := by
      calc ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b)
          ≤ ∏ _b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 : ℝ) := Finset.prod_le_prod₀
            (fun b _ => by
              have hb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
              have hb1 : Φ.violProb b ≤ 1 := by
                unfold CSPFormula.violProb uniformProb
                exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
              exact div_nonneg (by linarith) (by linarith))
            (fun b _ => by
              have hb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
              rw [div_le_one (by linarith)]; linarith)
        _ = 1 := by simp
    have hT_le :
        ∏ c ∈ T, Φ.violProb c * ((2 : ℝ) / (1 + Φ.violProb c)) ≤ (2 * p) ^ T.card := by
      calc ∏ c ∈ T, Φ.violProb c * ((2 : ℝ) / (1 + Φ.violProb c))
          ≤ ∏ _c ∈ T, (2 * p) := Finset.prod_le_prod₀
            (fun c _ => by
              have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
              exact mul_nonneg hc0 (div_nonneg (by norm_num) (by linarith)))
            (fun c hc => by
              have hpc := hLLL.violProb_le c (hT'.1 hc)
              have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
              have h1 : (2 : ℝ) / (1 + Φ.violProb c) ≤ 2 := by
                rw [div_le_iff₀ (by linarith)]; linarith
              nlinarith)
        _ = (2 * p) ^ T.card := by simp
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun c _ => by
      have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
      exact mul_nonneg hc0 (div_nonneg (by norm_num) (by linarith))) hR_le1).trans hT_le
  -- Decompose any function `f (selectedTreeSize ω)` vanishing at `0` over `T ∈ twoTrees`.
  have hsum_decomp : ∀ f : ℕ → ℝ, f 0 = 0 →
      pmfExp (biasedLocalPMF Φ) (fun ω => f (selectedTreeSize Φ 𝒞 c₀ ω)) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) * f T.card := by
    intro f hf0
    simp_rw [pmfProb_eq_pmfExp]; unfold pmfExp
    rw [tsum_fintype]
    simp_rw [tsum_fintype, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
    · set T₀ := canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)
      have hT₀ : T₀ ∈ Φ.twoTrees 𝒞 c₀ := canonicalTree_mem_twoTrees Φ hc₀ h0
      rw [Finset.sum_eq_single T₀]
      · simp [selectedTreeSize, h0, T₀]
      · intro T _ hne; simp [h0, T₀, hne.symm]
      · intro h; exact absurd hT₀ h
    · simp [selectedTreeSize, h0, hf0]
  have h2epD2 : 2 * Real.exp 1 * p * (D : ℝ) ^ 2 ≤ 1 / 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    have hcond := hLLL.lll; dsimp [CountingLLLCondition] at hcond
    have : Real.exp 1 * p * (D : ℝ) ^ 2 ≤ Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    linarith
  refine ⟨?_, ?_⟩
  · -- Eq. (40): deferred-decision bound `E[|T|] ≤ 2 p + 2 p D^2 E[|T|]`.
    have hcoord : ∀ c ∈ 𝒞.erase c₀,
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) =
        (2 * Φ.violProb c / (1 + Φ.violProb c)) *
          pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
      intro c hc
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      have hcC : c ∈ 𝒞 := (Finset.mem_erase.mp hc).2
      let e : LocalSampleSpace V Q C ≃
          Assignment V Q × ((∀ x : {x : C // x ≠ c}, Assignment V Q) × Assignment V Q) :=
        ((Equiv.piSplitAt c (fun _ : C => Assignment V Q)).prodCongr (Equiv.refl _)).trans
          (Equiv.prodAssoc _ _ _)
      let w_rest :
          ((∀ x : {x : C // x ≠ c}, Assignment V Q) × Assignment V Q) → ℝ := fun r =>
        (∏ x : {x : C // x ≠ c}, localExpWeight Φ x.1 (r.1 x)) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹
      have hwt_split : ∀ ω : LocalSampleSpace V Q C,
          (biasedLocalPMF Φ ω).toReal =
            localExpWeight Φ c (e ω).1 * w_rest (e ω).2 := fun ω => by
        simp only [biasedLocalPMF, PMF.ofFintype_apply]
        rw [ENNReal.toReal_ofReal
          (mul_nonneg (Finset.prod_nonneg fun x _ => localExpWeight_nonneg Φ x _)
            (by positivity))]
        have hprod : ∏ x : C, localExpWeight Φ x (ω.1 x) =
            localExpWeight Φ c (ω.1 c) *
              ∏ x : {x : C // x ≠ c}, localExpWeight Φ x.1 (ω.1 x.1) := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun x => localExpWeight Φ x (ω.1 x)) (Finset.mem_univ c)]
          congr 1
          exact Finset.prod_subtype (Finset.univ.erase c) (p := (· ≠ c))
            (fun x => by simp) (fun x => localExpWeight Φ x (ω.1 x))
        have he1 : (e ω).1 = ω.1 c := rfl
        have he2 : ∀ x, (e ω).2.1 x = ω.1 x.1 := fun _ => rfl
        rw [hprod, he1]; dsimp only [w_rest]; simp_rw [he2]; ring
      let P_rest :
          ((∀ x : {x : C // x ≠ c}, Assignment V Q) × Assignment V Q) → Prop := fun r =>
        let ω₀ := e.symm (Classical.arbitrary (Assignment V Q), r)
        c₀ ∈ violSetOfLocal Φ 𝒞 ω₀.1 ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω₀.1)
      have hindep_eval : ∀ (a : Assignment V Q) r,
          (c₀ ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 (e.symm (a, r)).1)) ↔
          P_rest r := by
        intro a r
        have hagree : ∀ x, x ≠ c →
            (x ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ↔
              x ∈ violSetOfLocal Φ 𝒞 (e.symm (Classical.arbitrary _, r)).1) := fun x hxc => by
          simp only [violSetOfLocal, Finset.mem_filter]
          have hv : (e.symm (a, r)).1 x = (e.symm (Classical.arbitrary _, r)).1 x := by
            simp [e, Equiv.piSplitAt_symm_apply, hxc]
          rw [hv]
        exact and_congr (hagree c₀ hne.symm) (mem_canonicalExamined_indep Φ 𝒞 _ _ hne hagree)
      have hmem_T : ∀ ω : LocalSampleSpace V Q C,
          (c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ↔
          (Φ.violates c (ω.1 c) = true ∧ c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := fun ω => by
        constructor
        · rintro ⟨h0, hT⟩
          have hspec := canonicalTreeState_spec Φ hc₀ h0
          exact ⟨(Finset.mem_filter.mp (hspec.2.2.2.2.2.1 hT)).2, h0,
            Finset.mem_union_left _ hT⟩
        · rintro ⟨hv, h0, hex⟩
          have hcS : c ∈ violSetOfLocal Φ 𝒞 ω.1 := Finset.mem_filter.mpr ⟨hcC, hv⟩
          have hspec := canonicalTreeState_spec Φ hc₀ h0
          rcases Finset.mem_union.mp hex with hT | hR
          · exact ⟨h0, hT⟩
          · exact absurd hcS (Finset.disjoint_left.mp hspec.2.2.2.2.2.2.1 hR)
      rw [pmfProb_eq_pmfExp, pmfProb_eq_pmfExp]; unfold pmfExp
      rw [tsum_fintype, tsum_fintype]
      have hL : ∑ ω : LocalSampleSpace V Q C, (biasedLocalPMF Φ ω).toReal *
            (if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
                c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)
              then (1 : ℝ) else 0) =
          (∑ a ∈ Φ.violSet c, localExpWeight Φ c a) *
            ∑ r ∈ Finset.univ.filter P_rest, w_rest r := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have hterm : ∀ a r,
            (biasedLocalPMF Φ (e.symm (a, r))).toReal *
              (if c₀ ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ∧
                  c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 (e.symm (a, r)).1)
                then (1 : ℝ) else 0) =
            (if a ∈ Φ.violSet c then localExpWeight Φ c a else 0) *
              (if P_rest r then w_rest r else 0) := fun a r => by
          rw [hwt_split, Equiv.apply_symm_apply]
          have ha : (e.symm (a, r)).1 c = a := by simp [e, Equiv.piSplitAt_symm_apply]
          have hviol : Φ.violates c a = true ↔ a ∈ Φ.violSet c := by
            simp [CSPFormula.violSet]
          simp only [hmem_T, hindep_eval, ha, hviol]
          by_cases ha' : a ∈ Φ.violSet c <;> by_cases hr' : P_rest r <;> simp [ha', hr']
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun a => a ∈ Φ.violSet c) = Φ.violSet c := by
          ext a; simp
        rw [hfilt]
      have hR : ∑ ω : LocalSampleSpace V Q C, (biasedLocalPMF Φ ω).toReal *
            (if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
                c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)
              then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.univ.filter P_rest, w_rest r := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have hterm : ∀ a r,
            (biasedLocalPMF Φ (e.symm (a, r))).toReal *
              (if c₀ ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ∧
                  c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 (e.symm (a, r)).1)
                then (1 : ℝ) else 0) =
            localExpWeight Φ c a * (if P_rest r then w_rest r else 0) := fun a r => by
          rw [hwt_split, Equiv.apply_symm_apply]
          simp only [hindep_eval]
          by_cases hr' : P_rest r <;> simp [hr']
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_localExpWeight, one_mul,
          ← Finset.sum_filter]
      rw [hL, hR, sum_localExpWeight_viol]
    have hpc0 : pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1) =
        2 * Φ.violProb c₀ / (1 + Φ.violProb c₀) := by
      let e : LocalSampleSpace V Q C ≃
          Assignment V Q × ((∀ x : {x : C // x ≠ c₀}, Assignment V Q) × Assignment V Q) :=
        ((Equiv.piSplitAt c₀ (fun _ : C => Assignment V Q)).prodCongr (Equiv.refl _)).trans
          (Equiv.prodAssoc _ _ _)
      rw [pmfProb_eq_pmfExp]; unfold pmfExp
      rw [tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ a r,
          (biasedLocalPMF Φ (e.symm (a, r))).toReal *
            (if c₀ ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 then (1 : ℝ) else 0) =
          (if a ∈ Φ.violSet c₀ then localExpWeight Φ c₀ a else 0) *
            ((∏ x : {x : C // x ≠ c₀}, localExpWeight Φ x.1 (r.1 x)) *
              (Fintype.card (Assignment V Q) : ℝ)⁻¹) := fun a r => by
        simp only [biasedLocalPMF, PMF.ofFintype_apply]
        rw [ENNReal.toReal_ofReal
          (mul_nonneg (Finset.prod_nonneg fun x _ => localExpWeight_nonneg Φ x _)
            (by positivity))]
        have ha : (e.symm (a, r)).1 c₀ = a := by simp [e, Equiv.piSplitAt_symm_apply]
        have hprod : ∏ x : C, localExpWeight Φ x ((e.symm (a, r)).1 x) =
            localExpWeight Φ c₀ a *
              ∏ x : {x : C // x ≠ c₀}, localExpWeight Φ x.1 (r.1 x) := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun x => localExpWeight Φ x ((e.symm (a, r)).1 x))
            (Finset.mem_univ c₀), ha]
          congr 1
          rw [Finset.prod_subtype (Finset.univ.erase c₀) (p := (· ≠ c₀)) (fun x => by simp)]
          refine Finset.prod_congr rfl fun x _ => ?_
          simp [e, Equiv.piSplitAt_symm_apply, x.2]
        have hmem :
            c₀ ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ↔ a ∈ Φ.violSet c₀ := by
          simp [violSetOfLocal, hc₀, ha, CSPFormula.violSet]
        rw [hprod]; simp only [hmem]
        by_cases ha' : a ∈ Φ.violSet c₀
        · simp only [ha', ↓reduceIte, mul_one]; ring
        · simp [ha']
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hrest1 :
          (∑ r : (∀ x : {x : C // x ≠ c₀}, Assignment V Q) × Assignment V Q,
            ∏ x : {x : C // x ≠ c₀}, localExpWeight Φ x.1 (r.1 x)) *
            (Fintype.card (Assignment V Q) : ℝ)⁻¹ = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (x : {x : C // x ≠ c₀}) a => localExpWeight Φ x.1 a)]
        simp_rw [sum_localExpWeight]
        rw [Finset.prod_const_one, mul_one, mul_inv_cancel₀ (ne_of_gt hQpos)]
      rw [hrest1, mul_one, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun a => a ∈ Φ.violSet c₀) = Φ.violSet c₀ := by
        ext a; simp
      rw [hfilt, sum_localExpWeight_viol]
    have hET_decomp :
        pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) =
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1) +
          ∑ c ∈ 𝒞.erase c₀,
            pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
              c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
      simp_rw [pmfProb_eq_pmfExp]; unfold pmfExp; simp_rw [tsum_fintype]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum, ← mul_add]
      congr 1
      by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
      · have hspec := canonicalTreeState_spec Φ hc₀ h0
        have hTsub : canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) ⊆ 𝒞 := hspec.2.1
        have hc0T : c₀ ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) := hspec.1
        simp only [selectedTreeSize, h0, ↓reduceIte, true_and, Finset.sum_boole]
        have hfilt :
            (𝒞.erase c₀).filter
              (fun c => c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) =
            (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).erase c₀ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hT⟩ => ⟨hne, hT⟩,
            fun ⟨hne, hT⟩ => ⟨⟨hne, hTsub hT⟩, hT⟩⟩
        rw [hfilt, Finset.card_erase_of_mem hc0T,
          Nat.cast_sub (Finset.card_pos.mpr ⟨c₀, hc0T⟩)]; ring
      · simp [selectedTreeSize, h0]
    have hEx_sum :
        ∑ c ∈ 𝒞.erase c₀,
          pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ≤
        (D : ℝ) ^ 2 *
          pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
      simp_rw [pmfProb_eq_pmfExp]; unfold pmfExp; simp_rw [tsum_fintype]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
      · simp only [selectedTreeSize, h0, ↓reduceIte, true_and, Finset.sum_boole]
        set S := violSetOfLocal Φ 𝒞 ω.1
        set T := canonicalTree Φ 𝒞 c₀ S
        set R := canonicalRejected Φ 𝒞 c₀ S
        have hspec := canonicalTreeState_spec Φ hc₀ h0
        have hTmem : T ∈ Φ.twoTrees 𝒞 c₀ := canonicalTree_mem_twoTrees Φ hc₀ h0
        have hdegG : ∀ u : C, (Φ.depGraph 𝒞).degree u ≤ D := fun u => by
          by_cases hu : u ∈ 𝒞
          · refine (Finset.card_le_card fun w hw => ?_).trans (hLLL.depDeg_le u hu)
            have hadj := ((Φ.depGraph 𝒞).mem_neighborFinset u w).mp hw
            exact Finset.mem_filter.mpr ⟨hadj.2.1, hadj⟩
          · have hemp : (Φ.depGraph 𝒞).neighborFinset u = ∅ := by
              ext w; rw [SimpleGraph.mem_neighborFinset]; simp [CSPFormula.depGraph, hu]
            simp [SimpleGraph.degree, hemp]
        have hfilt_sub :
            (𝒞.erase c₀).filter (fun c => c ∈ canonicalExamined Φ 𝒞 c₀ S) ⊆
            T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒞)).neighborFinset u) := by
          intro x hx
          have ⟨hxE, hxEx⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hxEx with hxT | hxR
          · have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hTmem
            have hreach : ((sqGraph (Φ.depGraph 𝒞)).induce (T : Set C)).Reachable
                ⟨x, hxT⟩ ⟨c₀, hT'.2.1⟩ := hT'.2.2.2.2 ⟨x, hxT⟩ ⟨c₀, hT'.2.1⟩
            obtain ⟨w⟩ := hreach
            cases w with
            | nil => exact absurd rfl (Finset.mem_erase.mp hxE).1
            | @cons _ u _ hadj _ =>
              exact Finset.mem_biUnion.mpr
                ⟨u.1, u.2, ((sqGraph (Φ.depGraph 𝒞)).mem_neighborFinset u.1 x).mpr hadj.symm⟩
          · rcases hspec.2.2.2.2.2.2.2.2.1 x hxR with ⟨u, hu, hadj⟩
            exact Finset.mem_biUnion.mpr
              ⟨u, hu, ((sqGraph (Φ.depGraph 𝒞)).mem_neighborFinset u x).mpr hadj.symm⟩
        have hnat :
            ((𝒞.erase c₀).filter (fun c => c ∈ canonicalExamined Φ 𝒞 c₀ S)).card ≤
            D ^ 2 * T.card := by
          calc _ ≤ (T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒞)).neighborFinset u)).card :=
                Finset.card_le_card hfilt_sub
            _ ≤ ∑ u ∈ T, ((sqGraph (Φ.depGraph 𝒞)).neighborFinset u).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ T, D ^ 2 := Finset.sum_le_sum fun u _ => sqGraph_degree_le _ hdegG u
            _ = D ^ 2 * T.card := by simp [mul_comm]
        exact_mod_cast hnat
      · simp [selectedTreeSize, h0]
    have h2p_bound :
        ∀ c ∈ 𝒞, 2 * Φ.violProb c / (1 + Φ.violProb c) ≤ 2 * p := fun c hcC => by
      have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
      have hpc := hLLL.violProb_le c hcC
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hET_ineq :
        pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
        2 * p + 2 * p * (D : ℝ) ^ 2 *
          pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
      have hsum_le : ∑ c ∈ 𝒞.erase c₀,
            pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
              c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ≤
          2 * p * ∑ c ∈ 𝒞.erase c₀,
            pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
              c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c hc => ?_
        rw [hcoord c hc]
        exact mul_le_mul_of_nonneg_right
          (h2p_bound c (Finset.mem_of_mem_erase hc)) (pmfProb_nonneg _ _)
      calc pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))
          = 2 * Φ.violProb c₀ / (1 + Φ.violProb c₀) + ∑ c ∈ 𝒞.erase c₀,
              pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
                c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
            rw [hET_decomp, hpc0]
        _ ≤ 2 * p + 2 * p * ∑ c ∈ 𝒞.erase c₀,
              pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
                c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) :=
            add_le_add (h2p_bound c₀ hc₀) hsum_le
        _ ≤ 2 * p + 2 * p * ((D : ℝ) ^ 2 *
              pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hEx_sum (by linarith))
        _ = 2 * p + 2 * p * (D : ℝ) ^ 2 *
              pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by ring
    have hden : 0 < 1 - 2 * p * (D : ℝ) ^ 2 := by
      have hD2 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hD2 hp0]
    rw [le_div_iff₀ hden]; nlinarith
  · -- Eq. (41): `E[|T|^2] ≤ 2 p * ∑_{t=1}^m t^2 (2 e p D^2)^{t - 1} ≤ 24 p`.
    rw [hsum_decomp (fun n => (n : ℝ) ^ 2) (by norm_num)]
    have h1 : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) = T) * (T.card : ℝ) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 𝒞.card,
          (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) *
            ((2 * p) ^ t * (t : ℝ) ^ 2) := by
      calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀, (2 * p) ^ T.card * (T.card : ℝ) ^ 2 :=
            Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_right (hraw_le T hT) (sq_nonneg _)
        _ = _ := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
              (t := Finset.Icc 1 𝒞.card)]
            · refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
                Finset.sum_const, nsmul_eq_mul]
            · intro T hT
              have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
              exact Finset.mem_Icc.mpr
                ⟨Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩, Finset.card_le_card hT'.1⟩
    have hsq_half : ∀ N : ℕ,
        ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) ≤ 12 := by
      suffices hclosed : ∀ N : ℕ,
          ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) =
          12 - (2 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 12) * (1 / 2 : ℝ) ^ N by
        intro N; rw [hclosed N]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      intro N; induction N with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
        push_cast; rw [pow_succ]; ring
    refine h1.trans ?_
    calc ∑ t ∈ Finset.Icc 1 𝒞.card,
            (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) *
              ((2 * p) ^ t * (t : ℝ) ^ 2)
        ≤ 2 * p *
            ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hcnt := card_twoTrees_size_le_exp Φ hLLL.depDeg_le c₀ ht1
          have hstep := mul_le_mul_of_nonneg_right hcnt
            (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * p) t) (sq_nonneg (t : ℝ)))
          refine hstep.trans ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
          simp only [Nat.add_sub_cancel]
          have heq : (Real.exp 1 * (D : ℝ) ^ 2) ^ m *
                ((2 * p) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ 2)) =
              2 * p * ((((m + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.exp 1 * p * (D : ℝ) ^ 2) ^ m) := by
            rw [pow_succ', mul_pow]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h2epD2 m) (sq_nonneg _)) (by linarith)
      _ ≤ 2 * p * 12 := mul_le_mul_of_nonneg_left (hsq_half 𝒞.card) (by linarith)
      _ = 24 * p := by ring

end ProposeAlgorithm

section ProposalChecks

variable {C : Type*}

/-- Predicate testing whether an `Option (Finset C)` is nonempty with even cardinality. -/
@[expose] def isNonemptyEven (opt : Option (Finset C)) : Bool :=
  match opt with
  | none => false
  | some T => decide (Even T.card)

/-- Two-proposal check (Check 3 of `𝒪_{T, c}`, `main.tex:2567-2571`):
draw `T' ~ μ`; if `none` pass (`false`), else draw independent `T'' ~ μ` and pass iff
exactly one of `T', T''` is nonempty and even. -/
@[expose] noncomputable def twoPropCheckPMF (μ : CostedPMF (Option (Finset C))) : CostedPMF Bool :=
  costBind μ fun opt₁ =>
    match opt₁ with
    | none => costPure false
    | some T₁ =>
      costMap 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂) μ

/-- Final check (Line 9 of Algorithm 5, `main.tex:2595-2597`):
draw `T' ~ μ` and fail (`true`) iff `T'` is nonempty and even. -/
@[expose] noncomputable def finalCheckPMF (μ : CostedPMF (Option (Finset C))) : CostedPMF Bool :=
  costMap 1 isNonemptyEven μ

end ProposalChecks

section LocalSatChecks

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Check 1 of `𝒪_{T, c}` (`main.tex:2563-2564`): with probability `1/2` pass immediately,
else run `localExpPMF Φ c` and fail iff violated. -/
@[expose] noncomputable def halfLocalSatPMF (Φ : CSPFormula V Q C) (c : C) : CostedPMF Bool :=
  (PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)).bind fun b =>
    if b then costPure false
    else (localExpPMF Φ c).map fun s => (Φ.violates c s.1, s.2.1, s.2.2 + 1)

/-- Check 2 of `𝒪_{T, c}` (`main.tex:2565-2566`): run `localExpPMF Φ b` and fail iff violated. -/
@[expose] noncomputable def localSatCheckPMF (Φ : CSPFormula V Q C) (b : C) : CostedPMF Bool :=
  (localExpPMF Φ b).map fun s => (Φ.violates b s.1, s.2.1, s.2.2 + 1)

/-- Exact pass probability and expected costs for Check 1 (`halfLocalSatPMF`). -/
lemma halfLocalSatPMF_spec (Φ : CSPFormula V Q C) (c : C) :
    pmfProb (halfLocalSatPMF Φ c) (fun z => z.1 = false) = (1 + Φ.violProb c)⁻¹ ∧
    Summable (fun z => (halfLocalSatPMF Φ c z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (halfLocalSatPMF Φ c) ≤ 1 ∧
    Summable (fun z => (halfLocalSatPMF Φ c z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (halfLocalSatPMF Φ c) ≤ 2 := by
  have hloc := localExpPMF_spec Φ c
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  let coinPMF : PMF Bool := PMF.ofFintype (fun _ : Bool => (1 / 2 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)
  let stepMap : Assignment V Q × ℕ × ℕ → Bool × ℕ × ℕ :=
    fun s => (Φ.violates c s.1, s.2.1, s.2.2 + 1)
  let μ₁ : CostedPMF Bool := (localExpPMF Φ c).map stepMap
  let K : Bool → CostedPMF Bool := fun b => if b then costPure false else μ₁
  have hdef : halfLocalSatPMF Φ c = coinPMF.bind K := rfl
  have hμ₁_p :
      pmfProb μ₁ (fun z => z.1 = false) = (1 - Φ.violProb c) / (1 + Φ.violProb c) := by
    rw [pmfProb_eq_pmfExp]
    change pmfExp ((localExpPMF Φ c).map stepMap) _ = _
    rw [(pmfExp_map_nonneg (localExpPMF Φ c) stepMap
      (f := fun z => if z.1 = false then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
      (Summable.of_nonneg_of_le (fun _ => by dsimp only [stepMap]; split_ifs <;> positivity)
        (fun x => by
          dsimp only [stepMap]
          have := pmf_toReal_nonneg (localExpPMF Φ c) x; split_ifs <;> linarith)
        (pmf_toReal_summable _))).2]
    have hsat : pmfExp (localExpPMF Φ c)
          ((fun z => if z.1 = false then (1 : ℝ) else 0) ∘ stepMap) =
        pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.1 = true) := by
      rw [pmfProb_eq_pmfExp]; unfold pmfExp; refine tsum_congr fun s => ?_
      simp only [Function.comp_apply, stepMap]
      congr 1
      by_cases h : Φ.satisfies c s.1 = true <;> simp [CSPFormula.violates, h]
    exact hsat.trans hloc.2.1
  have hμ₁_q := pmfExp_map_nonneg (localExpPMF Φ c) stepMap
    (f := fun z : Bool × ℕ × ℕ => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hloc.2.2.1
  have hsplit_t :
      (fun s : Assignment V Q × ℕ × ℕ => (localExpPMF Φ c s).toReal * ((s.2.2 + 1 : ℕ) : ℝ)) =
      fun s => (localExpPMF Φ c s).toReal * (s.2.2 : ℝ) + (localExpPMF Φ c s).toReal := by
    ext s; push_cast; ring
  have hμ₁_t_in : Summable (fun s : Assignment V Q × ℕ × ℕ =>
      (localExpPMF Φ c s).toReal * ((s.2.2 + 1 : ℕ) : ℝ)) := by
    rw [hsplit_t]; exact hloc.2.2.2.2.1.add (pmf_toReal_summable _)
  have hμ₁_t := pmfExp_map_nonneg (localExpPMF Φ c) stepMap
    (f := fun z : Bool × ℕ × ℕ => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hμ₁_t_in
  have hp_b := pmfExp_bind_nonneg coinPMF K
    (h := fun z => if z.1 = false then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
    (fun b => Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun x => by have := pmf_toReal_nonneg (K b) x; split_ifs <;> linarith)
      (pmf_toReal_summable _))
    Summable.of_finite
  have hq_b := pmfExp_bind_nonneg coinPMF K (h := fun z => (z.2.1 : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun b => by
      cases b
      · exact hμ₁_q.1
      · exact summable_of_ne_finset_zero (s := {(false, 0, 0)}) fun x hx => by
          simp [K, costPure, PMF.pure_apply, show x ≠ (false, 0, 0) by simpa using hx])
    Summable.of_finite
  have ht_b := pmfExp_bind_nonneg coinPMF K (h := fun z => (z.2.2 : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun b => by
      cases b
      · exact hμ₁_t.1
      · exact summable_of_ne_finset_zero (s := {(false, 0, 0)}) fun x hx => by
          simp [K, costPure, PMF.pure_apply, show x ≠ (false, 0, 0) by simpa using hx])
    Summable.of_finite
  have hhalf : ∀ b : Bool, (coinPMF b).toReal = 1 / 2 := fun _ => by simp [coinPMF]
  have hpure_p : pmfExp (costPure false) (fun z => if z.1 = false then (1 : ℝ) else 0) = 1 := by
    unfold pmfExp costPure
    rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
  have hpure_q : pmfExp (costPure false) (fun z => (z.2.1 : ℝ)) = 0 := by
    unfold pmfExp costPure
    rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
  have hpure_t : pmfExp (costPure false) (fun z => (z.2.2 : ℝ)) = 0 := by
    unfold pmfExp costPure
    rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
  refine ⟨?_, hq_b.1, ?_, ht_b.1, ?_⟩
  · rw [pmfProb_eq_pmfExp, hdef, hp_b.2, pmfExp, tsum_fintype, Fintype.sum_bool]
    simp only [K, ↓reduceIte, Bool.false_eq_true, hhalf, hpure_p]
    rw [← pmfProb_eq_pmfExp, hμ₁_p]
    have hne : 1 + Φ.violProb c ≠ 0 := by linarith
    field_simp; ring
  · change pmfExp (halfLocalSatPMF Φ c) _ ≤ 1
    rw [hdef, hq_b.2, pmfExp, tsum_fintype, Fintype.sum_bool]
    simp only [K, ↓reduceIte, Bool.false_eq_true, hhalf, hpure_q, mul_zero, zero_add]
    change (1 / 2) * pmfExp ((localExpPMF Φ c).map stepMap) _ ≤ 1
    rw [hμ₁_q.2]; change (1 / 2) * pmfExpQueries (localExpPMF Φ c) ≤ 1
    rw [hloc.2.2.2.1]
    have hinv : (1 / 2 : ℝ) * (2 / (1 + Φ.violProb c)) = (1 + Φ.violProb c)⁻¹ := by ring
    rw [hinv, inv_le_one₀ (by linarith)]; linarith
  · change pmfExp (halfLocalSatPMF Φ c) _ ≤ 2
    rw [hdef, ht_b.2, pmfExp, tsum_fintype, Fintype.sum_bool]
    simp only [K, ↓reduceIte, Bool.false_eq_true, hhalf, hpure_t, mul_zero, zero_add]
    change (1 / 2) * pmfExp ((localExpPMF Φ c).map stepMap) _ ≤ 2
    rw [hμ₁_t.2]; unfold pmfExp; simp only [Function.comp_apply, stepMap]
    rw [hsplit_t, hloc.2.2.2.2.1.tsum_add (pmf_toReal_summable _), pmf_toReal_tsum]
    change (1 / 2) * (pmfExpSteps (localExpPMF Φ c) + 1) ≤ 2
    rw [hloc.2.2.2.2.2]
    have hle : 2 / (1 + Φ.violProb c) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

/-- Exact pass probability and expected costs for Check 2 (`localSatCheckPMF`). -/
lemma localSatCheckPMF_spec (Φ : CSPFormula V Q C) (b : C) :
    pmfProb (localSatCheckPMF Φ b) (fun z => z.1 = false) =
      (1 - Φ.violProb b) / (1 + Φ.violProb b) ∧
    Summable (fun z => (localSatCheckPMF Φ b z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (localSatCheckPMF Φ b) ≤ 2 ∧
    Summable (fun z => (localSatCheckPMF Φ b z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (localSatCheckPMF Φ b) ≤ 3 := by
  have hloc := localExpPMF_spec Φ b
  have hp0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
  let stepMap : Assignment V Q × ℕ × ℕ → Bool × ℕ × ℕ :=
    fun s => (Φ.violates b s.1, s.2.1, s.2.2 + 1)
  have hdef : localSatCheckPMF Φ b = (localExpPMF Φ b).map stepMap := rfl
  have hq := pmfExp_map_nonneg (localExpPMF Φ b) stepMap
    (f := fun z : Bool × ℕ × ℕ => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hloc.2.2.1
  have hsplit_t :
      (fun s : Assignment V Q × ℕ × ℕ => (localExpPMF Φ b s).toReal * ((s.2.2 + 1 : ℕ) : ℝ)) =
      fun s => (localExpPMF Φ b s).toReal * (s.2.2 : ℝ) + (localExpPMF Φ b s).toReal := by
    ext s; push_cast; ring
  have ht_in : Summable (fun s : Assignment V Q × ℕ × ℕ =>
      (localExpPMF Φ b s).toReal * ((s.2.2 + 1 : ℕ) : ℝ)) := by
    rw [hsplit_t]; exact hloc.2.2.2.2.1.add (pmf_toReal_summable _)
  have ht := pmfExp_map_nonneg (localExpPMF Φ b) stepMap
    (f := fun z : Bool × ℕ × ℕ => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) ht_in
  refine ⟨?_, hq.1, ?_, ht.1, ?_⟩
  · rw [pmfProb_eq_pmfExp, hdef]
    rw [(pmfExp_map_nonneg (localExpPMF Φ b) stepMap
      (f := fun z => if z.1 = false then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
      (Summable.of_nonneg_of_le (fun _ => by dsimp only [stepMap]; split_ifs <;> positivity)
        (fun x => by
          dsimp only [stepMap]
          have := pmf_toReal_nonneg (localExpPMF Φ b) x; split_ifs <;> linarith)
        (pmf_toReal_summable _))).2]
    have hsat : pmfExp (localExpPMF Φ b)
          ((fun z => if z.1 = false then (1 : ℝ) else 0) ∘ stepMap) =
        pmfProb (localExpPMF Φ b) (fun s => Φ.satisfies b s.1 = true) := by
      rw [pmfProb_eq_pmfExp]; unfold pmfExp; refine tsum_congr fun s => ?_
      simp only [Function.comp_apply, stepMap]
      congr 1
      by_cases h : Φ.satisfies b s.1 = true <;> simp [CSPFormula.violates, h]
    exact hsat.trans hloc.2.1
  · change pmfExp (localSatCheckPMF Φ b) _ ≤ 2
    rw [hdef, hq.2]; change pmfExpQueries (localExpPMF Φ b) ≤ 2
    rw [hloc.2.2.2.1, div_le_iff₀ (by linarith)]; linarith
  · change pmfExp (localSatCheckPMF Φ b) _ ≤ 3
    rw [hdef, ht.2]; unfold pmfExp; simp only [Function.comp_apply, stepMap]
    rw [hsplit_t, hloc.2.2.2.2.1.tsum_add (pmf_toReal_summable _), pmf_toReal_tsum]
    change pmfExpSteps (localExpPMF Φ b) + 1 ≤ 3
    rw [hloc.2.2.2.2.2]
    have : 2 / (1 + Φ.violProb b) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

end LocalSatChecks

section ProposalCheckSpecs

variable {C : Type*}

/-- Exact pass probability and expected query/step costs for Check 3 (`twoPropCheckPMF`). -/
lemma twoPropCheckPMF_spec (μ : CostedPMF (Option (Finset C)))
    (hq : Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)))
    (ht : Summable (fun z => (μ z).toReal * (z.2.2 : ℝ))) :
    let W_ev := pmfProb μ (fun z => isNonemptyEven z.1 = true)
    let W_ne := pmfProb μ (fun z => z.1 ≠ none)
    let W_odd := W_ne - W_ev
    pmfProb (twoPropCheckPMF μ) (fun z => z.1 = false) =
      (1 - (W_odd - W_ev)) * (1 - W_ev) ∧
    Summable (fun z => (twoPropCheckPMF μ z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (twoPropCheckPMF μ) = (1 + W_ne) * pmfExpQueries μ ∧
    Summable (fun z => (twoPropCheckPMF μ z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (twoPropCheckPMF μ) = (1 + W_ne) * pmfExpSteps μ + W_ne := by
  intro W_ev W_ne W_odd
  let stepMap (T₁ : Finset C) : Option (Finset C) × ℕ × ℕ → Bool × ℕ × ℕ :=
    fun z => (decide (Even T₁.card) == isNonemptyEven z.1, z.2.1, z.2.2 + 1)
  let K : Option (Finset C) → CostedPMF Bool := fun opt =>
    match opt with
    | none => costPure false
    | some T₁ => μ.map (stepMap T₁)
  let shift : Option (Finset C) × ℕ × ℕ → Bool × ℕ × ℕ → Bool × ℕ × ℕ :=
    fun s z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2)
  let f : Option (Finset C) × ℕ × ℕ → CostedPMF Bool := fun s => (K s.1).map (shift s)
  have hdef : twoPropCheckPMF μ = μ.bind f := rfl
  have hK_p : ∀ opt : Option (Finset C),
      pmfProb (K opt) (fun z => z.1 = false) =
      match opt with
      | none => 1
      | some T₁ => if Even T₁.card then 1 - W_ev else W_ev := fun opt => by
    cases opt with
    | none =>
      unfold K pmfProb pmfExp costPure
      rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    | some T₁ =>
      rw [pmfProb_eq_pmfExp]
      change pmfExp (μ.map (stepMap T₁)) _ = if Even T₁.card then 1 - W_ev else W_ev
      rw [(pmfExp_map_nonneg μ (stepMap T₁)
        (f := fun z => if z.1 = false then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
        (Summable.of_nonneg_of_le (fun _ => by dsimp only [stepMap]; split_ifs <;> positivity)
          (fun x => by
            dsimp only [stepMap]
            have := pmf_toReal_nonneg μ x; split_ifs <;> linarith)
          (pmf_toReal_summable _))).2]
      by_cases hev : Even T₁.card
      · simp only [hev, ↓reduceIte]
        have hcomp := pmfProb_compl μ (fun z => isNonemptyEven z.1 = true)
        have heq : pmfExp μ ((fun z => if z.1 = false then (1 : ℝ) else 0) ∘ stepMap T₁) =
            pmfProb μ (fun z => ¬(isNonemptyEven z.1 = true)) := by
          rw [pmfProb_eq_pmfExp]; unfold pmfExp; refine tsum_congr fun z => ?_
          simp only [Function.comp_apply, stepMap]
          congr 1
          by_cases h : isNonemptyEven z.1 = true <;> simp [hev, h]
        rw [heq]; linarith
      · simp only [hev, ↓reduceIte]
        dsimp only [W_ev]; rw [pmfProb_eq_pmfExp]; unfold pmfExp
        refine tsum_congr fun z => ?_
        simp only [Function.comp_apply, stepMap]
        congr 1
        by_cases h : isNonemptyEven z.1 = true <;> simp [hev, h]
  have hK_q : ∀ opt : Option (Finset C),
      Summable (fun z => (K opt z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (K opt) = if opt ≠ none then pmfExpQueries μ else 0 := fun opt => by
    cases opt with
    | none =>
      refine ⟨summable_of_ne_finset_zero (s := {(false, 0, 0)}) fun x hx => by
          simp [K, costPure, PMF.pure_apply, show x ≠ (false, 0, 0) by simpa using hx], ?_⟩
      unfold pmfExpQueries pmfExp K costPure
      rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    | some T₁ =>
      have hm := pmfExp_map_nonneg μ (stepMap T₁) (f := fun z : Bool × ℕ × ℕ => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) hq
      refine ⟨hm.1, ?_⟩
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      change pmfExp (μ.map (stepMap T₁)) _ = _
      rw [hm.2]; rfl
  have hK_t : ∀ opt : Option (Finset C),
      Summable (fun z => (K opt z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (K opt) = if opt ≠ none then pmfExpSteps μ + 1 else 0 := fun opt => by
    cases opt with
    | none =>
      refine ⟨summable_of_ne_finset_zero (s := {(false, 0, 0)}) fun x hx => by
          simp [K, costPure, PMF.pure_apply, show x ≠ (false, 0, 0) by simpa using hx], ?_⟩
      unfold pmfExpSteps pmfExp K costPure
      rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    | some T₁ =>
      have hsplit : (fun z : Option (Finset C) × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
          fun z => (μ z).toReal * (z.2.2 : ℝ) + (μ z).toReal := by ext z; push_cast; ring
      have hin : Summable (fun z : Option (Finset C) × ℕ × ℕ =>
          (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) := by
        rw [hsplit]; exact ht.add (pmf_toReal_summable μ)
      have hm := pmfExp_map_nonneg μ (stepMap T₁) (f := fun z : Bool × ℕ × ℕ => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) hin
      refine ⟨hm.1, ?_⟩
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      change pmfExp (μ.map (stepMap T₁)) _ = _
      rw [hm.2]; unfold pmfExpSteps pmfExp; simp only [Function.comp_apply, stepMap]
      rw [hsplit, ht.tsum_add (pmf_toReal_summable μ), pmf_toReal_tsum]
  have hp_in : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (f s z).toReal * (if z.1 = false then (1 : ℝ) else 0)) ∧
      pmfExp (f s) (fun z => if z.1 = false then (1 : ℝ) else 0) =
        pmfProb (K s.1) (fun z => z.1 = false) := fun s => by
    have hm := pmfExp_map_nonneg (K s.1) (shift s)
      (f := fun z => if z.1 = false then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
      (Summable.of_nonneg_of_le (fun _ => by dsimp only [shift]; split_ifs <;> positivity)
        (fun x => by
          dsimp only [shift]
          have := pmf_toReal_nonneg (K s.1) x; split_ifs <;> linarith)
        (pmf_toReal_summable _))
    refine ⟨hm.1, ?_⟩
    change pmfExp ((K s.1).map (shift s)) _ = _
    rw [hm.2, pmfProb_eq_pmfExp]; rfl
  have hp_b := pmfExp_bind_nonneg μ f (h := fun z => if z.1 = false then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num) (fun s => (hp_in s).1)
    (by
      simp_rw [(hp_in _).2]
      exact Summable.of_nonneg_of_le
        (fun s => mul_nonneg ENNReal.toReal_nonneg (pmfProb_nonneg _ _))
        (fun s => mul_le_of_le_one_right ENNReal.toReal_nonneg (pmfProb_le_one _ _))
        (pmf_toReal_summable μ))
  have hq_in : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (f s z).toReal * (z.2.1 : ℝ)) ∧
      pmfExp (f s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries (K s.1) := fun s => by
    have hsplit : (fun z : Bool × ℕ × ℕ => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
        fun z => (K s.1 z).toReal * (z.2.1 : ℝ) + (s.2.1 : ℝ) * (K s.1 z).toReal := by
      ext z; push_cast; ring
    have hin : Summable (fun z => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) := by
      rw [hsplit]; exact (hK_q s.1).1.add ((pmf_toReal_summable _).mul_left _)
    have hm := pmfExp_map_nonneg (K s.1) (shift s) (f := fun z : Bool × ℕ × ℕ => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) hin
    refine ⟨hm.1, ?_⟩
    change pmfExp ((K s.1).map (shift s)) _ = _
    rw [hm.2]; unfold pmfExpQueries pmfExp; simp only [Function.comp_apply, shift]
    rw [hsplit, (hK_q s.1).1.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
      pmf_toReal_tsum, mul_one]; ring
  have ht_in : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (f s z).toReal * (z.2.2 : ℝ)) ∧
      pmfExp (f s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + pmfExpSteps (K s.1) := fun s => by
    have hsplit : (fun z : Bool × ℕ × ℕ => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
        fun z => (K s.1 z).toReal * (z.2.2 : ℝ) + (s.2.2 : ℝ) * (K s.1 z).toReal := by
      ext z; push_cast; ring
    have hin : Summable (fun z => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) := by
      rw [hsplit]; exact (hK_t s.1).1.add ((pmf_toReal_summable _).mul_left _)
    have hm := pmfExp_map_nonneg (K s.1) (shift s) (f := fun z : Bool × ℕ × ℕ => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) hin
    refine ⟨hm.1, ?_⟩
    change pmfExp ((K s.1).map (shift s)) _ = _
    rw [hm.2]; unfold pmfExpSteps pmfExp; simp only [Function.comp_apply, shift]
    rw [hsplit, (hK_t s.1).1.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
      pmf_toReal_tsum, mul_one]; ring
  have hne_summ : Summable (fun s : Option (Finset C) × ℕ × ℕ =>
      (μ s).toReal * (if s.1 ≠ none then (1 : ℝ) else 0)) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun s => by have := pmf_toReal_nonneg μ s; split_ifs <;> linarith) (pmf_toReal_summable μ)
  have hev_summ : Summable (fun s : Option (Finset C) × ℕ × ℕ =>
      (μ s).toReal * (if isNonemptyEven s.1 = true then (1 : ℝ) else 0)) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun s => by have := pmf_toReal_nonneg μ s; split_ifs <;> linarith) (pmf_toReal_summable μ)
  have hq_split : (fun s : Option (Finset C) × ℕ × ℕ =>
        (μ s).toReal * ((s.2.1 : ℝ) + if s.1 ≠ none then pmfExpQueries μ else 0)) =
      fun s => (μ s).toReal * (s.2.1 : ℝ) + pmfExpQueries μ *
        ((μ s).toReal * (if s.1 ≠ none then (1 : ℝ) else 0)) := by ext s; split_ifs <;> ring
  have ht_split : (fun s : Option (Finset C) × ℕ × ℕ =>
        (μ s).toReal * ((s.2.2 : ℝ) + if s.1 ≠ none then pmfExpSteps μ + 1 else 0)) =
      fun s => (μ s).toReal * (s.2.2 : ℝ) + (pmfExpSteps μ + 1) *
        ((μ s).toReal * (if s.1 ≠ none then (1 : ℝ) else 0)) := by ext s; split_ifs <;> ring
  have hq_b := pmfExp_bind_nonneg μ f (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (hq_in s).1)
    (by simp_rw [(hq_in _).2, (hK_q _).2]; rw [hq_split]; exact hq.add (hne_summ.mul_left _))
  have ht_b := pmfExp_bind_nonneg μ f (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (ht_in s).1)
    (by simp_rw [(ht_in _).2, (hK_t _).2]; rw [ht_split]; exact ht.add (hne_summ.mul_left _))
  have hne_p : (∑' s, (μ s).toReal * (if s.1 ≠ none then (1 : ℝ) else 0)) = W_ne :=
    (pmfProb_eq_pmfExp μ _).symm
  have hev_p : (∑' s, (μ s).toReal * (if isNonemptyEven s.1 = true then (1 : ℝ) else 0)) = W_ev :=
    (pmfProb_eq_pmfExp μ _).symm
  refine ⟨?_, hq_b.1, ?_, ht_b.1, ?_⟩
  · rw [pmfProb_eq_pmfExp, hdef, hp_b.2]; simp_rw [(hp_in _).2, hK_p]; unfold pmfExp
    have hsplit : (fun s : Option (Finset C) × ℕ × ℕ => (μ s).toReal *
          (match s.1 with | none => 1 | some T₁ => if Even T₁.card then 1 - W_ev else W_ev)) =
        fun s => (μ s).toReal +
          (W_ev - 1) * ((μ s).toReal * (if s.1 ≠ none then (1 : ℝ) else 0)) +
          (1 - 2 * W_ev) *
            ((μ s).toReal * (if isNonemptyEven s.1 = true then (1 : ℝ) else 0)) := by
      ext s; cases s.1 with
      | none => simp [isNonemptyEven]
      | some T₁ =>
        by_cases h : Even T₁.card
        · simp only [isNonemptyEven, h, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
            decide_true]; ring
        · simp only [isNonemptyEven, h, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
            decide_false, Bool.false_eq_true]; ring
    rw [hsplit, ((pmf_toReal_summable μ).add (hne_summ.mul_left _)).tsum_add (hev_summ.mul_left _),
      (pmf_toReal_summable μ).tsum_add (hne_summ.mul_left _), tsum_mul_left, tsum_mul_left,
      pmf_toReal_tsum, hne_p, hev_p]
    dsimp [W_odd]; ring
  · change pmfExp (twoPropCheckPMF μ) _ = _
    rw [hdef, hq_b.2]; simp_rw [(hq_in _).2, (hK_q _).2]; unfold pmfExp
    rw [hq_split, hq.tsum_add (hne_summ.mul_left _), tsum_mul_left, hne_p]
    change pmfExpQueries μ + pmfExpQueries μ * W_ne = _; ring
  · change pmfExp (twoPropCheckPMF μ) _ = _
    rw [hdef, ht_b.2]; simp_rw [(ht_in _).2, (hK_t _).2]; unfold pmfExp
    rw [ht_split, ht.tsum_add (hne_summ.mul_left _), tsum_mul_left, hne_p]
    change pmfExpSteps μ + (pmfExpSteps μ + 1) * W_ne = _; ring

end ProposalCheckSpecs

end Papers.arxiv_2608_08616
