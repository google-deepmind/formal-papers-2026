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

public import Papers.arxiv_2608_08616.RandMargEst

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2.3 (Core): Expected Canonical 2-Tree Size (Eq. 33) and Efficiency (Lemma 5.7)

This module formalizes **Section 5.2.3** of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Examined constraint set and deferred-decision independence**: `canonicalExamined` (`T ∪ R`),
   `selectedTreeSize` (`|T|`), deferred-decision coordinate independence
   `mem_canonicalExamined_indep` (via `mem_canonicalTree_union_rejected_indep`), and the
   pointwise cardinality bound `card_canonicalExamined_erase_le` (`|(T ∪ R) \ {c₀}| ≤ D^2 |T|`).
2. **Expected canonical $2$-tree size (Eq. 33, `eq:single-tree-size`)**:
   `expected_selectedTreeSize_le`, proving `E[|T|] ≤ p_{c₀} / (1 - p D^2)`.
3. **Lemma 5.7 (`lem:random-marginal-estimate-efficiency`)**: `RandMargEstEfficiencySpec` and
   `randMargEstPMF_efficiency`, showing under **Condition 1.1** (`cond:sym-counting-LLL`,
   `4 e p (D + 1)^2 ≤ 1`) and **Remark 5.2** (`remark:efficient-implementation`) that the
   expected recursive branching factor is `β < 1/8` and **Algorithm 2** (`RandMargEst`,
   `randMargEstPMF`) makes at most `4` expected evaluation-oracle queries and at most
   `4 (k + 3)` expected time steps, uniformly across all subfamilies `𝒟 ⊆ 𝒞`, using
   **Lemma 5.4** (`lem:reciprocal-correctness`), **Lemma 5.6**
   (`lem:random-marginal-estimate-correctness`), and **Lemma 3.1** (`lem:marginal-bound`).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Examined Constraints and Deferred-Decision Independence -/

section CanonicalExamined

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Constraints examined by **Algorithm 1** (`Alg:gen-tree`): `T ∪ R`. -/
@[expose] def canonicalExamined (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C :=
  canonicalTree Φ 𝒞 c₀ 𝒟 ∪ canonicalRejected Φ 𝒞 c₀ 𝒟

/-- Tree size random variable `|T|` (`0` if `c₀` is satisfied by its initial assignment). -/
@[expose] def selectedTreeSize (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (ω : LocalSampleSpace V Q C) : ℕ :=
  if c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign then
    (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)).card
  else 0

/-- Deferred-decision coordinate independence: whether `c ≠ c₀` is examined by **Algorithm 1**
does not depend on whether `c ∈ 𝒟`. -/
lemma mem_canonicalExamined_indep (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ : Finset C) {c₀ c : C}
    (hne : c ≠ c₀) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂)) :
    c ∈ canonicalExamined Φ 𝒞 c₀ 𝒟₁ ↔ c ∈ canonicalExamined Φ 𝒞 c₀ 𝒟₂ :=
  mem_canonicalTree_union_rejected_indep Φ 𝒞 𝒟₁ 𝒟₂ hne hagree

end CanonicalExamined

private lemma depGraph_degree_le {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] [Fintype C] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) [DecidableRel (Φ.depGraph 𝒞).Adj] (u : C) :
    (Φ.depGraph 𝒞).degree u ≤ D := by
  by_cases hu : u ∈ 𝒞
  · have hle : ((Φ.depGraph 𝒞).neighborFinset u).card ≤ Φ.depDeg 𝒞 u := by
      unfold CSPFormula.depDeg
      refine Finset.card_le_card fun w hw => ?_
      have hadj := ((Φ.depGraph 𝒞).mem_neighborFinset u w).mp hw
      simp only [Finset.mem_filter]
      exact ⟨hadj.2.1, hadj⟩
    exact hle.trans (hD u hu)
  · have hemp : (Φ.depGraph 𝒞).neighborFinset u = ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [CSPFormula.depGraph, hu]
    simp [SimpleGraph.degree, hemp]

/-- Pointwise examined-set bound: whenever `c₀ ∈ 𝒞` and `c₀ ∈ S`, at most `D^2 * |T|` non-root
constraints are examined by **Algorithm 1** (`|(T ∪ R) \ {c₀}| ≤ D^2 |T|`). -/
lemma card_canonicalExamined_erase_le {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] [Finite C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 S : Finset C} {c₀ : C} {D : ℕ}
    (hc₀ : c₀ ∈ 𝒞) (h0 : c₀ ∈ S) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    ((canonicalExamined Φ 𝒞 c₀ S).erase c₀).card ≤ D ^ 2 * (canonicalTree Φ 𝒞 c₀ S).card := by
  classical
  have : Fintype C := Fintype.ofFinite C
  set T := canonicalTree Φ 𝒞 c₀ S
  set R := canonicalRejected Φ 𝒞 c₀ S
  have hTmem : T ∈ Φ.twoTrees 𝒞 c₀ := canonicalTree_mem_twoTrees Φ hc₀ h0
  have hspec := canonicalTreeState_spec Φ hc₀ h0
  have hdegG : ∀ u : C, (Φ.depGraph 𝒞).degree u ≤ D := depGraph_degree_le Φ hD
  have hsub : (T ∪ R).erase c₀ ⊆
      T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒞)).neighborFinset u) := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_union] at hx
    rcases hx with ⟨hne, hxT | hxR⟩
    · rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hTmem with ⟨_, hc₀T, hT_tree⟩
      obtain ⟨w⟩ := hT_tree.connected ⟨x, hxT⟩ ⟨c₀, hc₀T⟩
      cases w with
      | nil => exact absurd rfl hne
      | @cons _ u _ hadj _ =>
        exact Finset.mem_biUnion.mpr
          ⟨u.1, u.2, ((sqGraph (Φ.depGraph 𝒞)).mem_neighborFinset u.1 x).mpr hadj.symm⟩
    · rcases hspec.rejected_nbr x hxR with ⟨u, hu, hadj⟩
      exact Finset.mem_biUnion.mpr
        ⟨u, hu, ((sqGraph (Φ.depGraph 𝒞)).mem_neighborFinset u x).mpr hadj.symm⟩
  calc ((T ∪ R).erase c₀).card
      ≤ (T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒞)).neighborFinset u)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ T, ((sqGraph (Φ.depGraph 𝒞)).neighborFinset u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ T, D ^ 2 := Finset.sum_le_sum fun u _ => sqGraph_degree_le _ hdegG u
    _ = D ^ 2 * T.card := by simp [mul_comm]

/-! ### 2. Expected Canonical 2-Tree Size Bound (Eq. 33) -/

section ExpectedTreeSize

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

private def localSplitAtEquiv (c : C) :
    LocalSampleSpace V Q C ≃
      Assignment V Q × (({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) :=
  (localSampleSpaceEquiv V Q C).trans
    (((Equiv.piSplitAt c (fun _ : C => Assignment V Q)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

private lemma card_filter_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (P : β → Prop) (Q : γ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred fun x => P (e x).1 ∧ Q (e x).2] :
    (Finset.univ.filter (fun x : α => P (e x).1 ∧ Q (e x).2)).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hP, hQ⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
    rw [e.apply_symm_apply]
    exact ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] in
private lemma mem_canonicalTree_iff_violates_and_examined (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ c : C} (hc₀ : c₀ ∈ 𝒞) (hcC : c ∈ 𝒞) (ω : LocalSampleSpace V Q C) :
    (c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
      c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ↔
    (Φ.violates c (ω.localAssign c) = true ∧
      c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
      c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
  constructor
  · rintro ⟨h0, hT⟩
    have hspec := canonicalTreeState_spec Φ hc₀ h0
    have hcS : c ∈ violSetOfLocal Φ 𝒞 ω.localAssign := hspec.accepted_sub_D hT
    exact ⟨(Finset.mem_filter.mp hcS).2, h0, Finset.mem_union_left _ hT⟩
  · rintro ⟨hv, h0, hex⟩
    have hcS : c ∈ violSetOfLocal Φ 𝒞 ω.localAssign := Finset.mem_filter.mpr ⟨hcC, hv⟩
    have hspec := canonicalTreeState_spec Φ hc₀ h0
    rcases Finset.mem_union.mp hex with hT | hR
    · exact ⟨h0, hT⟩
    · exact absurd hcS (Finset.disjoint_left.mp hspec.disjoint_rejected_D hR)

private lemma prob_mem_canonicalTree_eq_violProb_mul_examined (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ c : C} (hc₀ : c₀ ∈ 𝒞) (hc : c ∈ 𝒞.erase c₀) :
    pmfProb (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
    Φ.violProb c * pmfProb (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
  classical
  have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
  have hcC : c ∈ 𝒞 := (Finset.mem_erase.mp hc).2
  let e := localSplitAtEquiv (V := V) (Q := Q) c
  let P_rest : (({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) → Prop := fun r =>
    let ω₀ := e.symm (Classical.arbitrary (Assignment V Q), r)
    c₀ ∈ violSetOfLocal Φ 𝒞 ω₀.localAssign ∧
      c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω₀.localAssign)
  have hindep : ∀ ω : LocalSampleSpace V Q C,
      (c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ↔ P_rest (e ω).2 := by
    intro ω
    have hagree : ∀ x, x ≠ c →
        (x ∈ violSetOfLocal Φ 𝒞 ω.localAssign ↔
          x ∈ violSetOfLocal Φ 𝒞 (e.symm (Classical.arbitrary _, (e ω).2)).localAssign) := by
      intro x hxc
      have hval : (e.symm (Classical.arbitrary _, (e ω).2)).localAssign x = ω.localAssign x := by
        have h1 : (e.symm (Classical.arbitrary _, (e ω).2)).localAssign x =
            (e.symm ((e ω).1, (e ω).2)).localAssign x := by
          simp [e, localSplitAtEquiv, Equiv.piSplitAt_symm_apply, hxc]
        rw [h1, Prod.mk.eta, e.symm_apply_apply]
      simp only [violSetOfLocal, Finset.mem_filter, hval]
    exact and_congr (hagree c₀ hne.symm) (mem_canonicalExamined_indep Φ 𝒞 _ _ hne hagree)
  have hfilt_lhs : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        Φ.violates c (e ω).1 = true ∧ P_rest (e ω).2) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_canonicalTree_iff_violates_and_examined Φ hc₀ hcC ω).trans
      (and_congr Iff.rfl (hindep ω))
  have hfilt_rhs : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C => True ∧ P_rest (e ω).2) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hindep ω
  have hviol_eq : Finset.univ.filter (fun a : Assignment V Q => Φ.violates c a = true) =
      Φ.violSet c := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CSPFormula.violSet]
  rw [pmfProb_uniformOfFintype, pmfProb_uniformOfFintype, hfilt_lhs, hfilt_rhs,
    card_filter_equiv_prod e (fun a => Φ.violates c a = true) P_rest,
    card_filter_equiv_prod e (fun _ => True) P_rest, hviol_eq, Finset.filter_true, Finset.card_univ]
  push_cast
  unfold CSPFormula.violProb uniformProb
  have hA_ne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
  rw [div_mul_div_comm, mul_left_comm ((Φ.violSet c).card : ℝ), mul_div_mul_left _ _ hA_ne]

omit [LinearOrder C] in
private lemma prob_root_violated_eq (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) :
    pmfProb (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign) = Φ.violProb c₀ := by
  classical
  rw [pmfProb_uniformOfFintype]
  let Fset : C → Finset (Assignment V Q) := fun c => if c = c₀ then Φ.violSet c₀ else Finset.univ
  have heq : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign) =
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ c : C, ω.localAssign c ∈ Fset c) ∧
        ω.completion ∈ (Finset.univ : Finset (Assignment V Q))) := by
    ext ω
    simp only [violSetOfLocal, Finset.mem_filter, Finset.mem_univ, true_and, and_true, hc₀, Fset]
    refine ⟨fun hv c => ?_, fun hpi => ?_⟩
    · split_ifs with h
      · subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      · exact Finset.mem_univ _
    · have h := hpi c₀
      simp only [↓reduceIte] at h
      exact (Finset.mem_filter.mp h).2
  rw [heq, card_filter_localSampleSpace_product, card_localSampleSpace, Finset.card_univ]
  push_cast
  have hA_ne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
  rw [mul_div_mul_right _ _ hA_ne, ← Finset.prod_div_distrib, Finset.prod_eq_single c₀]
  · simp [Fset, CSPFormula.violProb, uniformProb]
  · intro c _ hne
    simp only [Fset, hne, ↓reduceIte, Finset.card_univ, div_self hA_ne]
  · intro h; exact absurd (Finset.mem_univ c₀) h

private lemma expected_selectedTreeSize_eq_sum_mem (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) :
    pmfExp (uniformPMF (LocalSampleSpace V Q C)) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) =
      pmfProb (uniformPMF (LocalSampleSpace V Q C))
        (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign) +
      ∑ c ∈ 𝒞.erase c₀,
        pmfProb (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
  classical
  rw [pmfExp_uniformOfFintype, pmfProb_uniformOfFintype]
  simp_rw [pmfProb_uniformOfFintype]
  rw [← Finset.sum_div, ← add_div]
  congr 1
  have hsum_ind : ∀ ω : LocalSampleSpace V Q C,
      (selectedTreeSize Φ 𝒞 c₀ ω : ℝ) =
      (if c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign then (1 : ℝ) else 0) +
        ∑ c ∈ 𝒞.erase c₀,
          (if c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
              c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) then (1 : ℝ) else 0) := by
    intro ω
    by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
    · have hspec := canonicalTreeState_spec Φ hc₀ h0
      simp only [selectedTreeSize, h0, ↓reduceIte, true_and, Finset.sum_boole]
      have hfilt : (𝒞.erase c₀).filter (fun c =>
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
          (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)).erase c₀ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, _⟩, hT⟩ => ⟨hne, hT⟩,
          fun ⟨hne, hT⟩ => ⟨⟨hne, hspec.accepted_sub hT⟩, hT⟩⟩
      rw [hfilt, Finset.card_erase_of_mem hspec.c0_mem,
        Nat.cast_sub (Finset.card_pos.mpr ⟨c₀, hspec.c0_mem⟩)]
      ring
    · simp [selectedTreeSize, h0]
  simp_rw [hsum_ind, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  simp [Finset.sum_boole]

private lemma sum_prob_canonicalExamined_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    ∑ c ∈ 𝒞.erase c₀,
      pmfProb (uniformPMF (LocalSampleSpace V Q C))
        (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ≤
    (D : ℝ) ^ 2 *
      pmfExp (uniformPMF (LocalSampleSpace V Q C))
        (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
  classical
  simp_rw [pmfProb_uniformOfFintype]
  rw [← Finset.sum_div, pmfExp_uniformOfFintype, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hswap : ∑ c ∈ 𝒞.erase c₀,
        ((Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign))).card : ℝ) =
      ∑ ω : LocalSampleSpace V Q C,
        if c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign then
          (((canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)).erase c₀).card : ℝ)
        else 0 := by
    have h1 : ∀ c ∈ 𝒞.erase c₀,
        ((Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign))).card : ℝ) =
        ∑ ω : LocalSampleSpace V Q C,
          if c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)
          then (1 : ℝ) else 0 := fun _ _ => by simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
    · simp only [h0, ↓reduceIte, true_and, Finset.sum_boole]
      congr 2; ext c
      have hspec := canonicalTreeState_spec Φ hc₀ h0
      have hsub : canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) ⊆ 𝒞 :=
        Finset.union_subset hspec.accepted_sub hspec.rejected_sub
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, _⟩, hx⟩ => ⟨hne, hx⟩, fun ⟨hne, hx⟩ => ⟨⟨hne, hsub hx⟩, hx⟩⟩
    · simp [h0]
  rw [hswap]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
  · simp only [selectedTreeSize, h0, ↓reduceIte]
    exact_mod_cast card_canonicalExamined_erase_le Φ hc₀ h0 hD
  · simp [selectedTreeSize, h0]

/-- **Eq. (33)** (`eq:single-tree-size`): expected size of the canonical $2$-tree selected in
**Algorithm 2** satisfies `E[|T|] ≤ p_{c₀} / (1 - p D^2)`. -/
theorem expected_selectedTreeSize_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒞)
    (hp : ∀ c ∈ 𝒞, Φ.violProb c ≤ p) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hpD2 : p * (D : ℝ) ^ 2 < 1) :
    pmfExp (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
    Φ.violProb c₀ / (1 - p * (D : ℝ) ^ 2) := by
  let U := uniformPMF (LocalSampleSpace V Q C)
  have hsum_le : ∑ c ∈ 𝒞.erase c₀,
        pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ≤
      p * ∑ c ∈ 𝒞.erase c₀,
        pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [prob_mem_canonicalTree_eq_violProb_mul_examined Φ hc₀ hc]
    exact mul_le_mul_of_nonneg_right (hp c (Finset.mem_of_mem_erase hc)) (pmfProb_nonneg _ _)
  have hET_le : pmfExp U (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
      Φ.violProb c₀ + p * (D : ℝ) ^ 2 * pmfExp U (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
    conv_lhs => rw [expected_selectedTreeSize_eq_sum_mem Φ hc₀, prob_root_violated_eq Φ hc₀]
    have hp0 : 0 ≤ p := (uniformProb_nonneg _).trans (hp c₀ hc₀)
    have hEx := sum_prob_canonicalExamined_le Φ hc₀ hD
    nlinarith [mul_le_mul_of_nonneg_left hEx hp0]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end ExpectedTreeSize

/-! ### 3. Efficiency of the Randomized Marginal Estimator (Lemma 5.7) -/

section Efficiency

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Uniform expected oracle-query and time-step guarantees for **Algorithm 2**
(`Alg:random-marginal-estimate`, `randMargEstPMF Φ 𝒟 c₀`) from **Lemma 5.7**
(`lem:random-marginal-estimate-efficiency`). -/
structure RandMargEstEfficiencySpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (k : ℕ) :
    Prop where
  /-- Expected evaluation-oracle queries are bounded uniformly by `4`. -/
  expQueries_le : pmfExpQueries (randMargEstPMF Φ 𝒟 c₀) ≤ 4
  /-- Expected time steps are bounded uniformly by `4 * (k + 3)`. -/
  expSteps_le : pmfExpSteps (randMargEstPMF Φ 𝒟 c₀) ≤ 4 * ((k : ℝ) + 3)

private structure EfficiencyConsts (p : ℝ) (D : ℕ) : Prop where
  p_mul_sq_lt : p * ((D : ℝ) + 1) ^ 2 < 1 / 10
  p_lt : p < 1 / 40
  p_mul_D2_lt : p * (D : ℝ) ^ 2 < 1 / 10
  beta_lt : p * ((D : ℝ) + 1) ^ 2 / ((1 - p) * (1 - p * (D : ℝ) ^ 2)) < 1 / 8
  frac_lt : p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) < 1 / 9

private lemma efficiency_consts {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) : EfficiencyConsts p D := by
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hcond : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hLLL
  have hpΓ_lt : p * ((D : ℝ) + 1) ^ 2 < 1 / 10 := by nlinarith
  have hp_lt : p < 1 / 40 := by nlinarith
  have hpD2_lt : p * (D : ℝ) ^ 2 < 1 / 10 := by nlinarith
  refine ⟨hpΓ_lt, hp_lt, hpD2_lt, ?_, ?_⟩
  · rw [div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

private lemma list_sum_map_le_const {α : Type*} (L : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ a ∈ L, f a ≤ B) : (L.map f).sum ≤ B * (L.length : ℝ) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a List.mem_cons_self
    have htl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    linarith

omit [∀ v, Nonempty (Q v)] [Fintype C] in
private lemma selectTreeOutcome_queries_le [Finite C] (Φ : CSPFormula V Q C) {𝒟 : Finset C}
    {c₀ : C} {D : ℕ} (hc₀ : c₀ ∈ 𝒟) (hD : ∀ c ∈ 𝒟, Φ.depDeg 𝒟 c ≤ D)
    (ω : LocalSampleSpace V Q C) :
    ((selectTreeOutcome Φ 𝒟 c₀ ω).queries : ℝ) ≤
      1 + ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ) := by
  dsimp only [selectTreeOutcome, selectedTreeSize]
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.localAssign
  · simp only [h0, ↓reduceIte]
    set S := violSetOfLocal Φ 𝒟 ω.localAssign
    set T := canonicalTree Φ 𝒟 c₀ S
    set R := canonicalRejected Φ 𝒟 c₀ S
    have hTmem : T ∈ Φ.twoTrees 𝒟 c₀ := canonicalTree_mem_twoTrees Φ hc₀ h0
    have hspec := canonicalTreeState_spec Φ hc₀ h0
    have hR_sub : R ⊆ (canonicalExamined Φ 𝒟 c₀ S).erase c₀ := fun r hr =>
      Finset.mem_erase.mpr
        ⟨fun heq => Finset.disjoint_right.mp hspec.disjoint_accepted_rejected hr
          (heq ▸ hspec.c0_mem), Finset.mem_union_right _ hr⟩
    have hR_le : R.card ≤ D ^ 2 * T.card :=
      (Finset.card_le_card hR_sub).trans (card_canonicalExamined_erase_le Φ hc₀ h0 hD)
    have hF_le : (freeOne Φ 𝒟 c₀ T).card + T.card ≤ D * T.card + 1 :=
      card_freeOne_add_le Φ hD hTmem
    have hnat : T.card + R.card + (freeOne Φ 𝒟 c₀ T).card ≤ 1 + (D + 1) ^ 2 * T.card := by
      nlinarith
    split_ifs <;> exact_mod_cast hnat
  · simp only [h0, ↓reduceIte]
    norm_num

private lemma selectTreePMF_expQueries_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {D : ℕ} (hc₀ : c₀ ∈ 𝒟) (hD : ∀ c ∈ 𝒟, Φ.depDeg 𝒟 c ≤ D) :
    pmfExpQueries (selectTreePMF Φ 𝒟 c₀) ≤
      1 + ((D : ℝ) + 1) ^ 2 *
        pmfExp (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
  let U := uniformPMF (LocalSampleSpace V Q C)
  have hmap := pmfExp_map_nonneg U (selectTreeOutcome Φ 𝒟 c₀)
    (f := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable
  rw [pmfExpQueries_def, selectTreePMF, hmap.2]
  calc pmfExp U ((fun z : CostedOutcome (Option (Finset C)) => (z.queries : ℝ)) ∘
          selectTreeOutcome Φ 𝒟 c₀)
      ≤ pmfExp U (fun ω => 1 + ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
        pmfExp_mono U (hasSum_fintype _).summable (hasSum_fintype _).summable
          (selectTreeOutcome_queries_le Φ hc₀ hD)
    _ = 1 + ((D : ℝ) + 1) ^ 2 * pmfExp U (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
        rw [pmfExp_add U (hasSum_fintype _).summable (hasSum_fintype _).summable,
          pmfExp_const, pmfExp_mul_left]

omit [∀ v, Nonempty (Q v)] [Fintype C] in
private lemma selectTreeOutcome_steps_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {D k : ℕ} (hD : ∀ c ∈ 𝒟, Φ.depDeg 𝒟 c ≤ D) (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    (ω : LocalSampleSpace V Q C) :
    ((selectTreeOutcome Φ 𝒟 c₀ ω).steps : ℝ) ≤
      ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ) := by
  have hmaxW : Φ.maxWidth 𝒟 ≤ k := Finset.sup_le hk
  have hmaxD : Φ.maxDepDeg 𝒟 ≤ D := Finset.sup_le hD
  dsimp only [selectTreeOutcome, selectedTreeSize]
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.localAssign
  · simp only [h0, ↓reduceIte]
    set T := canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.localAssign)
    have hnat : (Φ.maxWidth 𝒟 + 1) * ((Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card + 1) ≤
        (k + 1) + (k + 1) * (D + 1) ^ 2 * T.card := by
      have h1 : Φ.maxWidth 𝒟 + 1 ≤ k + 1 := Nat.add_le_add_right hmaxW 1
      have h2 : (Φ.maxDepDeg 𝒟 + 1) ^ 2 ≤ (D + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hmaxD 1) 2
      have h3 : (Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card + 1 ≤ (D + 1) ^ 2 * T.card + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1
      calc (Φ.maxWidth 𝒟 + 1) * ((Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card + 1)
          ≤ (k + 1) * ((D + 1) ^ 2 * T.card + 1) := Nat.mul_le_mul h1 h3
        _ = (k + 1) + (k + 1) * (D + 1) ^ 2 * T.card := by ring
    split_ifs <;> exact_mod_cast hnat
  · simp only [h0, ↓reduceIte, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma selectTreePMF_expSteps_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} (c₀ : C)
    {D k : ℕ} (hD : ∀ c ∈ 𝒟, Φ.depDeg 𝒟 c ≤ D) (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k) :
    pmfExpSteps (selectTreePMF Φ 𝒟 c₀) ≤
      ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 *
        pmfExp (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
  let U := uniformPMF (LocalSampleSpace V Q C)
  have hmap := pmfExp_map_nonneg U (selectTreeOutcome Φ 𝒟 c₀)
    (f := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable
  rw [pmfExpSteps_def, selectTreePMF, hmap.2]
  calc pmfExp U ((fun z : CostedOutcome (Option (Finset C)) => (z.steps : ℝ)) ∘
          selectTreeOutcome Φ 𝒟 c₀)
      ≤ pmfExp U (fun ω =>
          ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
        pmfExp_mono U (hasSum_fintype _).summable (hasSum_fintype _).summable
          (selectTreeOutcome_steps_le Φ hD hk)
    _ = ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 *
          pmfExp U (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
        rw [pmfExp_add U (hasSum_fintype _).summable (hasSum_fintype _).summable,
          pmfExp_const, pmfExp_mul_left]

private lemma sum_prob_selectTreePMF_mul_card_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) ≤
    pmfExp (uniformPMF (LocalSampleSpace V Q C)) (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
  let U := uniformPMF (LocalSampleSpace V Q C)
  let f : CostedOutcome (Option (Finset C)) → ℝ :=
    fun s => match s.val with | none => 0 | some T => (T.card : ℝ)
  have hmap := pmfExp_map_nonneg U (selectTreeOutcome Φ 𝒟 c₀) (f := f)
    (fun s => by dsimp only [f]; cases s.val <;> simp) (hasSum_fintype _).summable
  rw [← pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc₀ (fun T => (T.card : ℝ))]
  calc pmfExp (selectTreePMF Φ 𝒟 c₀) f
      = pmfExp U (f ∘ selectTreeOutcome Φ 𝒟 c₀) := hmap.2
    _ ≤ pmfExp U (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
        pmfExp_mono U (hasSum_fintype _).summable (hasSum_fintype _).summable fun ω => by
          dsimp only [Function.comp_apply, f, selectTreeOutcome, selectedTreeSize]
          split_ifs <;> simp

private lemma sum_prob_selectTreePMF_le_one (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (1 : ℝ) ≤ 1 := by
  have hsupp := selectTreePMF_support_finite Φ 𝒟 c₀
  rw [← pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc₀ (fun _ => (1 : ℝ))]
  calc pmfExp (selectTreePMF Φ 𝒟 c₀) (fun s => match s.val with | none => 0 | some _ => (1 : ℝ))
      ≤ pmfExp (selectTreePMF Φ 𝒟 c₀) (fun _ => (1 : ℝ)) :=
        pmfExp_mono _ (pmf_summable_of_finite_support hsupp _)
          ((pmf_toReal_summable _).mul_right 1) fun s => by cases s.val <;> norm_num
    _ = 1 := pmfExp_const _ 1

private structure RecipCostSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (d : C)
    (p : ℝ) (k : ℕ) : Prop where
  finite : HasFiniteMoments (recipSeriesPMF (randMargEstPMF Φ 𝒟 d))
  expQueries_le : pmfExpQueries (recipSeriesPMF (randMargEstPMF Φ 𝒟 d)) ≤ 4 / (1 - p)
  expSteps_le :
    pmfExpSteps (recipSeriesPMF (randMargEstPMF Φ 𝒟 d)) ≤
      (4 * ((k : ℝ) + 3) + 1) / (1 - p)

private lemma recip_cost_spec (Φ : CSPFormula V Q C) {𝒟 : Finset C} {d : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hC : EfficiencyConsts p D)
    (hd : d ∈ 𝒟) (hCorr : RandMargEstSpec Φ 𝒟 d) (hEff : RandMargEstEfficiencySpec Φ 𝒟 d k) :
    RecipCostSpec Φ 𝒟 d p k := by
  have hmb := Φ.marginalViolProb_bounds hLLL hd
  have hp_d : Φ.violProb d ≤ p := hLLL.violProb_le d hd
  have hp_lt := hC.p_lt
  have hτ_le : pmfNonzeroProb (randMargEstPMF Φ 𝒟 d) ≤ p := hCorr.nonzeroProb_le.trans hp_d
  have hrec := recipSeriesPMF_correctness (randMargEstPMF Φ 𝒟 d) hCorr.finite
    (by rw [hCorr.mean]; exact hmb.1)
    (by rw [hCorr.mean]; linarith [hmb.2])
    (hCorr.secondMoment_le.trans_lt (by linarith))
    (hτ_le.trans_lt (by linarith))
  refine ⟨hrec.finite, ?_, ?_⟩
  · rw [hrec.expQueries]
    exact (div_le_div_of_nonneg_right hEff.expQueries_le (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  · rw [hrec.expSteps]
    exact (div_le_div_of_nonneg_right (by linarith [hEff.expSteps_le]) (by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

private structure TreeCostSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (p : ℝ) (D k : ℕ) (T : Finset C) : Prop where
  finite : HasFiniteMoments (randMargEstTreePMF Φ 𝒟 c₀ T)
  expQueries_le :
    pmfExpQueries (randMargEstTreePMF Φ 𝒟 c₀ T) ≤
      ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) * (T.card : ℝ)
  expSteps_le :
    pmfExpSteps (randMargEstTreePMF Φ 𝒟 c₀ T) ≤
      2 + (4 * (D : ℝ) ^ 2 +
        ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * ((D : ℝ) + 1) ^ 2) * (T.card : ℝ)

private structure SingletonProdCostSpec (Φ : CSPFormula V Q C) (Rlist : List C) : Prop where
  finite : HasFiniteMoments (costProdList 1 (Rlist.map (singletonRecipPMF Φ)))
  expQueries_le :
    pmfExpQueries (costProdList 1 (Rlist.map (singletonRecipPMF Φ))) ≤
      (40 / 39 : ℝ) * (Rlist.length : ℝ)
  expSteps_le :
    pmfExpSteps (costProdList 1 (Rlist.map (singletonRecipPMF Φ))) ≤ 4 * (Rlist.length : ℝ)

omit [∀ v, DecidableEq (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C] in
private lemma singletonRecip_prod_cost_spec (Φ : CSPFormula V Q C) {Rlist : List C} {p : ℝ}
    (hp_lt : p < 1 / 40) (hviol : ∀ b ∈ Rlist, Φ.violProb b ≤ p) :
    SingletonProdCostSpec Φ Rlist := by
  have hmom : ∀ b ∈ Rlist,
      CostedMomentsEq (singletonRecipPMF Φ b) (1 - Φ.violProb b)⁻¹
        ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) (1 - Φ.violProb b)⁻¹
        (2 / (1 - Φ.violProb b)) := fun b hb =>
    singletonRecipPMF_moments Φ b ((hviol b hb).trans_lt (by linarith))
  have hprod := costProdList_moments 1 (Rlist.map (singletonRecipPMF Φ)) fun μ hμ => by
    rcases List.mem_map.mp hμ with ⟨b, hb, rfl⟩; exact (hmom b hb).finite
  refine ⟨hprod.finite, ?_, ?_⟩
  · rw [hprod.expQueries, List.map_map]
    exact list_sum_map_le_const Rlist (pmfExpQueries ∘ singletonRecipPMF Φ) (40 / 39)
      fun b hb => by
        have hpb := hviol b hb
        rw [Function.comp_apply, (hmom b hb).expQueries, inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
  · rw [hprod.expSteps, List.map_map, List.length_map, Nat.cast_one, mul_one]
    have hsum := list_sum_map_le_const Rlist (pmfExpSteps ∘ singletonRecipPMF Φ) 3 fun b hb => by
      have hpb := hviol b hb
      rw [Function.comp_apply, (hmom b hb).expSteps, div_le_iff₀ (by linarith)]; linarith
    linarith

private lemma randMargEstTreePMF_cost_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hC : EfficiencyConsts p D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hSub : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      RecipCostSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) p k) :
    TreeCostSpec Φ 𝒟 c₀ p D k T := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hp_lt := hC.p_lt
  set R := canonicalRejected Φ 𝒟 c₀ T
  set Rlist := R.sort (· ≤ ·)
  set Dlist := nbrTwoList Φ 𝒟 c₀ T
  have hR_sub : R ⊆ 𝒟 := (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  have hR_spec := singletonRecip_prod_cost_spec Φ hp_lt fun b hb =>
    hLLL.violProb_le b (hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb))
  let Drec : Fin Dlist.length → CostedPMF ℝ := fun i =>
    recipSeriesPMF (randMargEstPMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))
  have hrecD := costProdList_moments 1 ((List.finRange Dlist.length).map Drec) fun μ hμ => by
    rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩; exact (hSub i).finite
  have hmul := costMul_moments 1 hR_spec.finite hrecD.finite
  have hscale := costMap_scale_moments 1 ((-1 : ℝ) ^ (T.card - 1)) hmul.finite
  have hR_card : (Rlist.length : ℝ) ≤ (D : ℝ) ^ 2 * (T.card : ℝ) := by
    have hlen : Rlist.length = R.card := Finset.length_sort (· ≤ ·)
    rw [hlen]; exact_mod_cast card_canonicalRejected_le Φ hLLL.depDeg_le hT
  have hD_card : (Dlist.length : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
    exact_mod_cast nbrTwoList_length_le Φ hLLL.depDeg_le hT
  refine ⟨hscale.finite, ?_, ?_⟩
  · rw [randMargEstTreePMF, hscale.expQueries, hmul.expQueries, hrecD.expQueries, List.map_map]
    have hDsum := list_sum_map_le_const (List.finRange Dlist.length) (pmfExpQueries ∘ Drec)
      (4 / (1 - p)) fun i _ => (hSub i).expQueries_le
    rw [List.length_finRange] at hDsum
    have h1 := mul_le_mul_of_nonneg_left hR_card (by norm_num : (0 : ℝ) ≤ 40 / 39)
    have h2 := mul_le_mul_of_nonneg_left hD_card
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ 1 - p))
    rw [add_mul, mul_assoc, mul_assoc]; linarith [hR_spec.expQueries_le]
  · rw [randMargEstTreePMF, hscale.expSteps, hmul.expSteps, hrecD.expSteps, List.map_map,
      List.length_map, List.length_finRange, Nat.cast_one, mul_one]
    have hDsum := list_sum_map_le_const (List.finRange Dlist.length) (pmfExpSteps ∘ Drec)
      ((4 * ((k : ℝ) + 3) + 1) / (1 - p)) fun i _ => (hSub i).expSteps_le
    rw [List.length_finRange] at hDsum
    have h1_le : (1 : ℝ) ≤ 1 / (1 - p) := by
      rw [le_div_iff₀ (by linarith)]; linarith [hLLL.p_nonneg]
    have hmul1 : (Dlist.length : ℝ) ≤ (1 / (1 - p)) * (Dlist.length : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg (α := ℝ) Dlist.length)
    have hD_add : ((4 * ((k : ℝ) + 3) + 1) / (1 - p)) * (Dlist.length : ℝ) + (Dlist.length : ℝ) ≤
        ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * (Dlist.length : ℝ) := by
      have heq : ((4 * ((k : ℝ) + 3) + 1) / (1 - p)) * (Dlist.length : ℝ) +
          (1 / (1 - p)) * (Dlist.length : ℝ) =
          ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * (Dlist.length : ℝ) := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left hR_card (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := mul_le_mul_of_nonneg_left hD_card
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ) + 3) + 2) (by linarith : (0 : ℝ) ≤ 1 - p))
    rw [add_mul, mul_assoc, mul_assoc]; linarith [hR_spec.expSteps_le]

private lemma randMargEstCont_expQueries_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hp_lt : p < 1 / 40)
    (hTree : ∀ T ∈ Φ.twoTrees 𝒟 c₀, TreeCostSpec Φ 𝒟 c₀ p D k T) :
    pmfExp (selectTreePMF Φ 𝒟 c₀) (fun s => pmfExpQueries (randMargEstCont Φ 𝒟 c₀ s.val)) ≤
      ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) *
        pmfExp (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
  have hsum_eq := pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc₀
    (fun T => pmfExpQueries (randMargEstTreePMF Φ 𝒟 c₀ T))
  have hmatch : pmfExp (selectTreePMF Φ 𝒟 c₀)
        (fun s => pmfExpQueries (randMargEstCont Φ 𝒟 c₀ s.val)) =
      ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) *
          pmfExpQueries (randMargEstTreePMF Φ 𝒟 c₀ T) := by
    rw [← hsum_eq]
    refine pmfExp_congr_support _ fun s hs => ?_
    cases h1 : s.val with
    | none => exact (costPure_moments 0).expQueries
    | some T =>
      have hT : T ∈ Φ.twoTrees 𝒟 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
      simp only [randMargEstCont, hT, ↓reduceIte]
  rw [hmatch]
  set C_q : ℝ := (40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2
  calc ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) *
          pmfExpQueries (randMargEstTreePMF Φ 𝒟 c₀ T)
      ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (C_q * (T.card : ℝ)) :=
        Finset.sum_le_sum fun T hT =>
          mul_le_mul_of_nonneg_left (hTree T hT).expQueries_le (pmfProb_nonneg _ _)
    _ = C_q * ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ C_q * pmfExp (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
        have h1mp : (0 : ℝ) < 1 - p := by linarith
        exact mul_le_mul_of_nonneg_left (sum_prob_selectTreePMF_mul_card_le Φ hc₀) (by positivity)

private lemma randMargEstCont_expSteps_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hp_lt : p < 1 / 40)
    (hTree : ∀ T ∈ Φ.twoTrees 𝒟 c₀, TreeCostSpec Φ 𝒟 c₀ p D k T) :
    pmfExp (selectTreePMF Φ 𝒟 c₀) (fun s => pmfExpSteps (randMargEstCont Φ 𝒟 c₀ s.val)) ≤
      2 + (4 * (D : ℝ) ^ 2 + ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * ((D : ℝ) + 1) ^ 2) *
        pmfExp (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
  have hsum_eq := pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc₀
    (fun T => pmfExpSteps (randMargEstTreePMF Φ 𝒟 c₀ T))
  have hmatch : pmfExp (selectTreePMF Φ 𝒟 c₀)
        (fun s => pmfExpSteps (randMargEstCont Φ 𝒟 c₀ s.val)) =
      ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) *
          pmfExpSteps (randMargEstTreePMF Φ 𝒟 c₀ T) := by
    rw [← hsum_eq]
    refine pmfExp_congr_support _ fun s hs => ?_
    cases h1 : s.val with
    | none => exact (costPure_moments 0).expSteps
    | some T =>
      have hT : T ∈ Φ.twoTrees 𝒟 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
      simp only [randMargEstCont, hT, ↓reduceIte]
  rw [hmatch]
  set C_t : ℝ := 4 * (D : ℝ) ^ 2 + ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * ((D : ℝ) + 1) ^ 2
  calc ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) *
          pmfExpSteps (randMargEstTreePMF Φ 𝒟 c₀ T)
      ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (2 + C_t * (T.card : ℝ)) :=
        Finset.sum_le_sum fun T hT =>
          mul_le_mul_of_nonneg_left (hTree T hT).expSteps_le (pmfProb_nonneg _ _)
    _ = 2 * (∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (1 : ℝ)) +
        C_t * ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * 1 + C_t * pmfExp (uniformPMF (LocalSampleSpace V Q C))
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
        have h1mp : (0 : ℝ) < 1 - p := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left (sum_prob_selectTreePMF_le_one Φ hc₀)
            (by norm_num))
          (mul_le_mul_of_nonneg_left (sum_prob_selectTreePMF_mul_card_le Φ hc₀) (by positivity))
    _ = _ := by ring

private lemma efficiency_queries_arith {p ET : ℝ} {D : ℕ}
    (hC : EfficiencyConsts p D) (hET0 : 0 ≤ ET) (hET_le : ET ≤ p / (1 - p * (D : ℝ) ^ 2)) :
    (1 + ((D : ℝ) + 1) ^ 2 * ET) +
      ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) * ET ≤ 4 := by
  have hp_lt := hC.p_lt
  have hET_mul : ((D : ℝ) + 1) ^ 2 * ET ≤ p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left hET_le (sq_nonneg ((D : ℝ) + 1))).trans_eq (by ring)
  have hD2_mul : (D : ℝ) ^ 2 * ET ≤ p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) := by
    have h1 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact (mul_le_mul_of_nonneg_right h1 hET0).trans hET_mul
  have h4frac_lt : (4 / (1 - p)) * (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) < 1 / 2 := by
    have heq : (4 / (1 - p)) * (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) =
        4 * (p * ((D : ℝ) + 1) ^ 2 / ((1 - p) * (1 - p * (D : ℝ) ^ 2))) := by
      rw [div_mul_div_comm, mul_div_assoc]
    rw [heq]; linarith [hC.beta_lt]
  have h1 := mul_le_mul_of_nonneg_left hD2_mul (by norm_num : (0 : ℝ) ≤ 40 / 39)
  have h2 := mul_le_mul_of_nonneg_left hET_mul
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ 1 - p))
  linarith [hC.frac_lt]

private lemma efficiency_steps_arith {p ET : ℝ} {D k : ℕ}
    (hC : EfficiencyConsts p D) (hET0 : 0 ≤ ET) (hET_le : ET ≤ p / (1 - p * (D : ℝ) ^ 2)) :
    (((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * ET) +
      (2 + (4 * (D : ℝ) ^ 2 +
        ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * ((D : ℝ) + 1) ^ 2) * ET) ≤
      4 * ((k : ℝ) + 3) := by
  have hp_lt := hC.p_lt
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hET_mul : ((D : ℝ) + 1) ^ 2 * ET ≤ p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left hET_le (sq_nonneg ((D : ℝ) + 1))).trans_eq (by ring)
  have hD2_mul : (D : ℝ) ^ 2 * ET ≤ p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) := by
    have h1 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact (mul_le_mul_of_nonneg_right h1 hET0).trans hET_mul
  have hS1_bound : ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * ET ≤ ((k : ℝ) + 1) * (1 / 9) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hET_mul.trans hC.frac_lt.le) (by linarith)
  have hrec_bound : ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * (((D : ℝ) + 1) ^ 2 * ET) ≤
      (4 * ((k : ℝ) + 3) + 2) * (1 / 8) := by
    have h1 := mul_le_mul_of_nonneg_left hET_mul
      (div_nonneg (by linarith : (0 : ℝ) ≤ 4 * ((k : ℝ) + 3) + 2) (by linarith : (0 : ℝ) ≤ 1 - p))
    have heq : ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) *
        (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) =
        (4 * ((k : ℝ) + 3) + 2) *
          (p * ((D : ℝ) + 1) ^ 2 / ((1 - p) * (1 - p * (D : ℝ) ^ 2))) := by
      rw [div_mul_div_comm, mul_div_assoc]
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hC.beta_lt.le (by linarith))
  have hD2_bound := mul_le_mul_of_nonneg_left (hD2_mul.trans hC.frac_lt.le)
    (by norm_num : (0 : ℝ) ≤ 4)
  linarith

/-- **Lemma 5.7 (`lem:random-marginal-estimate-efficiency`)**:
under **Condition 1.1** (`cond:sym-counting-LLL`, `4 e p (D + 1)^2 ≤ 1`), for every subfamily
`𝒟 ⊆ 𝒞` with width `≤ k` and every `c₀ ∈ 𝒟`, **Algorithm 2** (`randMargEstPMF Φ 𝒟 c₀`) satisfies
`RandMargEstEfficiencySpec Φ 𝒟 c₀ k`: at most `4` expected evaluation-oracle queries and at most
`4 (k + 3)` expected time steps (uniformly across all subfamilies). -/
theorem randMargEstPMF_efficiency (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟, RandMargEstEfficiencySpec Φ 𝒟 c₀ k := by
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟, RandMargEstEfficiencySpec Φ 𝒟 c₀ k by
    intro 𝒟 h𝒟 c₀ hc₀; exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    have hC := efficiency_consts hLLL.p_nonneg hD hLLL.lll
    have hTree : ∀ T ∈ Φ.twoTrees 𝒟 c₀, TreeCostSpec Φ 𝒟 c₀ p D k T := fun T hT => by
      rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
      refine randMargEstTreePMF_cost_spec Φ hLLL_D hC hT fun i => ?_
      have hsub_i : nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1) ⊆ 𝒟 :=
        (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
      have hlt_i : (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)).card < n := by
        rw [← hcard]; exact nbrTwoPrefix_card_lt Φ hc₀T hT_sub (i.1 + 1)
      have hd_mem := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
      exact recip_cost_spec Φ (hLLL_D.mono hsub_i) hC hd_mem
        (randMargEstPMF_correctness Φ hLLL hD _ (hsub_i.trans h𝒟) _ hd_mem)
        (ih _ hlt_i _ (hsub_i.trans h𝒟) rfl _ hd_mem)
    have hK_all : ∀ s ∈ (selectTreePMF Φ 𝒟 c₀).support,
        HasFiniteMoments (randMargEstCont Φ 𝒟 c₀ s.val) := fun s hs => by
      cases h1 : s.val with
      | none => exact (costPure_moments 0).finite
      | some T =>
        have hT : T ∈ Φ.twoTrees 𝒟 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
        simp only [randMargEstCont, hT, ↓reduceIte]
        exact (hTree T hT).finite
    have hdef := randMargEstPMF_eq_costBind Φ hc₀
    have hbind := costBind_finite_moments (selectTreePMF Φ 𝒟 c₀)
      (selectTreePMF_support_finite Φ 𝒟 c₀) (randMargEstCont Φ 𝒟 c₀) hK_all
    have hET0 : 0 ≤ pmfExp (uniformPMF (LocalSampleSpace V Q C))
        (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
      pmfExp_nonneg _ fun _ => Nat.cast_nonneg _
    have hET_le : pmfExp (uniformPMF (LocalSampleSpace V Q C))
        (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) ≤ p / (1 - p * (D : ℝ) ^ 2) :=
      (expected_selectedTreeSize_le Φ hc₀ hLLL_D.violProb_le hLLL_D.depDeg_le
        (by linarith [hC.p_mul_D2_lt])).trans
        (div_le_div_of_nonneg_right (hLLL_D.violProb_le c₀ hc₀) (by linarith [hC.p_mul_D2_lt]))
    have hS1_q := selectTreePMF_expQueries_le Φ hc₀ hLLL_D.depDeg_le
    have hS1_t := selectTreePMF_expSteps_le Φ c₀ hLLL_D.depDeg_le fun c hc => hk c (h𝒟 hc)
    have hS2_q := randMargEstCont_expQueries_le Φ hc₀ hC.p_lt hTree
    have hS2_t := randMargEstCont_expSteps_le Φ hc₀ hC.p_lt hTree
    refine ⟨?_, ?_⟩
    · rw [hdef, hbind.expQueries]
      exact (add_le_add hS1_q hS2_q).trans (efficiency_queries_arith hC hET0 hET_le)
    · rw [hdef, hbind.expSteps]
      exact (add_le_add hS1_t hS2_t).trans (efficiency_steps_arith hC hET0 hET_le)

end Efficiency

end Papers.arxiv_2608_08616
