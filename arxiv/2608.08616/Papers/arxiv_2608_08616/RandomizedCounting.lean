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
public import Papers.arxiv_2608_08616.DeterministicCounting

import all Papers.arxiv_2608_08616.TwoTreeExpansion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2.3–5.3: Efficiency (Lemma 14) and Randomized Approximate Counting (Theorem 1.2)

This module completes Section 5 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Expected tree size (Eq. 33) and Lemma 14 (`lem:random-marginal-estimate-efficiency`)**:
   proves deferred-decision coordinate independence of the canonical extractor's examined set
   `T ∪ R`, derives `E[|T|] ≤ p_{c₀} / (1 - p D^2)`, shows the expected recursive branching
   factor is `β < 1/8`, and establishes uniform expected oracle-query (`≤ 4`) and step
   (`≤ 4 (k + 3)`) bounds for `randMargEstPMF`.
2. **Theorem 1.2 (`thm:fpras-counting-LLL`, Randomized Approximate Counting)**:
   constructs the untruncated batch-averaged product estimator `randCountUntruncPMF`
   (Eq. 34), proves exact mean `Z(𝒞)`, relative second moment `≤ exp(ε^2 / 20) < 1 + ε^2 / 16`,
   Chebyshev accuracy `≥ 15/16` (Eq. 35), and Markov cost truncation `randCountTruncPMF`
   achieving success probability `≥ 13/16 ≥ 3/4` with worst-case oracle-query and step bounds
   polynomial in `k, D` and `(n / ε)^2`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 0. Shared Private Helpers -/

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma summable_of_finite_support' {α : Type*} {g : α → ℝ} {S : Set α}
    (hS : S.Finite) (h : ∀ x, x ∉ S → g x = 0) : Summable g :=
  summable_of_ne_finset_zero (s := hS.toFinset) fun x hx =>
    h x (by simpa [Set.Finite.mem_toFinset] using hx)

private lemma pmf_eq_zero_of_notMem_support {α : Type*} {μ : PMF α} {x : α}
    (hx : x ∉ μ.support) : μ x = 0 := by
  rw [PMF.mem_support_iff, not_not] at hx; exact hx

private lemma card_sdiff_insert_union_lt {α : Type*} [DecidableEq α] {𝒞 T R : Finset α} {c : α}
    (hcC : c ∈ 𝒞) (hcR : c ∉ R) (hcT : c ∉ T) :
    (𝒞 \ (insert c T ∪ R)).card < (𝒞 \ (T ∪ R)).card := by
  have hmem : c ∈ 𝒞 \ (T ∪ R) := Finset.mem_sdiff.mpr ⟨hcC, by simp [hcR, hcT]⟩
  have heq : 𝒞 \ (insert c T ∪ R) = (𝒞 \ (T ∪ R)).erase c := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq]; exact Finset.card_erase_lt_of_mem hmem

private lemma list_sum_map_le_const {α : Type*} (L : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ a ∈ L, f a ≤ B) : (L.map f).sum ≤ B * (L.length : ℝ) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a List.mem_cons_self
    have htl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    linarith

open scoped Classical in
private lemma pmfProb_mono {α : Type*} (μ : PMF α) {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : pmfProb μ P ≤ pmfProb μ Q := by
  unfold pmfProb pmfExp
  have hs : ∀ R : α → Prop, Summable (fun x => (μ x).toReal * (if R x then (1 : ℝ) else 0)) :=
    fun R => Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun x => by have := pmf_toReal_nonneg μ x; split_ifs <;> linarith)
      (pmf_toReal_summable μ)
  refine (hs P).tsum_le_tsum (fun x => ?_) (hs Q)
  by_cases hP : P x
  · simp [hP, h x hP]
  · simp only [hP, ↓reduceIte, mul_zero]; split_ifs <;> positivity

open scoped Classical in
private lemma pmfProb_map {α β : Type*} (μ : PMF α) (g : α → β) (P : β → Prop) :
    pmfProb (μ.map g) P = pmfProb μ (fun x => P (g x)) := by
  unfold pmfProb
  exact (pmfExp_map_nonneg μ g (f := fun y => if P y then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
    (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun x => by have := pmf_toReal_nonneg μ x; split_ifs <;> linarith)
      (pmf_toReal_summable μ))).2

/-! ### 1. Deferred-Decision Tree Size Bound (Eq. 33) and Lemma 14 -/

section CanonicalExamined

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Constraints examined by Algorithm 1: `T ∪ R`. -/
@[expose] def canonicalExamined (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C :=
  canonicalTree Φ 𝒞 c₀ 𝒟 ∪ canonicalRejected Φ 𝒞 c₀ 𝒟

/-- Tree size random variable `|T|` (`0` if `c₀` is satisfied by its initial assignment). -/
@[expose] def selectedTreeSize (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (ω : LocalSampleSpace V Q C) : ℕ :=
  if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 then
    (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).card
  else 0

private lemma loop_subset_final (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C) (rev : List C) :
    T ∪ R ⊆ (canonicalTreeLoop Φ 𝒞 𝒟 T R rev).1 ∪ (canonicalTreeLoop Φ 𝒞 𝒟 T R rev).2.1 := by
  rw [canonicalTreeLoop.eq_1]
  by_cases h1 : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · simp only [h1, ↓reduceDIte]
    set a := (distTwoCandidates Φ 𝒞 T R).min' h1
    have ha := (mem_distTwoCandidates_iff Φ 𝒞 T R a).mp (Finset.min'_mem _ h1)
    by_cases haD : a ∈ 𝒟
    · simp only [haD, ↓reduceIte]
      have ih := loop_subset_final Φ 𝒞 𝒟 (insert a T) R (a :: rev)
      exact (Finset.union_subset_union_left (Finset.subset_insert _ _)).trans ih
    · simp only [haD, ↓reduceIte]
      have ih := loop_subset_final Φ 𝒞 𝒟 T (insert a R) (a :: rev)
      exact (Finset.union_subset_union_right (Finset.subset_insert _ _)).trans ih
  · simp only [h1, ↓reduceDIte]; exact Finset.Subset.refl _
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt ha.1 ha.2.1 ha.2.2.1
  · rw [Finset.union_comm T, Finset.union_comm T R]
    exact card_sdiff_insert_union_lt ha.1 ha.2.2.1 ha.2.1

private lemma mem_examined_loop_indep (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ T R : Finset C)
    (rev : List C) {c : C} (hc : c ∉ T ∪ R) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂)) :
    c ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).1 ∪ (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).2.1 ↔
      c ∈ (canonicalTreeLoop Φ 𝒞 𝒟₂ T R rev).1 ∪ (canonicalTreeLoop Φ 𝒞 𝒟₂ T R rev).2.1 := by
  conv_lhs => rw [canonicalTreeLoop.eq_1]
  conv_rhs => rw [canonicalTreeLoop.eq_1]
  by_cases h1 : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · simp only [h1, ↓reduceDIte]
    set a := (distTwoCandidates Φ 𝒞 T R).min' h1
    have ha := (mem_distTwoCandidates_iff Φ 𝒞 T R a).mp (Finset.min'_mem _ h1)
    by_cases hac : a = c
    · subst hac
      constructor <;> intro _ <;> split_ifs
      · exact loop_subset_final Φ 𝒞 𝒟₂ (insert a T) R (a :: rev)
          (Finset.mem_union_left _ (Finset.mem_insert_self a T))
      · exact loop_subset_final Φ 𝒞 𝒟₂ T (insert a R) (a :: rev)
          (Finset.mem_union_right _ (Finset.mem_insert_self a R))
      · exact loop_subset_final Φ 𝒞 𝒟₁ (insert a T) R (a :: rev)
          (Finset.mem_union_left _ (Finset.mem_insert_self a T))
      · exact loop_subset_final Φ 𝒞 𝒟₁ T (insert a R) (a :: rev)
          (Finset.mem_union_right _ (Finset.mem_insert_self a R))
    · have hiff := hagree a hac
      by_cases ha1 : a ∈ 𝒟₁
      · have ha2 : a ∈ 𝒟₂ := hiff.mp ha1
        simp only [ha1, ha2, ↓reduceIte]
        have hc' : c ∉ insert a T ∪ R := by
          rw [Finset.mem_union, Finset.mem_insert]; push Not
          exact ⟨⟨Ne.symm hac, (Finset.notMem_union.mp hc).1⟩, (Finset.notMem_union.mp hc).2⟩
        exact mem_examined_loop_indep Φ 𝒞 𝒟₁ 𝒟₂ (insert a T) R (a :: rev) hc' hagree
      · have ha2 : a ∉ 𝒟₂ := fun h => ha1 (hiff.mpr h)
        simp only [ha1, ha2, ↓reduceIte]
        have hc' : c ∉ T ∪ insert a R := by
          rw [Finset.mem_union, Finset.mem_insert]; push Not
          exact ⟨(Finset.notMem_union.mp hc).1, ⟨Ne.symm hac, (Finset.notMem_union.mp hc).2⟩⟩
        exact mem_examined_loop_indep Φ 𝒞 𝒟₁ 𝒟₂ T (insert a R) (a :: rev) hc' hagree
  · simp only [h1, ↓reduceDIte]
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt ha.1 ha.2.1 ha.2.2.1
  · rw [Finset.union_comm T, Finset.union_comm T R]
    exact card_sdiff_insert_union_lt ha.1 ha.2.2.1 ha.2.1

/-- Deferred-decision coordinate independence: whether `c ≠ c₀` is examined by Algorithm 1
does not depend on whether `c ∈ 𝒟`. -/
lemma mem_canonicalExamined_indep (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ : Finset C) {c₀ c : C}
    (hne : c ≠ c₀) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂)) :
    c ∈ canonicalExamined Φ 𝒞 c₀ 𝒟₁ ↔ c ∈ canonicalExamined Φ 𝒞 c₀ 𝒟₂ := by
  have hc : c ∉ ({c₀} : Finset C) ∪ ∅ := by simp [hne]
  exact mem_examined_loop_indep Φ 𝒞 𝒟₁ 𝒟₂ {c₀} ∅ [c₀] hc hagree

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
      ext w; rw [SimpleGraph.mem_neighborFinset]; simp [CSPFormula.depGraph, hu]
    simp [SimpleGraph.degree, hemp]

section ExpectedTreeSize

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- **Eq. (33)**: expected size of the canonical $2$-tree selected in Algorithm 2 satisfies
`E[|T|] ≤ p_{c₀} / (1 - p D^2)`. -/
theorem expected_selectedTreeSize_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒞)
    (hp : ∀ c ∈ 𝒞, Φ.violProb c ≤ p) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hpD2 : p * (D : ℝ) ^ 2 < 1) :
    pmfExp (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
    Φ.violProb c₀ / (1 - p * (D : ℝ) ^ 2) := by
  classical
  let U := uniformPMF (LocalSampleSpace V Q C)
  have hQne : (Fintype.card (LocalSampleSpace V Q C) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos (α := LocalSampleSpace V Q C))
  have hU_exp : ∀ f : LocalSampleSpace V Q C → ℝ,
      pmfExp U f = (∑ ω : LocalSampleSpace V Q C, f ω) /
        (Fintype.card (LocalSampleSpace V Q C) : ℝ) := fun f => by
    unfold pmfExp
    rw [tsum_fintype]
    have hmass : ∀ ω, (U ω).toReal = (Fintype.card (LocalSampleSpace V Q C) : ℝ)⁻¹ := fun ω => by
      simp [U, uniformPMF_apply, ENNReal.toReal_inv]
    simp_rw [hmass]
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hU_prob : ∀ (P : LocalSampleSpace V Q C → Prop) [DecidablePred P],
      pmfProb U P = ((Finset.univ.filter P).card : ℝ) /
        (Fintype.card (LocalSampleSpace V Q C) : ℝ) :=
    fun P _ => pmfProb_uniformOfFintype P
  -- Step 1: For every `c ∈ 𝒞.erase c₀`, `Pr[c₀ ∈ S ∧ c ∈ T] = p_c * Pr[c₀ ∈ S ∧ c ∈ examined]`.
  have hcoord : ∀ c ∈ 𝒞.erase c₀,
      pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) =
      Φ.violProb c * pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
    intro c hc
    have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    have hcC : c ∈ 𝒞 := (Finset.mem_erase.mp hc).2
    rw [hU_prob, hU_prob]
    -- Split `LocalSampleSpace` into `(σ c)` and the remaining coordinates.
    let e : LocalSampleSpace V Q C ≃
        Assignment V Q × ((∀ x : {x : C // x ≠ c}, Assignment V Q) × Assignment V Q) :=
      ((Equiv.piSplitAt c (fun _ : C => Assignment V Q)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _)
    let P_rest : ((∀ x : {x : C // x ≠ c}, Assignment V Q) × Assignment V Q) → Prop :=
      fun r =>
        let ω₀ := e.symm (Classical.arbitrary (Assignment V Q), r)
        c₀ ∈ violSetOfLocal Φ 𝒞 ω₀.1 ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω₀.1)
    have hindep_eval : ∀ (a : Assignment V Q)
        (r : (∀ x : {x : C // x ≠ c}, Assignment V Q) × Assignment V Q),
        (c₀ ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 (e.symm (a, r)).1)) ↔ P_rest r := by
      intro a r
      have hagree : ∀ x, x ≠ c →
          (x ∈ violSetOfLocal Φ 𝒞 (e.symm (a, r)).1 ↔
            x ∈ violSetOfLocal Φ 𝒞 (e.symm (Classical.arbitrary _, r)).1) := by
        intro x hxc
        simp only [violSetOfLocal, Finset.mem_filter]
        have hval : (e.symm (a, r)).1 x = (e.symm (Classical.arbitrary _, r)).1 x := by
          simp [e, Equiv.piSplitAt_symm_apply, hxc]
        rw [hval]
      exact and_congr (hagree c₀ hne.symm) (mem_canonicalExamined_indep Φ 𝒞 _ _ hne hagree)
    have hmem_T : ∀ ω : LocalSampleSpace V Q C,
        (c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧ c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ↔
        (Φ.violates c (ω.1 c) = true ∧
          c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
      intro ω
      constructor
      · rintro ⟨h0, hT⟩
        have hspec := canonicalTreeState_spec Φ hc₀ h0
        have hcS : c ∈ violSetOfLocal Φ 𝒞 ω.1 := hspec.2.2.2.2.2.1 hT
        exact ⟨(Finset.mem_filter.mp hcS).2, h0, Finset.mem_union_left _ hT⟩
      · rintro ⟨hv, h0, hex⟩
        have hcS : c ∈ violSetOfLocal Φ 𝒞 ω.1 := Finset.mem_filter.mpr ⟨hcC, hv⟩
        have hspec := canonicalTreeState_spec Φ hc₀ h0
        rcases Finset.mem_union.mp hex with hT | hR
        · exact ⟨h0, hT⟩
        · exact absurd hcS (Finset.disjoint_left.mp hspec.2.2.2.2.2.2.1 hR)
    -- Compute both filtered cardinalities via `e`.
    let S_rest := Finset.univ.filter P_rest
    have hcard_lhs : (Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1))).card =
        (Φ.violSet c).card * S_rest.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro ω hω
        have h := (hmem_T ω).mp (Finset.mem_filter.mp hω).2
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · have he1 : (e ω).1 = ω.1 c := rfl
          rw [he1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
        · have h' := (hindep_eval (e ω).1 (e ω).2).mp
          have hωeq : e.symm ((e ω).1, (e ω).2) = ω := e.symm_apply_apply ω
          rw [hωeq] at h'; exact h' h.2
      · intro ⟨a, r⟩ har
        rw [Finset.mem_product] at har
        refine ⟨e.symm (a, r), ?_, e.apply_symm_apply _⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hmem_T _).mpr ⟨?_, (hindep_eval a r).mpr
          (Finset.mem_filter.mp har.2).2⟩⟩
        have ha : (e.symm (a, r)).1 c = a := by simp [e, Equiv.piSplitAt_symm_apply]
        rw [ha]; exact (Finset.mem_filter.mp har.1).2
    have hcard_rhs : (Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1))).card =
        Fintype.card (Assignment V Q) * S_rest.card := by
      rw [← Finset.card_univ (α := Assignment V Q), ← Finset.card_product]
      refine Finset.card_bij (fun ω _ => e ω) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro ω hω
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have h' := (hindep_eval (e ω).1 (e ω).2).mp
        have hωeq : e.symm ((e ω).1, (e ω).2) = ω := e.symm_apply_apply ω
        rw [hωeq] at h'; exact h' (Finset.mem_filter.mp hω).2
      · intro ⟨a, r⟩ har
        rw [Finset.mem_product] at har
        refine ⟨e.symm (a, r), ?_, e.apply_symm_apply _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hindep_eval a r).mpr (Finset.mem_filter.mp har.2).2⟩
    rw [hcard_lhs, hcard_rhs]
    push_cast
    unfold CSPFormula.violProb uniformProb
    have hA_ne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
    field_simp [hA_ne, hQne]
  -- Step 2: Pointwise bound `|(canonicalExamined Φ 𝒞 c₀ S).erase c₀| ≤ D^2 * |T|`.
  have hex_card : ∀ ω : LocalSampleSpace V Q C, c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 →
      ((canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).erase c₀).card ≤
        D ^ 2 * (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).card := by
    intro ω h0
    set S := violSetOfLocal Φ 𝒞 ω.1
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
      · -- `T` is connected in `G^2(𝒞)` with `c₀ ∈ T`, so `x ≠ c₀` has a `G^2`-neighbor in `T`.
        have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hTmem
        have hreach : ((sqGraph (Φ.depGraph 𝒞)).induce (T : Set C)).Reachable
            ⟨x, hxT⟩ ⟨c₀, hT'.2.1⟩ := hT'.2.2.2.2 ⟨x, hxT⟩ ⟨c₀, hT'.2.1⟩
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => exact absurd rfl hne
        | @cons _ u _ hadj _ =>
          exact Finset.mem_biUnion.mpr
            ⟨u.1, u.2, ((sqGraph (Φ.depGraph 𝒞)).mem_neighborFinset u.1 x).mpr hadj.symm⟩
      · rcases hspec.2.2.2.2.2.2.2.2.1 x hxR with ⟨u, hu, hadj⟩
        exact Finset.mem_biUnion.mpr
          ⟨u, hu, ((sqGraph (Φ.depGraph 𝒞)).mem_neighborFinset u x).mpr hadj.symm⟩
    calc ((T ∪ R).erase c₀).card
        ≤ (T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒞)).neighborFinset u)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ T, ((sqGraph (Φ.depGraph 𝒞)).neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T, D ^ 2 := Finset.sum_le_sum fun u _ => sqGraph_degree_le _ hdegG u
      _ = D ^ 2 * T.card := by simp [mul_comm]
  -- Step 3: Sum over `c ∈ 𝒞.erase c₀` to get `E[|T|] ≤ p_{c₀} + p D^2 E[|T|]`.
  have hpc0_eq : pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1) = Φ.violProb c₀ := by
    rw [hU_prob]
    let Fset : C → Finset (Assignment V Q) := fun c =>
      if c = c₀ then Φ.violSet c₀ else Finset.univ
    have heq : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          c₀ ∈ violSetOfLocal Φ 𝒞 ω.1) =
        (Fintype.piFinset Fset) ×ˢ (Finset.univ : Finset (Assignment V Q)) := by
      ext ⟨σ, τ⟩
      simp only [violSetOfLocal, Finset.mem_filter, Finset.mem_univ, true_and, hc₀,
        Finset.mem_product, and_true, Fintype.mem_piFinset, Fset]
      constructor
      · intro hv c; split_ifs with h
        · subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        · exact Finset.mem_univ _
      · intro hpi; have h := hpi c₀; simp only [↓reduceIte] at h
        exact (Finset.mem_filter.mp h).2
    rw [heq, Finset.card_product, Fintype.card_piFinset, Finset.card_univ]
    have htot : Fintype.card (LocalSampleSpace V Q C) =
        (∏ _c : C, Fintype.card (Assignment V Q)) * Fintype.card (Assignment V Q) := by
      simp [LocalSampleSpace, Fintype.card_prod]
    rw [htot]; push_cast
    have hA_ne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
    rw [mul_div_mul_right _ _ hA_ne, ← Finset.prod_div_distrib, Finset.prod_eq_single c₀]
    · simp [Fset, CSPFormula.violProb, uniformProb]
    · intro c _ hne; simp only [Fset, hne, ↓reduceIte, Finset.card_univ, div_self hA_ne]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  have hET_decomp :
      pmfExp U (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) =
      pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1) +
        ∑ c ∈ 𝒞.erase c₀,
          pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
    rw [hU_exp]
    simp_rw [hU_prob]
    rw [← Finset.sum_div, ← add_div]
    congr 1
    have hsum_ind : ∀ ω : LocalSampleSpace V Q C,
        (selectedTreeSize Φ 𝒞 c₀ ω : ℝ) =
        (if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 then (1 : ℝ) else 0) +
          ∑ c ∈ 𝒞.erase c₀,
            (if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
                c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) then (1 : ℝ) else 0) := by
      intro ω
      by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
      · have hspec := canonicalTreeState_spec Φ hc₀ h0
        have hc0T : c₀ ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) := hspec.1
        have hTsub : canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) ⊆ 𝒞 := hspec.2.1
        simp only [selectedTreeSize, h0, ↓reduceIte, true_and]
        rw [Finset.sum_boole]
        have hfilt : (𝒞.erase c₀).filter (fun c =>
              c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) =
            (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).erase c₀ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hT⟩ => ⟨hne, hT⟩, fun ⟨hne, hT⟩ => ⟨⟨hne, hTsub hT⟩, hT⟩⟩
        rw [hfilt, Finset.card_erase_of_mem hc0T]
        have hpos : 1 ≤ (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).card :=
          Finset.card_pos.mpr ⟨c₀, hc0T⟩
        rw [Nat.cast_sub hpos]; ring
      · simp [selectedTreeSize, h0]
    simp_rw [hsum_ind, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
    simp [Finset.sum_boole]
  have hEx_sum :
      ∑ c ∈ 𝒞.erase c₀,
        pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ≤
      (D : ℝ) ^ 2 * pmfExp U (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
    simp_rw [hU_prob]
    rw [← Finset.sum_div, hU_exp, mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hswap : ∑ c ∈ 𝒞.erase c₀,
          ((Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
            c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1))).card : ℝ) =
        ∑ ω : LocalSampleSpace V Q C,
          if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 then
            (((canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)).erase c₀).card : ℝ)
          else 0 := by
      have h1 : ∀ c ∈ 𝒞.erase c₀,
          ((Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
            c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1))).card : ℝ) =
          ∑ ω : LocalSampleSpace V Q C,
            if c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
              c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) then (1 : ℝ) else 0 :=
        fun _ _ => by simp [Finset.sum_boole]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
      · simp only [h0, ↓reduceIte, true_and, Finset.sum_boole]
        congr 2; ext c
        have hspec := canonicalTreeState_spec Φ hc₀ h0
        have hsub : canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1) ⊆ 𝒞 :=
          Finset.union_subset hspec.2.1 hspec.2.2.1
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, _⟩, hx⟩ => ⟨hne, hx⟩, fun ⟨hne, hx⟩ => ⟨⟨hne, hsub hx⟩, hx⟩⟩
      · simp [h0]
    rw [hswap]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
    · simp only [selectedTreeSize, h0, ↓reduceIte]
      exact_mod_cast hex_card ω h0
    · simp [selectedTreeSize, h0]
  have hET_le : pmfExp U (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
      Φ.violProb c₀ + p * (D : ℝ) ^ 2 * pmfExp U (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
    rw [hET_decomp, hpc0_eq]
    have hsum_le : ∑ c ∈ 𝒞.erase c₀,
          pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ≤
        p * ∑ c ∈ 𝒞.erase c₀,
          pmfProb U (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.1 ∧
            c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [hcoord c hc]
      exact mul_le_mul_of_nonneg_right (hp c (Finset.mem_of_mem_erase hc)) (pmfProb_nonneg _ _)
    have hp0 : 0 ≤ p := (uniformProb_nonneg _).trans (hp c₀ hc₀)
    nlinarith [mul_le_mul_of_nonneg_left hEx_sum hp0]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end ExpectedTreeSize

section Efficiency

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- **Lemma 14 (`lem:random-marginal-estimate-efficiency`)**:
under `4 e p (D + 1)^2 ≤ 1`, for every subfamily `𝒟 ⊆ 𝒞` with width `≤ k` and every `c₀ ∈ 𝒟`,
`randMargEstPMF Φ 𝒟 c₀` makes at most `4` expected evaluation-oracle queries and at most
`4 (k + 3)` expected time steps (uniformly across all subfamilies). -/
theorem randMargEstPMF_efficiency (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟,
      pmfExpQueries (randMargEstPMF Φ 𝒟 c₀) ≤ 4 ∧
      pmfExpSteps (randMargEstPMF Φ 𝒟 c₀) ≤ 4 * ((k : ℝ) + 3) := by
  classical
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      pmfExpQueries (randMargEstPMF Φ 𝒟 c₀) ≤ 4 ∧
      pmfExpSteps (randMargEstPMF Φ 𝒟 c₀) ≤ 4 * ((k : ℝ) + 3) by
    intro 𝒟 h𝒟 c₀ hc₀; exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hp0 : 0 ≤ p := hLLL.p_nonneg
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hcond : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hLLL.lll
    have hpΓ_lt : p * ((D : ℝ) + 1) ^ 2 < 1 / 10 := by nlinarith
    have hp_lt : p < 1 / 40 := by nlinarith
    have hpD2_lt : p * (D : ℝ) ^ 2 < 1 / 10 := by nlinarith
    have hbeta : p * ((D : ℝ) + 1) ^ 2 / ((1 - p) * (1 - p * (D : ℝ) ^ 2)) < 1 / 8 := by
      rw [div_lt_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
    let U := uniformPMF (LocalSampleSpace V Q C)
    let ET := pmfExp U (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ))
    have hET := expected_selectedTreeSize_le Φ hc₀ hLLL_D.violProb_le hLLL_D.depDeg_le (by linarith)
    have hET_le : ET ≤ p / (1 - p * (D : ℝ) ^ 2) :=
      hET.trans (div_le_div_of_nonneg_right (hLLL_D.violProb_le c₀ hc₀) (by linarith))
    -- Decompose `randMargEstPMF Φ 𝒟 c₀ = costBind (selectTreePMF Φ 𝒟 c₀) K`.
    let K : Option (Finset C) → CostedPMF ℝ := fun opt =>
      match opt with
      | none => costPure 0
      | some T =>
        if _hT : T ∈ Φ.twoTrees 𝒟 c₀ then
          let sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
          let Rlist : List C := (canonicalRejected Φ 𝒟 c₀ T).sort (· ≤ ·)
          let Dlist : List C := nbrTwoList Φ 𝒟 c₀ T
          let recR : CostedPMF ℝ := costProdList 1 (Rlist.map (singletonRecipPMF Φ))
          let recD : CostedPMF ℝ :=
            costProdList 1 ((List.finRange Dlist.length).map fun i =>
              recipSeriesPMF (randMargEstPMF Φ
                (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2)))
          costMap 1 (fun x => sgn * x) (costMul 1 recR recD)
        else
          costPure 0
    have hdef : randMargEstPMF Φ 𝒟 c₀ = costBind (selectTreePMF Φ 𝒟 c₀) K := by
      rw [randMargEstPMF]; simp only [hc₀, ↓reduceDIte]; rfl
    have hsupp_fin : (selectTreePMF Φ 𝒟 c₀).support.Finite := by
      have hsub : (selectTreePMF Φ 𝒟 c₀).support ⊆ Set.range (selectTreeOutcome Φ 𝒟 c₀) := by
        intro s hs
        rcases (PMF.mem_support_map_iff _ _ _).mp hs with ⟨ω, _, rfl⟩
        exact ⟨ω, rfl⟩
      exact (Set.finite_range _).subset hsub
    -- Cost bounds for `K (some T)` for each `T ∈ Φ.twoTrees 𝒟 c₀`.
    have hKT_cost : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
        HasFiniteMoments (K (some T)) ∧
        pmfExpQueries (K (some T)) ≤
          ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) * (T.card : ℝ) ∧
        pmfExpSteps (K (some T)) ≤
          2 + (4 * (D : ℝ) ^ 2 +
            ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * ((D : ℝ) + 1) ^ 2) * (T.card : ℝ) := by
      intro T hT
      have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
      set R := canonicalRejected Φ 𝒟 c₀ T
      set Rlist := R.sort (· ≤ ·)
      set Dlist := nbrTwoList Φ 𝒟 c₀ T
      have hR_sub : R ⊆ 𝒟 := (canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1).2.2.1
      have hR_each : ∀ μ ∈ Rlist.map (singletonRecipPMF Φ), HasFiniteMoments μ := by
        intro μ hμ; rcases List.mem_map.mp hμ with ⟨b, hb, rfl⟩
        exact (singletonRecipPMF_moments Φ b
          ((hLLL_D.violProb_le b (hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb))).trans_lt
            (by linarith))).1
      have hrecR := costProdList_moments 1 (Rlist.map (singletonRecipPMF Φ)) hR_each
      let Drec : Fin Dlist.length → CostedPMF ℝ := fun i =>
        recipSeriesPMF (randMargEstPMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))
      have hD_each : ∀ i : Fin Dlist.length,
          HasFiniteMoments (Drec i) ∧
          pmfExpQueries (Drec i) ≤ 4 / (1 - p) ∧
          pmfExpSteps (Drec i) ≤ (4 * ((k : ℝ) + 3) + 1) / (1 - p) := by
        intro i
        set 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
        set dᵢ := Dlist[i.1]'i.2
        have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒟 :=
          (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans (Finset.erase_subset _ _)
        have h𝒟ᵢ_lt : 𝒟ᵢ.card < n := by
          rw [← hcard]; exact nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 (i.1 + 1)
        have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
        obtain ⟨hfin_i, hmean_i, hsq_i, hnz_i⟩ :=
          randMargEstPMF_correctness Φ hLLL hD 𝒟ᵢ (h𝒟ᵢ_sub.trans h𝒟) dᵢ hdᵢ_mem
        obtain ⟨hq_i, ht_i⟩ := ih 𝒟ᵢ.card h𝒟ᵢ_lt 𝒟ᵢ (h𝒟ᵢ_sub.trans h𝒟) rfl dᵢ hdᵢ_mem
        have hmb := Φ.marginalViolProb_bounds (hLLL_D.mono h𝒟ᵢ_sub) hdᵢ_mem
        have hp_di : Φ.violProb dᵢ ≤ p := hLLL_D.violProb_le dᵢ (h𝒟ᵢ_sub hdᵢ_mem)
        have hτ_le : pmfNonzeroProb (randMargEstPMF Φ 𝒟ᵢ dᵢ) ≤ p := hnz_i.trans hp_di
        have hrec := recipSeriesPMF_correctness (randMargEstPMF Φ 𝒟ᵢ dᵢ) hfin_i
          (by rw [hmean_i]; exact hmb.1) (by rw [hmean_i]; linarith [hmb.2])
          (hsq_i.trans_lt (by linarith)) (hτ_le.trans_lt (by linarith))
        refine ⟨hrec.1, ?_, ?_⟩
        · rw [hrec.2.2.2.1]
          exact (div_le_div_of_nonneg_right hq_i (by linarith)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
        · rw [hrec.2.2.2.2]
          exact (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
      have hrecD := costProdList_moments 1 ((List.finRange Dlist.length).map Drec) (by
        intro μ hμ; rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩; exact (hD_each i).1)
      have hmul := costMul_moments 1 hrecR.1 hrecD.1
      set sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
      set base := costMul 1 (costProdList 1 (Rlist.map (singletonRecipPMF Φ)))
        (costProdList 1 ((List.finRange Dlist.length).map Drec))
      have hK_eq : K (some T) = costMap 1 (fun x => sgn * x) base := by
        simp [K, hT, base, Drec, sgn, Rlist, Dlist, R]
      have hq_map := pmfExp_map_nonneg base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hmul.1.summable_queries
      have ht_map := pmfExp_map_nonneg base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) (by
          have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
              fun z => (base z).toReal * (z.2.2 : ℝ) + (base z).toReal := by
            ext z; push_cast; ring
          rw [this]; exact hmul.1.summable_steps.add (pmf_toReal_summable _))
      have hsq_map := pmfExp_map_nonneg base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _) (by
          have hsgn2 : sgn ^ 2 = 1 := by
            dsimp [sgn]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * (sgn * z.1) ^ 2) =
              fun z => (base z).toReal * z.1 ^ 2 := by ext z; rw [mul_pow, hsgn2, one_mul]
          rw [this]; exact hmul.1.summable_sq)
      have hR_card : (Rlist.length : ℝ) ≤ (D : ℝ) ^ 2 * (T.card : ℝ) := by
        have hlen : Rlist.length = R.card := by simp [Rlist, Finset.length_sort]
        rw [hlen]; exact_mod_cast card_canonicalRejected_le Φ hLLL_D.depDeg_le hT
      have hD_card : (Dlist.length : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
        exact_mod_cast nbrTwoList_length_le Φ hLLL_D.depDeg_le hT
      rw [hK_eq]
      refine ⟨⟨hsq_map.1, hq_map.1, ht_map.1⟩, ?_, ?_⟩
      · -- Queries of `K (some T)`
        unfold pmfExpQueries costMap
        rw [hq_map.2]
        change pmfExpQueries base ≤ _
        rw [hmul.2.2.2.1, hrecR.2.2.2.1, hrecD.2.2.2.1, List.map_map, List.map_map]
        have hRsum := list_sum_map_le_const Rlist (pmfExpQueries ∘ singletonRecipPMF Φ) (40 / 39)
          fun b hb => by
            have hpb := hLLL_D.violProb_le b (hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb))
            rw [Function.comp_apply,
              (singletonRecipPMF_moments Φ b (hpb.trans_lt (by linarith))).2.2.2.1]
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hDsum := list_sum_map_le_const (List.finRange Dlist.length) (pmfExpQueries ∘ Drec)
          (4 / (1 - p)) fun i _ => (hD_each i).2.1
        rw [List.length_finRange] at hDsum
        have h1 := mul_le_mul_of_nonneg_left hR_card (by norm_num : (0 : ℝ) ≤ 40 / 39)
        have h2 := mul_le_mul_of_nonneg_left hD_card
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ 1 - p))
        rw [add_mul, mul_assoc, mul_assoc]
        linarith
      · -- Steps of `K (some T)`
        unfold pmfExpSteps costMap
        rw [ht_map.2]; unfold pmfExp; simp only [Function.comp_apply]
        have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
            fun z => (base z).toReal * (z.2.2 : ℝ) + (base z).toReal := by
          ext z; push_cast; ring
        rw [this, hmul.1.summable_steps.tsum_add (pmf_toReal_summable _), pmf_toReal_tsum]
        change pmfExpSteps base + 1 ≤ _
        rw [hmul.2.2.2.2, hrecR.2.2.2.2, hrecD.2.2.2.2, List.map_map, List.map_map,
          List.length_map, List.length_map, List.length_finRange]
        have hRsum := list_sum_map_le_const Rlist (pmfExpSteps ∘ singletonRecipPMF Φ) 3
          fun b hb => by
            have hpb := hLLL_D.violProb_le b (hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb))
            rw [Function.comp_apply,
              (singletonRecipPMF_moments Φ b (hpb.trans_lt (by linarith))).2.2.2.2]
            rw [div_le_iff₀ (by linarith)]; linarith
        have hDsum := list_sum_map_le_const (List.finRange Dlist.length) (pmfExpSteps ∘ Drec)
          ((4 * ((k : ℝ) + 3) + 1) / (1 - p)) fun i _ => (hD_each i).2.2
        rw [List.length_finRange] at hDsum
        have h1_le : (1 : ℝ) ≤ 1 / (1 - p) := by rw [le_div_iff₀ (by linarith)]; linarith
        have hD_add : ((4 * ((k : ℝ) + 3) + 1) / (1 - p)) * (Dlist.length : ℝ) +
            (Dlist.length : ℝ) ≤ ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * (Dlist.length : ℝ) := by
          have hmul1 : (Dlist.length : ℝ) ≤ (1 / (1 - p)) * (Dlist.length : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg (α := ℝ) Dlist.length)
          have heq : ((4 * ((k : ℝ) + 3) + 1) / (1 - p)) * (Dlist.length : ℝ) +
              (1 / (1 - p)) * (Dlist.length : ℝ) =
              ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * (Dlist.length : ℝ) := by ring
          linarith
        have h1 := mul_le_mul_of_nonneg_left hR_card (by norm_num : (0 : ℝ) ≤ 4)
        have h2 := mul_le_mul_of_nonneg_left hD_card
          (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ) + 3) + 2)
            (by linarith : (0 : ℝ) ≤ 1 - p))
        push_cast
        rw [add_mul, mul_assoc, mul_assoc]
        linarith
    have hK_all : ∀ s ∈ (selectTreePMF Φ 𝒟 c₀).support, HasFiniteMoments (K s.1) := by
      intro s _
      cases s.1 with
      | none => exact (costPure_moments 0).1
      | some T =>
        by_cases hT : T ∈ Φ.twoTrees 𝒟 c₀
        · exact (hKT_cost T hT).1
        · simp only [K, hT, ↓reduceDIte]; exact (costPure_moments 0).1
    have hbind := costBind_finite_moments (selectTreePMF Φ 𝒟 c₀) hsupp_fin K hK_all
    -- Stage-1 expected queries and steps.
    have hmaxW : Φ.maxWidth 𝒟 ≤ k := by
      unfold CSPFormula.maxWidth; exact Finset.sup_le fun c hc => hk c (h𝒟 hc)
    have hmaxD : Φ.maxDepDeg 𝒟 ≤ D := by
      unfold CSPFormula.maxDepDeg; exact Finset.sup_le fun c hc => hLLL_D.depDeg_le c hc
    have hdegG : ∀ u : C, (Φ.depGraph 𝒟).degree u ≤ D := depGraph_degree_le Φ hLLL_D.depDeg_le
    have hS1_q : pmfExpQueries (selectTreePMF Φ 𝒟 c₀) ≤ 1 + ((D : ℝ) + 1) ^ 2 * ET := by
      unfold pmfExpQueries selectTreePMF
      rw [(pmfExp_map_nonneg U (selectTreeOutcome Φ 𝒟 c₀) (f := fun z => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable).2]
      have hpw : ∀ ω : LocalSampleSpace V Q C,
          (((selectTreeOutcome Φ 𝒟 c₀ ω).2.1 : ℕ) : ℝ) ≤
          1 + ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ) := by
        intro ω
        dsimp only [selectTreeOutcome, selectedTreeSize]
        by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.1
        · simp only [h0, ↓reduceIte]
          set T := canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)
          have hTmem : T ∈ Φ.twoTrees 𝒟 c₀ := canonicalTree_mem_twoTrees Φ hc₀ h0
          have hspec := canonicalTreeState_spec Φ hc₀ h0
          have hR_le : (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card ≤
              D ^ 2 * T.card := by
            have hsub : canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1) ⊆
                T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒟)).neighborFinset u) := fun r hr => by
              rcases hspec.2.2.2.2.2.2.2.2.1 r hr with ⟨u, hu, hadj⟩
              exact Finset.mem_biUnion.mpr
                ⟨u, hu, ((sqGraph (Φ.depGraph 𝒟)).mem_neighborFinset u r).mpr hadj.symm⟩
            calc (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card
                ≤ (T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒟)).neighborFinset u)).card :=
                  Finset.card_le_card hsub
              _ ≤ ∑ u ∈ T, ((sqGraph (Φ.depGraph 𝒟)).neighborFinset u).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _u ∈ T, D ^ 2 := Finset.sum_le_sum fun u _ => sqGraph_degree_le _ hdegG u
              _ = D ^ 2 * T.card := by simp [mul_comm]
          have hF_le : (freeOne Φ 𝒟 c₀ T).card ≤ (D - 1) * T.card + 1 :=
            card_freeOne_le Φ hD hLLL_D.depDeg_le hTmem
          have hnat : T.card + (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card +
              (freeOne Φ 𝒟 c₀ T).card ≤ 1 + (D + 1) ^ 2 * T.card := by
            have h1 : T.card + (D - 1) * T.card = D * T.card := by
              calc T.card + (D - 1) * T.card = (1 + (D - 1)) * T.card := by ring
                _ = D * T.card := by rw [Nat.add_sub_of_le hD]
            nlinarith
          split_ifs <;> exact_mod_cast hnat
        · simp only [h0, ↓reduceIte]; simp
      unfold pmfExp; simp only [Function.comp_apply]
      calc ∑' ω, (U ω).toReal * (((selectTreeOutcome Φ 𝒟 c₀ ω).2.1 : ℕ) : ℝ)
          ≤ ∑' ω, (U ω).toReal * (1 + ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
            (hasSum_fintype _).summable.tsum_le_tsum
              (fun ω => mul_le_mul_of_nonneg_left (hpw ω) ENNReal.toReal_nonneg)
              (hasSum_fintype _).summable
        _ = 1 + ((D : ℝ) + 1) ^ 2 * ET := by
            have heq : (fun ω => (U ω).toReal *
                (1 + ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ))) =
                fun ω => (U ω).toReal +
                  ((D : ℝ) + 1) ^ 2 * ((U ω).toReal * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
              ext ω; ring
            rw [heq, (hasSum_fintype _).summable.tsum_add (hasSum_fintype _).summable,
              pmf_toReal_tsum, tsum_mul_left]; rfl
    have hS1_t : pmfExpSteps (selectTreePMF Φ 𝒟 c₀) ≤
        ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * ET := by
      unfold pmfExpSteps selectTreePMF
      rw [(pmfExp_map_nonneg U (selectTreeOutcome Φ 𝒟 c₀) (f := fun z => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable).2]
      have hpw : ∀ ω : LocalSampleSpace V Q C,
          (((selectTreeOutcome Φ 𝒟 c₀ ω).2.2 : ℕ) : ℝ) ≤
          ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ) := by
        intro ω
        dsimp only [selectTreeOutcome, selectedTreeSize]
        by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.1
        · simp only [h0, ↓reduceIte]
          set T := canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)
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
        · simp only [h0, ↓reduceIte]; simp
      unfold pmfExp; simp only [Function.comp_apply]
      calc ∑' ω, (U ω).toReal * (((selectTreeOutcome Φ 𝒟 c₀ ω).2.2 : ℕ) : ℝ)
          ≤ ∑' ω, (U ω).toReal *
              (((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 *
                (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
            (hasSum_fintype _).summable.tsum_le_tsum
              (fun ω => mul_le_mul_of_nonneg_left (hpw ω) ENNReal.toReal_nonneg)
              (hasSum_fintype _).summable
        _ = ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * ET := by
            have heq : (fun ω => (U ω).toReal *
                (((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 *
                  (selectedTreeSize Φ 𝒟 c₀ ω : ℝ))) =
                fun ω => ((k : ℝ) + 1) * (U ω).toReal +
                  (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) *
                    ((U ω).toReal * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by ext ω; ring
            rw [heq, (hasSum_fintype _).summable.tsum_add (hasSum_fintype _).summable,
              tsum_mul_left, tsum_mul_left, pmf_toReal_tsum, mul_one]; rfl
    -- Helpers: `∑_{T ∈ 𝔗} Pr[select T and pass] * |T| ≤ ET`, `∑ Pr ≤ 1`, and `ET` bounds.
    have hsum_size_le : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) ≤ ET := by
      have h1 := tsum_selectTreePMF_eq_sum_twoTrees Φ hc₀ (fun T => (T.card : ℝ))
      rw [← h1]
      let f : Option (Finset C) × ℕ × ℕ → ℝ :=
        fun s => match s.1 with | none => 0 | some T => (T.card : ℝ)
      have hmap := pmfExp_map_nonneg U (selectTreeOutcome Φ 𝒟 c₀) (f := f)
        (fun s => by dsimp only [f]; cases s.1 <;> simp) (hasSum_fintype _).summable
      refine le_trans (b := pmfExp U (f ∘ selectTreeOutcome Φ 𝒟 c₀)) (le_of_eq ?_) ?_
      · rw [← hmap.2]; unfold pmfExp selectTreePMF
        exact tsum_congr fun ⟨opt, q, t⟩ => by cases opt <;> rfl
      · unfold pmfExp
        refine (hasSum_fintype _).summable.tsum_le_tsum (fun ω => ?_) (hasSum_fintype _).summable
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        dsimp only [Function.comp_apply, f, selectTreeOutcome, selectedTreeSize]
        split_ifs <;> simp
    have hsum_one_le : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (1 : ℝ) ≤ 1 := by
      have h1 := tsum_selectTreePMF_eq_sum_twoTrees Φ hc₀ (fun _ => (1 : ℝ))
      rw [← h1]
      calc ∑' s : Option (Finset C) × ℕ × ℕ,
              (selectTreePMF Φ 𝒟 c₀ s).toReal * (match s.1 with | none => 0 | some _ => (1 : ℝ))
          ≤ ∑' s : Option (Finset C) × ℕ × ℕ, (selectTreePMF Φ 𝒟 c₀ s).toReal :=
            (summable_of_finite_support' hsupp_fin fun s hs => by
              rw [pmf_eq_zero_of_notMem_support hs, ENNReal.toReal_zero, zero_mul]).tsum_le_tsum
              (fun s => by cases s.1 <;> simp [ENNReal.toReal_nonneg])
              (pmf_toReal_summable _)
        _ = 1 := pmf_toReal_tsum _
    have hET_mul : ((D : ℝ) + 1) ^ 2 * ET ≤ p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left hET_le (sq_nonneg ((D : ℝ) + 1))).trans_eq (by ring)
    have hD2_mul : (D : ℝ) ^ 2 * ET ≤ p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) := by
      have h1 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
      have hET0 : 0 ≤ ET := tsum_nonneg fun ω => by positivity
      exact (mul_le_mul_of_nonneg_right h1 hET0).trans hET_mul
    have hfrac_lt : p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2) < 1 / 9 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    rw [hdef]
    refine ⟨?_, ?_⟩
    · -- Expected queries `≤ 4`.
      rw [hbind.2.2.2.1]
      have hts : ∑' s : Option (Finset C) × ℕ × ℕ,
            (selectTreePMF Φ 𝒟 c₀ s).toReal * pmfExpQueries (K s.1) =
          ∑ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
              pmfExpQueries (K (some T)) := by
        rw [← tsum_selectTreePMF_eq_sum_twoTrees Φ hc₀ (fun T => pmfExpQueries (K (some T)))]
        exact tsum_congr fun s => by cases s.1 <;> simp [K, (costPure_moments 0).2.2.2.1]
      rw [hts]
      have hS2 : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * pmfExpQueries (K (some T)) ≤
          ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) * ET := by
        calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
              pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
                (((40 / 39 : ℝ) * (D : ℝ) ^ 2 +
                  (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) * (T.card : ℝ)) :=
              Finset.sum_le_sum fun T hT =>
                mul_le_mul_of_nonneg_left (hKT_cost T hT).2.1 (pmfProb_nonneg _ _)
          _ = ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) *
                ∑ T ∈ Φ.twoTrees 𝒟 c₀,
                  pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
          _ ≤ _ := by
              have h1mp : (0 : ℝ) < 1 - p := by linarith
              exact mul_le_mul_of_nonneg_left hsum_size_le (by positivity)
      have h4frac_lt : (4 / (1 - p)) *
          (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) < 1 / 2 := by
        have heq : (4 / (1 - p)) * (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) =
            4 * (p * ((D : ℝ) + 1) ^ 2 / ((1 - p) * (1 - p * (D : ℝ) ^ 2))) := by
          rw [div_mul_div_comm, mul_div_assoc]
        rw [heq]; linarith
      have hS2' : ((40 / 39 : ℝ) * (D : ℝ) ^ 2 + (4 / (1 - p)) * ((D : ℝ) + 1) ^ 2) * ET ≤
          (40 / 39 : ℝ) * (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) +
          (4 / (1 - p)) * (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hD2_mul (by norm_num : (0 : ℝ) ≤ 40 / 39)
        have h2 := mul_le_mul_of_nonneg_left hET_mul
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ 1 - p))
        linarith
      linarith
    · -- Expected steps `≤ 4 * (k + 3)`.
      rw [hbind.2.2.2.2.1]
      have hts : ∑' s : Option (Finset C) × ℕ × ℕ,
            (selectTreePMF Φ 𝒟 c₀ s).toReal * pmfExpSteps (K s.1) =
          ∑ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * pmfExpSteps (K (some T)) := by
        rw [← tsum_selectTreePMF_eq_sum_twoTrees Φ hc₀ (fun T => pmfExpSteps (K (some T)))]
        exact tsum_congr fun s => by cases s.1 <;> simp [K, (costPure_moments 0).2.2.2.2]
      rw [hts]
      set C_T : ℝ := 4 * (D : ℝ) ^ 2 +
        ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * ((D : ℝ) + 1) ^ 2
      have hS2 : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * pmfExpSteps (K (some T)) ≤
          2 + C_T * ET := by
        calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
              pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
                (2 + C_T * (T.card : ℝ)) :=
              Finset.sum_le_sum fun T hT =>
                mul_le_mul_of_nonneg_left (hKT_cost T hT).2.2 (pmfProb_nonneg _ _)
          _ = 2 * (∑ T ∈ Φ.twoTrees 𝒟 c₀,
                pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (1 : ℝ)) +
              C_T * ∑ T ∈ Φ.twoTrees 𝒟 c₀,
                pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun T _ => by ring
          _ ≤ 2 * 1 + C_T * ET := by
              have hCnn : 0 ≤ C_T := by
                dsimp [C_T]
                have h1mp : (0 : ℝ) < 1 - p := by linarith
                positivity
              exact add_le_add (mul_le_mul_of_nonneg_left hsum_one_le (by norm_num))
                (mul_le_mul_of_nonneg_left hsum_size_le hCnn)
          _ = _ := by ring
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hS1_bound : ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * ET ≤ ((k : ℝ) + 1) * (1 / 9) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hET_mul.trans hfrac_lt.le) (by linarith)
      have hrec_bound : ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) * (((D : ℝ) + 1) ^ 2 * ET) ≤
          (4 * ((k : ℝ) + 3) + 2) * (1 / 8) := by
        have h1 := mul_le_mul_of_nonneg_left hET_mul
          (div_nonneg (by linarith : (0 : ℝ) ≤ 4 * ((k : ℝ) + 3) + 2)
            (by linarith : (0 : ℝ) ≤ 1 - p))
        have heq : ((4 * ((k : ℝ) + 3) + 2) / (1 - p)) *
            (p * ((D : ℝ) + 1) ^ 2 / (1 - p * (D : ℝ) ^ 2)) =
            (4 * ((k : ℝ) + 3) + 2) *
              (p * ((D : ℝ) + 1) ^ 2 / ((1 - p) * (1 - p * (D : ℝ) ^ 2))) := by
          rw [div_mul_div_comm, mul_div_assoc]
        rw [heq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hbeta.le (by linarith))
      have hCT_bound : C_T * ET ≤ 4 * (1 / 9) + (4 * ((k : ℝ) + 3) + 2) * (1 / 8) := by
        dsimp [C_T]
        have h1 := mul_le_mul_of_nonneg_left (hD2_mul.trans hfrac_lt.le) (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      linarith

end Efficiency

/-! ### 2. Randomized Approximate Counting (Section 5.3 & Theorem 1.2) -/

section RandomizedCountAux

/-- Batch size `L = max 1 ⌈8 m / ((D + 1)^2 ε^2)⌉` from Section 5.3 (`main.tex:2029`). -/
@[expose] noncomputable def randBatchSize (m D : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)))

/-- Cost-truncated wrapper stopping and outputting `0` if queries exceed `Q_cap` or steps
exceed `T_cap` (Section 5.3, `main.tex:2051-2061`). -/
@[expose] noncomputable def truncateCostPMF (Q_cap T_cap : ℕ) (μ : CostedPMF ℝ) : CostedPMF ℝ :=
  μ.map fun ⟨v, q, t⟩ => if q ≤ Q_cap ∧ t ≤ T_cap then (v, q, t) else (0, Q_cap, T_cap)

/-- Explicit worst-case oracle-query cutoff `16 × (4 m L + 1)` for Theorem 1.2. -/
@[expose] noncomputable def randCountQueryCap (m D : ℕ) (ε : ℝ) : ℕ :=
  16 * (4 * m * randBatchSize m D ε + 1)

/-- Explicit worst-case time-step cutoff `16 × ((4 k + 16) m L + 2)` for Theorem 1.2. -/
@[expose] noncomputable def randCountStepCap (m D k : ℕ) (ε : ℝ) : ℕ :=
  16 * ((4 * k + 16) * m * randBatchSize m D ε + 2)

private lemma costMap_one_sub_moments (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ) :
    let ν := costMap 1 (fun r => 1 - r) μ
    HasFiniteMoments ν ∧
    pmfMean ν = 1 - pmfMean μ ∧
    pmfSecondMoment ν - (pmfMean ν) ^ 2 = pmfSecondMoment μ - (pmfMean μ) ^ 2 ∧
    pmfExpQueries ν = pmfExpQueries μ ∧
    pmfExpSteps ν = pmfExpSteps μ + 1 := by
  intro ν
  have hsq_in : Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (1 - z.1) ^ 2) := by
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (1 - z.1) ^ 2) =
        fun z => (μ z).toReal - 2 * ((μ z).toReal * z.1) + (μ z).toReal * z.1 ^ 2 := by
      ext z; ring
    rw [this]
    exact ((pmf_toReal_summable μ).sub (hfin.summable_val.mul_left 2)).add hfin.summable_sq
  have hsq := pmfExp_map_nonneg μ (fun z => (1 - z.1, z.2.1, z.2.2 + 1))
    (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _) hsq_in
  have habs_in : Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * |1 - z.1|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun z => by
        have : |1 - z.1| ≤ 1 + |z.1| := by simpa [abs_neg] using abs_sub (1 : ℝ) z.1
        nlinarith [pmf_toReal_nonneg μ z])
      ((pmf_toReal_summable μ).add hfin.summable_abs)
  have hval := pmfExp_map_of_abs μ (fun z => (1 - z.1, z.2.1, z.2.2 + 1))
    (f := fun z => z.1) habs_in
  have hq := pmfExp_map_nonneg μ (fun z => (1 - z.1, z.2.1, z.2.2 + 1))
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hfin.summable_queries
  have ht_in : Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) := by
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
        fun z => (μ z).toReal * (z.2.2 : ℝ) + (μ z).toReal := by ext z; push_cast; ring
    rw [this]; exact hfin.summable_steps.add (pmf_toReal_summable μ)
  have ht := pmfExp_map_nonneg μ (fun z => (1 - z.1, z.2.1, z.2.2 + 1))
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) ht_in
  have hmean_eq : pmfMean ν = 1 - pmfMean μ := by
    unfold pmfMean ν costMap; rw [hval.2]; unfold pmfExp; simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (1 - z.1)) =
        fun z => (μ z).toReal - (μ z).toReal * z.1 := by ext z; ring
    rw [this, (pmf_toReal_summable μ).tsum_sub hfin.summable_val, pmf_toReal_tsum]
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, hmean_eq, ?_, ?_, ?_⟩
  · rw [hmean_eq]; unfold pmfSecondMoment ν costMap; rw [hsq.2]; unfold pmfExp
    simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (1 - z.1) ^ 2) =
        fun z => (μ z).toReal - 2 * ((μ z).toReal * z.1) + (μ z).toReal * z.1 ^ 2 := by
      ext z; ring
    rw [this,
      ((pmf_toReal_summable μ).sub (hfin.summable_val.mul_left 2)).tsum_add hfin.summable_sq,
      (pmf_toReal_summable μ).tsum_sub (hfin.summable_val.mul_left 2), tsum_mul_left,
      pmf_toReal_tsum]
    change 1 - 2 * pmfMean μ + pmfSecondMoment μ - (1 - pmfMean μ) ^ 2 =
      pmfSecondMoment μ - pmfMean μ ^ 2
    ring
  · unfold pmfExpQueries ν costMap; rw [hq.2]; rfl
  · unfold pmfExpSteps ν costMap; rw [ht.2]; unfold pmfExp; simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
        fun z => (μ z).toReal * (z.2.2 : ℝ) + (μ z).toReal := by ext z; push_cast; ring
    rw [this, hfin.summable_steps.tsum_add (pmf_toReal_summable μ), pmf_toReal_tsum]

private lemma costMap_scale_moments (c : ℝ) (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ) :
    let ν := costMap 1 (fun x => c * x) μ
    HasFiniteMoments ν ∧
    pmfMean ν = c * pmfMean μ ∧
    pmfSecondMoment ν = c ^ 2 * pmfSecondMoment μ ∧
    pmfExpQueries ν = pmfExpQueries μ ∧
    pmfExpSteps ν = pmfExpSteps μ + 1 := by
  intro ν
  have hsq_in : Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (c * z.1) ^ 2) := by
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (c * z.1) ^ 2) =
        fun z => c ^ 2 * ((μ z).toReal * z.1 ^ 2) := by ext z; ring
    rw [this]; exact hfin.summable_sq.mul_left _
  have hsq := pmfExp_map_nonneg μ (fun z => (c * z.1, z.2.1, z.2.2 + 1))
    (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _) hsq_in
  have habs_in : Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * |c * z.1|) := by
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * |c * z.1|) =
        fun z => |c| * ((μ z).toReal * |z.1|) := by ext z; rw [abs_mul]; ring
    rw [this]; exact hfin.summable_abs.mul_left _
  have hval := pmfExp_map_of_abs μ (fun z => (c * z.1, z.2.1, z.2.2 + 1))
    (f := fun z => z.1) habs_in
  have hq := pmfExp_map_nonneg μ (fun z => (c * z.1, z.2.1, z.2.2 + 1))
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hfin.summable_queries
  have ht_in : Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) := by
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
        fun z => (μ z).toReal * (z.2.2 : ℝ) + (μ z).toReal := by ext z; push_cast; ring
    rw [this]; exact hfin.summable_steps.add (pmf_toReal_summable μ)
  have ht := pmfExp_map_nonneg μ (fun z => (c * z.1, z.2.1, z.2.2 + 1))
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) ht_in
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
  · unfold pmfMean ν costMap; rw [hval.2]; unfold pmfExp; simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (c * z.1)) =
        fun z => c * ((μ z).toReal * z.1) := by ext z; ring
    rw [this, tsum_mul_left]
  · unfold pmfSecondMoment ν costMap; rw [hsq.2]; unfold pmfExp; simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (c * z.1) ^ 2) =
        fun z => c ^ 2 * ((μ z).toReal * z.1 ^ 2) := by ext z; ring
    rw [this, tsum_mul_left]
  · unfold pmfExpQueries ν costMap; rw [hq.2]; rfl
  · unfold pmfExpSteps ν costMap; rw [ht.2]; unfold pmfExp; simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (μ z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
        fun z => (μ z).toReal * (z.2.2 : ℝ) + (μ z).toReal := by ext z; push_cast; ring
    rw [this, hfin.summable_steps.tsum_add (pmf_toReal_summable μ), pmf_toReal_tsum]

end RandomizedCountAux

section RandomizedCountMain

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Untruncated randomized product estimator `Z̃_Φ` (Eq. 34). -/
@[expose] noncomputable def randCountUntruncPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D : ℕ) (ε : ℝ) : CostedPMF ℝ :=
  let L_C : List C := 𝒞.sort (· ≤ ·)
  let L : ℕ := randBatchSize L_C.length D ε
  let factors : List (CostedPMF ℝ) := (List.finRange L_C.length).map fun i =>
    let 𝒞ᵢ : Finset C := (L_C.take (i.1 + 1)).toFinset
    let cᵢ : C := L_C[i.1]'i.2
    costMap 1 (fun r => 1 - r) (costIidAvg (randMargEstPMF Φ 𝒞ᵢ cᵢ) L)
  costMap 1 (fun prod => (Fintype.card (Assignment V Q) : ℝ) * prod) (costProdList 1 factors)

/-- Truncated randomized approximate counting algorithm `Ẑ_Φ` for Theorem 1.2. -/
@[expose] noncomputable def randCountTruncPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D k : ℕ) (ε : ℝ) : CostedPMF ℝ :=
  truncateCostPMF (randCountQueryCap 𝒞.card D ε) (randCountStepCap 𝒞.card D k ε)
    (randCountUntruncPMF Φ 𝒞 D ε)

/-- **Theorem 1.2 (`thm:fpras-counting-LLL`, Randomized Approximate Counting)**:
under `4 e p (D + 1)^2 ≤ 1` with `D ≥ 1`, max constraint width `≤ k`, and `0 < ε ≤ 1`,
the truncated randomized estimator `randCountTruncPMF Φ 𝒞 D k ε`:
1. outputs an `(1 ± ε)`-approximation to `Z(𝒞)` with probability at least `13/16` (hence `≥ 3/4`);
2. satisfies deterministic worst-case oracle-query bound
   `q ≤ 64 * (n * (D + 1) + 8 * n^2 / ε^2) + 16` (`O(n D + (n / ε)^2)`);
3. satisfies deterministic worst-case step bound
   `t ≤ 16 * ((4 * k + 16) * (n * (D + 1) + 8 * n^2 / ε^2) + 2)` (`O(k (n D + (n / ε)^2))`). -/
theorem randomized_approximate_counting (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ := randCountTruncPMF Φ 𝒞 D k ε
    let Z : ℝ := (Φ.partitionFun 𝒞 : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    (pmfProb μ (fun s => (1 - ε) * Z ≤ s.1 ∧ s.1 ≤ (1 + ε) * Z) ≥ 13 / 16) ∧
    (∀ s ∈ μ.support,
      (s.2.1 : ℝ) ≤ 64 * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 16) ∧
    (∀ s ∈ μ.support,
      (s.2.2 : ℝ) ≤
        16 * ((4 * (k : ℝ) + 16) * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 2)) := by
  classical
  intro μ Z n
  set L_C : List C := 𝒞.sort (· ≤ ·)
  have hlen : L_C.length = 𝒞.card := Finset.length_sort _
  set m : ℕ := 𝒞.card
  set L : ℕ := randBatchSize m D ε
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) ≤ (L : ℝ) := by
    have h1 := Nat.le_ceil (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2))
    exact h1.trans (Nat.cast_le.mpr (le_max_right _ _))
  have hL_le : (L : ℝ) ≤ 1 + 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) := by
    unfold L randBatchSize
    rcases le_total 1 (Nat.ceil (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2))) with h | h
    · rw [max_eq_right h]
      have harg_nn : (0 : ℝ) ≤ 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) := by positivity
      linarith [Nat.ceil_lt_add_one harg_nn]
    · rw [max_eq_left h]; simp only [Nat.cast_one, le_add_iff_nonneg_right]; positivity
  have hm_le : (m : ℝ) ≤ n * ((D : ℝ) + 1) := by
    dsimp only [m, n]
    exact_mod_cast card_constraints_le_card_vars_mul Φ hLLL.depDeg_le
  have hmL_le : (m : ℝ) * (L : ℝ) ≤ n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m)
    have hD1_pos : (0 : ℝ) < ((D : ℝ) + 1) ^ 2 := by positivity
    have h2 : (m : ℝ) * (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)) ≤ 8 * n ^ 2 / ε ^ 2 := by
      have hsq : (m : ℝ) ^ 2 ≤ n ^ 2 * ((D : ℝ) + 1) ^ 2 := by
        have h := mul_le_mul hm_le hm_le (Nat.cast_nonneg m) (by positivity)
        linarith
      have heq : (m : ℝ) * (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)) =
          8 * ((m : ℝ) ^ 2 / ((D : ℝ) + 1) ^ 2) / ε ^ 2 := by
        field_simp [ne_of_gt hD1_pos, ne_of_gt hε0]
      rw [heq]
      have hdiv : (m : ℝ) ^ 2 / ((D : ℝ) + 1) ^ 2 ≤ n ^ 2 := by
        rw [div_le_iff₀ hD1_pos]; linarith
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
    rw [mul_add, mul_one] at h1
    linarith
  -- Analyze the untruncated estimator `ν := randCountUntruncPMF Φ 𝒞 D ε`.
  set ν := randCountUntruncPMF Φ 𝒞 D ε
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hcond : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hLLL.lll
  have hpΓ_lt : p * ((D : ℝ) + 1) ^ 2 < 1 / 10 := by nlinarith
  have hp_lt : p < 1 / 40 := by nlinarith
  let fac : Fin L_C.length → CostedPMF ℝ := fun i =>
    let 𝒞ᵢ : Finset C := (L_C.take (i.1 + 1)).toFinset
    let cᵢ : C := L_C[i.1]'i.2
    costMap 1 (fun r => 1 - r) (costIidAvg (randMargEstPMF Φ 𝒞ᵢ cᵢ) L)
  have hfac_spec : ∀ i : Fin L_C.length,
      let 𝒞ᵢ : Finset C := (L_C.take (i.1 + 1)).toFinset
      let cᵢ : C := L_C[i.1]'i.2
      HasFiniteMoments (fac i) ∧
      pmfMean (fac i) = 1 - Φ.marginalViolProb 𝒞ᵢ cᵢ ∧
      0 < 1 - Φ.marginalViolProb 𝒞ᵢ cᵢ ∧
      pmfSecondMoment (fac i) ≤
        (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 * Real.exp (4 * p / (L : ℝ)) ∧
      pmfExpQueries (fac i) ≤ 4 * (L : ℝ) ∧
      pmfExpSteps (fac i) + 1 ≤ (4 * (k : ℝ) + 16) * (L : ℝ) := by
    intro i 𝒞ᵢ cᵢ
    have h𝒞ᵢ_sub : 𝒞ᵢ ⊆ 𝒞 := fun x hx =>
      (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hcᵢ_mem : cᵢ ∈ 𝒞ᵢ := List.mem_toFinset.mpr <| by
      have hlt : i.1 < (L_C.take (i.1 + 1)).length := by rw [List.length_take]; omega
      have hget : (L_C.take (i.1 + 1))[i.1]'hlt = cᵢ := List.getElem_take
      rw [← hget]; exact List.getElem_mem hlt
    obtain ⟨hfin_i, hmean_i, hsq_i, _⟩ :=
      randMargEstPMF_correctness Φ hLLL hD 𝒞ᵢ h𝒞ᵢ_sub cᵢ hcᵢ_mem
    obtain ⟨hq_i, ht_i⟩ := randMargEstPMF_efficiency Φ hLLL hD hk 𝒞ᵢ h𝒞ᵢ_sub cᵢ hcᵢ_mem
    have havg := costIidAvg_moments (randMargEstPMF Φ 𝒞ᵢ cᵢ) hfin_i hL1
    have hmap := costMap_one_sub_moments _ havg.1
    have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒞ᵢ_sub) hcᵢ_mem
    have hr_le : Φ.marginalViolProb 𝒞ᵢ cᵢ ≤ 1.2 * p := hmb.2
    have h1mr_gt : (97 / 100 : ℝ) < 1 - Φ.marginalViolProb 𝒞ᵢ cᵢ := by linarith
    have h1mr_pos : 0 < 1 - Φ.marginalViolProb 𝒞ᵢ cᵢ := by linarith
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    refine ⟨hmap.1, ?_, h1mr_pos, ?_, ?_, ?_⟩
    · rw [hmap.2.1, havg.2.1, hmean_i]
    · -- Second moment bound: `E[fac_i^2] ≤ (1 - r_i)^2 * exp(4 p / L)`.
      have hvar_le : pmfSecondMoment (fac i) - (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 ≤
          3 * p / (L : ℝ) := by
        have h1 : pmfSecondMoment (fac i) - (pmfMean (fac i)) ^ 2 =
            (pmfSecondMoment (randMargEstPMF Φ 𝒞ᵢ cᵢ) -
              (pmfMean (randMargEstPMF Φ 𝒞ᵢ cᵢ)) ^ 2) / (L : ℝ) := by
          rw [hmap.2.2.1, havg.2.1, havg.2.2.1]
        rw [hmap.2.1, havg.2.1, hmean_i] at h1
        rw [h1]
        have hsq_le : pmfSecondMoment (randMargEstPMF Φ 𝒞ᵢ cᵢ) ≤ 3 * p :=
          hsq_i.trans (by linarith [hLLL.violProb_le cᵢ (h𝒞ᵢ_sub hcᵢ_mem)])
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (Φ.marginalViolProb 𝒞ᵢ cᵢ)])
          hLpos.le
      have hdiv_le : (3 * p / (L : ℝ)) / (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 ≤ 4 * p / (L : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos h1mr_pos)]
        have h34 : (3 / 4 : ℝ) ≤ (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 := by
          have : (97 / 100 : ℝ) ^ 2 ≤ (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) h1mr_gt.le 2
          linarith
        have h4p : 0 ≤ 4 * p / (L : ℝ) := div_nonneg (by linarith) hLpos.le
        have hmul := mul_le_mul_of_nonneg_left h34 h4p
        have hring : 4 * p / (L : ℝ) * (3 / 4 : ℝ) = 3 * p / (L : ℝ) := by ring
        linarith
      have h1add : 1 + 4 * p / (L : ℝ) ≤ Real.exp (4 * p / (L : ℝ)) := by
        linarith [Real.add_one_le_exp (4 * p / (L : ℝ))]
      have hsq_pos : 0 < (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 := sq_pos_of_pos h1mr_pos
      have hle1 : pmfSecondMoment (fac i) ≤
          (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 * (1 + 4 * p / (L : ℝ)) := by
        have h3 : (3 * p / (L : ℝ)) ≤
            (1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2 * (4 * p / (L : ℝ)) := by
          rw [div_le_iff₀ hsq_pos] at hdiv_le
          linarith [mul_comm (4 * p / (L : ℝ)) ((1 - Φ.marginalViolProb 𝒞ᵢ cᵢ) ^ 2)]
        linarith
      exact hle1.trans (mul_le_mul_of_nonneg_left h1add hsq_pos.le)
    · rw [hmap.2.2.2.1, havg.2.2.2.1]
      exact (mul_le_mul_of_nonneg_left hq_i hLpos.le).trans_eq (mul_comm _ _)
    · rw [hmap.2.2.2.2, havg.2.2.2.2, mul_add, mul_one]
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hmul_t := mul_le_mul_of_nonneg_left ht_i hLpos.le
      have hring : (L : ℝ) * (4 * ((k : ℝ) + 3)) + (L : ℝ) + 3 * (L : ℝ) =
          (4 * (k : ℝ) + 16) * (L : ℝ) := by ring
      linarith
  have hprod := costProdList_moments 1 ((List.finRange L_C.length).map fac) (by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact (hfac_spec i).1)
  have hscale := costMap_scale_moments (Fintype.card (Assignment V Q) : ℝ) _ hprod.1
  have hν_eq : ν = costMap 1 (fun x => (Fintype.card (Assignment V Q) : ℝ) * x)
      (costProdList 1 ((List.finRange L_C.length).map fac)) := by
    simp [ν, randCountUntruncPMF, fac, L, m, L_C, hlen]
  -- Exact mean `pmfMean ν = Z`.
  have hZ_pos : 0 < Z := by dsimp only [Z]; exact_mod_cast Φ.partitionFun_pos_of_countingLLL hLLL
  have hmean_ν : pmfMean ν = Z := by
    rw [hν_eq, hscale.2.1, hprod.2.1, List.map_map]
    have h1 : ((List.finRange L_C.length).map (pmfMean ∘ fac)).prod =
        ∏ i : Fin L_C.length,
          (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) := by
      have hc : (List.finRange L_C.length).map (pmfMean ∘ fac) =
          (List.finRange L_C.length).map (fun i =>
            (1 : ℝ) - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) :=
        List.map_congr_left fun i _ => (hfac_spec i).2.1
      rw [hc, ← Fin.prod_univ_def]
    rw [h1]
    exact (partitionFun_eq_prod_one_sub_marginal Φ 𝒞
      (fun 𝒟 h𝒟 => Φ.partitionFun_pos_of_countingLLL (hLLL.mono h𝒟))).symm
  -- Second moment bound: `pmfSecondMoment ν ≤ Z^2 * exp(ε^2 / 20)`.
  have hsq_ν : pmfSecondMoment ν ≤ Z ^ 2 * Real.exp (ε ^ 2 / 20) := by
    rw [hν_eq, hscale.2.2.1, hprod.2.2.1, List.map_map, ← Fin.prod_univ_def]
    have hprod_le : ∏ i : Fin L_C.length, pmfSecondMoment (fac i) ≤
        (∏ i : Fin L_C.length,
          (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2))) ^ 2 *
          Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ))) := by
      calc ∏ i : Fin L_C.length, pmfSecondMoment (fac i)
          ≤ ∏ i : Fin L_C.length,
              ((1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) ^ 2 *
                Real.exp (4 * p / (L : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun z => by positivity)
              (fun i _ => (hfac_spec i).2.2.2.1)
        _ = (∏ i : Fin L_C.length,
              (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) ^ 2) *
              (∏ _i : Fin L_C.length, Real.exp (4 * p / (L : ℝ))) := Finset.prod_mul_distrib
        _ = (∏ i : Fin L_C.length,
              (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2))) ^ 2 *
              Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ))) := by
            rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_nat_mul]
    have hexp_le : (L_C.length : ℝ) * (4 * p / (L : ℝ)) ≤ ε ^ 2 / 20 := by
      rw [hlen]
      by_cases hm0 : m = 0
      · simp only [hm0, Nat.cast_zero, zero_mul]; positivity
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        have hΓpos : (0 : ℝ) < ((D : ℝ) + 1) ^ 2 := by positivity
        have h1 : (m : ℝ) * (4 * p / (L : ℝ)) = 4 * (p * ((D : ℝ) + 1) ^ 2) *
            ((m : ℝ) / (((D : ℝ) + 1) ^ 2 * (L : ℝ))) := by
          field_simp [ne_of_gt hLpos, ne_of_gt hΓpos]
        have h2 : (m : ℝ) / (((D : ℝ) + 1) ^ 2 * (L : ℝ)) ≤ ε ^ 2 / 8 := by
          rw [div_le_iff₀ (mul_pos hΓpos hLpos)]
          have := mul_le_mul_of_nonneg_left hL_ge (mul_pos hΓpos (sq_pos_of_pos hε0)).le
          have hcancel : ((D : ℝ) + 1) ^ 2 * ε ^ 2 *
              (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)) = 8 * (m : ℝ) := by
            field_simp [ne_of_gt hΓpos, ne_of_gt hε0]
          rw [hcancel] at this; linarith
        rw [h1]
        have hmul1 := mul_le_mul_of_nonneg_right hpΓ_lt.le
          (div_nonneg hm_pos.le (mul_pos hΓpos hLpos).le)
        linarith
    have hZ_eq : Z = (Fintype.card (Assignment V Q) : ℝ) *
        ∏ i : Fin L_C.length,
          (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) :=
      partitionFun_eq_prod_one_sub_marginal Φ 𝒞
        (fun 𝒟 h𝒟 => Φ.partitionFun_pos_of_countingLLL (hLLL.mono h𝒟))
    calc (Fintype.card (Assignment V Q) : ℝ) ^ 2 * ∏ i : Fin L_C.length, pmfSecondMoment (fac i)
        ≤ (Fintype.card (Assignment V Q) : ℝ) ^ 2 *
            ((∏ i : Fin L_C.length,
              (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2))) ^ 2 *
              Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
      _ = Z ^ 2 * Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ))) := by rw [hZ_eq]; ring
      _ ≤ Z ^ 2 * Real.exp (ε ^ 2 / 20) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sq_nonneg _)
  -- Chebyshev bound Eq. (35): `Pr[|Z̃ - Z| ≥ ε Z] ≤ 1/16`.
  have hcheb : pmfProb ν (fun s => ε * Z ≤ |s.1 - Z|) ≤ 1 / 16 := by
    have h1 := pmf_chebyshev ν (by rw [hν_eq]; exact hscale.1) (mul_pos hε0 hZ_pos)
    rw [hmean_ν] at h1
    have hexp_sub : Real.exp (ε ^ 2 / 20) - 1 ≤ ε ^ 2 / 16 := by
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
      have hx : ε ^ 2 / 20 ≤ 1 / 20 := by linarith
      have hinv : Real.exp (ε ^ 2 / 20) ≤ (1 - ε ^ 2 / 20)⁻¹ := by
        have hne : 0 < 1 - ε ^ 2 / 20 := by linarith
        rw [le_inv_comm₀ (Real.exp_pos _) hne, ← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(ε ^ 2 / 20))]
      have hfrac : (1 - ε ^ 2 / 20)⁻¹ - 1 ≤ ε ^ 2 / 16 := by
        have hpos : 0 < 1 - ε ^ 2 / 20 := by linarith
        have hprod1 : 1 ≤ (1 - ε ^ 2 / 20) * (1 + ε ^ 2 / 16) := by
          have hpoly : (1 - ε ^ 2 / 20) * (1 + ε ^ 2 / 16) =
              1 + ε ^ 2 * (1 / 80 - ε ^ 2 / 320) := by ring
          have hnn : 0 ≤ ε ^ 2 * (1 / 80 - ε ^ 2 / 320) := mul_nonneg (sq_nonneg ε) (by linarith)
          linarith
        have hinv_le : (1 - ε ^ 2 / 20)⁻¹ ≤ 1 + ε ^ 2 / 16 := by
          have h := mul_le_mul_of_nonneg_left hprod1 (inv_nonneg.mpr hpos.le)
          rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h
        linarith
      linarith
    have hvar : pmfSecondMoment ν - Z ^ 2 ≤ Z ^ 2 * (ε ^ 2 / 16) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_sub (sq_nonneg Z)
      linarith
    refine h1.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos (mul_pos hε0 hZ_pos))]
    have hring : (1 / 16 : ℝ) * (ε * Z) ^ 2 = Z ^ 2 * (ε ^ 2 / 16) := by ring
    linarith
  -- Expected cost bounds of `ν`.
  have hlenR : (L_C.length : ℝ) = (m : ℝ) := by exact_mod_cast hlen
  have hq_ν : pmfExpQueries ν ≤ 4 * (m : ℝ) * (L : ℝ) + 1 := by
    rw [hν_eq, hscale.2.2.2.1, hprod.2.2.2.1, List.map_map]
    have hsum := list_sum_map_le_const (List.finRange L_C.length) (pmfExpQueries ∘ fac)
      (4 * (L : ℝ)) fun i _ => (hfac_spec i).2.2.2.2.1
    rw [List.length_finRange, hlenR] at hsum; linarith
  have ht_ν : pmfExpSteps ν ≤ (4 * (k : ℝ) + 16) * (m : ℝ) * (L : ℝ) + 2 := by
    rw [hν_eq, hscale.2.2.2.2, hprod.2.2.2.2, List.map_map, List.length_map, List.length_finRange]
    have hsum := list_sum_map_le_const (List.finRange L_C.length) (pmfExpSteps ∘ fac)
      ((4 * (k : ℝ) + 16) * (L : ℝ) - 1) fun i _ => by
        rw [Function.comp_apply]; linarith [(hfac_spec i).2.2.2.2.2]
    rw [List.length_finRange, hlenR] at hsum
    rw [hlenR]; push_cast; linarith
  -- Markov bounds for query and step truncation cutoffs.
  set Q_cap := randCountQueryCap m D ε
  set T_cap := randCountStepCap m D k ε
  have hQcap_pos : (0 : ℝ) < (Q_cap : ℝ) := by dsimp [Q_cap, randCountQueryCap]; positivity
  have hTcap_pos : (0 : ℝ) < (T_cap : ℝ) := by dsimp [T_cap, randCountStepCap]; positivity
  have hmarkov_q : pmfProb ν (fun s => ¬ s.2.1 ≤ Q_cap) ≤ 1 / 16 := by
    have hsub : pmfProb ν (fun s => ¬ s.2.1 ≤ Q_cap) ≤
        pmfProb ν (fun s => (Q_cap : ℝ) ≤ (s.2.1 : ℝ)) :=
      pmfProb_mono ν fun s hs => by exact_mod_cast (by omega : Q_cap ≤ s.2.1)
    have hm := pmf_markov ν (f := fun s => (s.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by rw [hν_eq]; exact hscale.1.summable_queries) hQcap_pos
    have hcap_eq : (Q_cap : ℝ) = 16 * (4 * (m : ℝ) * (L : ℝ) + 1) := by
      dsimp [Q_cap, randCountQueryCap, L]; push_cast; ring
    refine hsub.trans (hm.trans ?_)
    change pmfExpQueries ν / (Q_cap : ℝ) ≤ 1 / 16
    rw [div_le_iff₀ hQcap_pos, hcap_eq]; linarith
  have hmarkov_t : pmfProb ν (fun s => ¬ s.2.2 ≤ T_cap) ≤ 1 / 16 := by
    have hsub : pmfProb ν (fun s => ¬ s.2.2 ≤ T_cap) ≤
        pmfProb ν (fun s => (T_cap : ℝ) ≤ (s.2.2 : ℝ)) :=
      pmfProb_mono ν fun s hs => by exact_mod_cast (by omega : T_cap ≤ s.2.2)
    have hm := pmf_markov ν (f := fun s => (s.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by rw [hν_eq]; exact hscale.1.summable_steps) hTcap_pos
    have hcap_eq : (T_cap : ℝ) = 16 * ((4 * (k : ℝ) + 16) * (m : ℝ) * (L : ℝ) + 2) := by
      dsimp [T_cap, randCountStepCap, L]; push_cast; ring
    refine hsub.trans (hm.trans ?_)
    change pmfExpSteps ν / (T_cap : ℝ) ≤ 1 / 16
    rw [div_le_iff₀ hTcap_pos, hcap_eq]; linarith
  -- Assemble all 3 claims for `μ = truncateCostPMF Q_cap T_cap ν`.
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Success probability `≥ 13 / 16`.
    let g : ℝ × ℕ × ℕ → ℝ × ℕ × ℕ :=
      fun ⟨v, q, t⟩ => if q ≤ Q_cap ∧ t ≤ T_cap then (v, q, t) else (0, Q_cap, T_cap)
    have hmap : pmfProb μ (fun s => (1 - ε) * Z ≤ s.1 ∧ s.1 ≤ (1 + ε) * Z) =
        pmfProb ν (fun s => (1 - ε) * Z ≤ (g s).1 ∧ (g s).1 ≤ (1 + ε) * Z) :=
      pmfProb_map ν g (fun s => (1 - ε) * Z ≤ s.1 ∧ s.1 ≤ (1 + ε) * Z)
    rw [hmap]
    -- Failure implies `ε Z ≤ |s.1 - Z|`, `¬s.2.1 ≤ Q_cap`, or `¬s.2.2 ≤ T_cap`.
    have hbad_le : pmfProb ν (fun s => ¬((1 - ε) * Z ≤ (g s).1 ∧ (g s).1 ≤ (1 + ε) * Z)) ≤
        3 / 16 := by
      have himp : pmfProb ν (fun s => ¬((1 - ε) * Z ≤ (g s).1 ∧ (g s).1 ≤ (1 + ε) * Z)) ≤
          pmfProb ν (fun s => (ε * Z ≤ |s.1 - Z| ∨ ¬ s.2.1 ≤ Q_cap) ∨ ¬ s.2.2 ≤ T_cap) := by
        refine pmfProb_mono ν fun s hbad => ?_
        by_cases hq : s.2.1 ≤ Q_cap
        · by_cases ht : s.2.2 ≤ T_cap
          · refine Or.inl (Or.inl ?_)
            have hgs : (g s).1 = s.1 := by simp [g, hq, ht]
            rw [hgs] at hbad
            by_contra hlt
            push Not at hlt
            have habs := abs_lt.mp hlt
            exact hbad ⟨by linarith, by linarith⟩
          · exact Or.inr ht
        · exact Or.inl (Or.inr hq)
      have hu1 := pmfProb_union_le ν (fun s => ε * Z ≤ |s.1 - Z| ∨ ¬ s.2.1 ≤ Q_cap)
        (fun s => ¬ s.2.2 ≤ T_cap)
      have hu2 := pmfProb_union_le ν (fun s => ε * Z ≤ |s.1 - Z|) (fun s => ¬ s.2.1 ≤ Q_cap)
      linarith
    have hcomp := pmfProb_compl ν (fun s => (1 - ε) * Z ≤ (g s).1 ∧ (g s).1 ≤ (1 + ε) * Z)
    linarith
  · -- 2. Worst-case oracle query bound.
    intro s hs
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have hq_le : s.2.1 ≤ Q_cap := by
      rw [← hx]; dsimp; split_ifs with h
      · exact h.1
      · exact le_rfl
    have h1 : (s.2.1 : ℝ) ≤ (Q_cap : ℝ) := Nat.cast_le.mpr hq_le
    have hcap_eq : (Q_cap : ℝ) = 64 * ((m : ℝ) * (L : ℝ)) + 16 := by
      dsimp [Q_cap, randCountQueryCap, L]; push_cast; ring
    linarith
  · -- 3. Worst-case time-step bound.
    intro s hs
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have ht_le : s.2.2 ≤ T_cap := by
      rw [← hx]; dsimp; split_ifs with h
      · exact h.2
      · exact le_rfl
    have h1 : (s.2.2 : ℝ) ≤ (T_cap : ℝ) := Nat.cast_le.mpr ht_le
    have hcap_eq : (T_cap : ℝ) = 16 * ((4 * (k : ℝ) + 16) * ((m : ℝ) * (L : ℝ)) + 2) := by
      dsimp [T_cap, randCountStepCap, L]; push_cast; ring
    have hcoeff : 0 ≤ 4 * (k : ℝ) + 16 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmL_le hcoeff
    linarith

end RandomizedCountMain

end Papers.arxiv_2608_08616
