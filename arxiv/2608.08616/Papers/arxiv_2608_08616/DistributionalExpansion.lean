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

public import Papers.arxiv_2608_08616.AlternateExpansion

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.1: Distributional 2-Tree Expansion and Parity Balance

This module formalizes Section 6.1 (Lemma 15), the parity-balance identity (Eq. 38),
and the tree-assignment pair measures `nuEven` and `nuOdd` of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `treeWeight` ($w_T$), `treeCondMeasure` ($\nu_T$), and `treeWeight_mul_treeCondMeasure`.
- `distributional_twoTree_expansion` (**Lemma 15**, `lem:distributional-2-tree-expansion`, Eq. 36).
- `parity_balance_identity` (**Eq. 38**) and `sum_odd_sub_even_treeWeight`.
- Unnormalized pair measures `nuEven` and `nuOdd`.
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

/-! ### 1. Distributional 2-Tree Expansion (Lemma 15) and Parity Balance (Eq. 38) -/

section DistributionalExpansion

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- Tree weight `w_T = ℙ[ℰ_T] * ∏_{i=1}^{ι^T} (1 - r_{𝒟_i^T, d_i^T})⁻¹`
(Section 6.2). -/
@[expose] noncomputable def treeWeight (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : ℝ :=
  uniformProb (treeEvent Φ 𝒞 c₀ T) *
    ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹

/-- Tree-conditioned law `ν_T = μ_{𝒟_0^T}(· | ℰ_T)`
(`0` when `ℰ_T ∩ Ω_{𝒟_0^T}` is empty). -/
@[expose] noncomputable def treeCondMeasure (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) : ℝ :=
  if X ∈ treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T) then
    ((treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ)⁻¹
  else 0

omit [∀ v, Nonempty (Q v)] in
/-- Exact cut identity for events:
`allViolSet T ∩ solSet (free(T)) = treeEvent T ∩ solSet (𝒟_0^T)`. -/
lemma allViolSet_inter_free_eq_treeEvent_inter_base (Φ : CSPFormula V Q C) {𝒞 T : Finset C}
    {c₀ : C} (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T) =
      treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T) := by
  have hcut := freeConstraints_sdiff_freeOne Φ hT
  have hfree_eq :
      freeConstraints Φ 𝒞 c₀ T = freeOne Φ 𝒞 c₀ T ∪ nbrTwoBase Φ 𝒞 T := by
    rw [nbrTwoBase, ← hcut]
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hsol : Φ.solSet (freeConstraints Φ 𝒞 c₀ T) =
      Φ.solSet (freeOne Φ 𝒞 c₀ T) ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T) := by
    rw [hfree_eq]; ext σ; simp [CSPFormula.mem_solSet_iff, or_imp, forall_and]
  rw [hsol, treeEvent, Finset.inter_assoc]

/-- Exact formula for `w_T ν_T(X)` (`main.tex:2135-2149` and `2853-2857`):
`w_T ν_T(X) = 1 / Z(𝒞 \ {c₀})` if `X ∈ allViolSet T ∩ solSet (free(T))`,
and `0` otherwise. -/
theorem treeWeight_mul_treeCondMeasure (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (X : Assignment V Q) :
    treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X =
      if X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T) then
        (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹
      else 0 := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hEvEq := allViolSet_inter_free_eq_treeEvent_inter_base Φ hT
  rw [hEvEq]
  by_cases hX : X ∈ treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)
  · simp only [treeCondMeasure, hX, ↓reduceIte]
    have hcard_pos : 0 < (treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).card :=
      Finset.card_pos.mpr ⟨X, hX⟩
    have hcard_ne :
        ((treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt hcard_pos
    have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Assignment V Q)
    have hindep := uniformProb_treeEvent_inter_nbrTwoBase Φ hT
    unfold uniformProb at hindep
    have htele :
        (Φ.partitionFun (nbrTwoBase Φ 𝒞 T) : ℝ) / (Φ.partitionFun (𝒞.erase c₀) : ℝ) =
        ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ := by
      have hnodup : (nbrTwoList Φ 𝒞 c₀ T).Nodup := Finset.sort_nodup _ _
      have hdisj : ∀ c ∈ nbrTwoList Φ 𝒞 c₀ T, c ∉ nbrTwoBase Φ 𝒞 T :=
        fun c hc hmem =>
          (Finset.mem_sdiff.mp hmem).2 (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hc)).2
      have hpos' : ∀ i ≤ (nbrTwoList Φ 𝒞 c₀ T).length,
          0 < Φ.partitionFun
            (nbrTwoBase Φ 𝒞 T ∪ ((nbrTwoList Φ 𝒞 c₀ T).take i).toFinset) :=
        fun i _ => hpos _ ((nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 i).trans (Finset.erase_subset _ _))
      have ht := telescoping_partitionFun_ratio Φ
        (nbrTwoBase Φ 𝒞 T) (nbrTwoList Φ 𝒞 c₀ T) hnodup hdisj hpos'
      rwa [nbrTwoBase_union_nbrTwoList Φ hT'.2.1 hT'.1] at ht
    rw [treeWeight, ← htele]
    unfold uniformProb CSPFormula.partitionFun
    have hZerase_ne : ((Φ.solSet (𝒞.erase c₀)).card : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (hpos _ (Finset.erase_subset _ _))
    have hprod_eq :
        ((treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) *
          (Fintype.card (Assignment V Q) : ℝ) =
        ((treeEvent Φ 𝒞 c₀ T).card : ℝ) *
          ((Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) := by
      field_simp [ne_of_gt hQpos] at hindep
      linarith
    field_simp [ne_of_gt hQpos, hZerase_ne, hcard_ne]
    linarith
  · simp [treeCondMeasure, hX]

/-- `treeCondMeasure Φ 𝒞 c₀ T` sums to `1` when `w_T > 0` (and `0` when `w_T = 0`). -/
lemma sum_treeCondMeasure (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    ∑ X : Assignment V Q, treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X =
      treeWeight Φ 𝒞 c₀ T := by
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  by_cases hne : (treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).Nonempty
  · rw [← Finset.mul_sum]
    have hsum1 : ∑ X : Assignment V Q, treeCondMeasure Φ 𝒞 c₀ T X = 1 := by
      unfold treeCondMeasure
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      have hne0 :
          ((treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Finset.card_pos.mpr hne)
      exact mul_inv_cancel₀ hne0
    rw [hsum1, mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hindep := uniformProb_treeEvent_inter_nbrTwoBase Φ hT
    rw [hne] at hindep
    unfold uniformProb at hindep
    have hZbase_pos : (0 : ℝ) < ((Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) := by
      exact_mod_cast hpos _ Finset.sdiff_subset
    have hE0 : uniformProb (treeEvent Φ 𝒞 c₀ T) = 0 := by
      unfold uniformProb
      have h1 : (0 : ℝ) =
          ((treeEvent Φ 𝒞 c₀ T).card : ℝ) / (Fintype.card (Assignment V Q) : ℝ) *
          (((Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) /
            (Fintype.card (Assignment V Q) : ℝ)) := by
        simpa using hindep
      have hpos2 : (0 : ℝ) < ((Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ) := div_pos hZbase_pos hQpos
      nlinarith
    simp [treeWeight, hE0]

/-- **Lemma 15 (`lem:distributional-2-tree-expansion`, Eq. 36)**:
pointwise distributional $2$-tree expansion of the $c_0$-violation measure
`μ_{𝒞 \ {c₀}} 1[¬c₀]`. -/
theorem distributional_twoTree_expansion (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (X : Assignment V Q) :
    (if Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (-1 : ℝ) ^ (T.card - 1) *
          (treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X) := by
  let violOf : Finset C := 𝒞.filter (fun c => Φ.violates c X = true)
  have hpt := twoTree_pointwise_identity Φ hc₀
    (Finset.filter_subset (fun c => Φ.violates c X = true) 𝒞)
  have hLHS :
      (if Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) =
      (if violOf = {c₀} then (1 : ℝ) else 0) *
        (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ := by
    have hiff :
        (Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)) ↔ violOf = {c₀} := by
      constructor
      · rintro ⟨hv, hsat⟩
        ext c
        simp only [violOf, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hvc⟩
          by_contra hne
          have hs := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hsat c
            (Finset.mem_erase.mpr ⟨hne, hc⟩)
          simp [CSPFormula.violates, hs] at hvc
        · rintro rfl; exact ⟨hc₀, hv⟩
      · intro heq
        have hc0v : c₀ ∈ violOf := by rw [heq]; exact Finset.mem_singleton_self c₀
        refine ⟨(Finset.mem_filter.mp hc0v).2, (CSPFormula.mem_solSet_iff Φ _ X).mpr ?_⟩
        intro c hc
        rw [Finset.mem_erase] at hc
        cases hs : Φ.satisfies c X with
        | true => rfl
        | false =>
          have hcv : c ∈ violOf :=
            Finset.mem_filter.mpr ⟨hc.2, by simp [CSPFormula.violates, hs]⟩
          rw [heq, Finset.mem_singleton] at hcv
          exact absurd hcv hc.1
    unfold CSPFormula.solMeasure
    by_cases h1 : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)
    · simp only [h1.1, h1.2, hiff.mp h1, ↓reduceIte, one_mul, one_div]
    · have hnot : violOf ≠ {c₀} := fun heq => h1 (hiff.mpr heq)
      simp only [hnot, ↓reduceIte, zero_mul]
      by_cases hv : Φ.violates c₀ X = true
      · have hns : X ∉ Φ.solSet (𝒞.erase c₀) := fun hs => h1 ⟨hv, hs⟩
        simp only [hv, hns, ↓reduceIte]
      · rw [ite_eq_right hv]
  rw [hLHS, ← hpt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [treeWeight_mul_treeCondMeasure Φ hT hpos X]
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hiff : (T ⊆ violOf ∧ Disjoint violOf (freeConstraints Φ 𝒞 c₀ T)) ↔
      X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T) := by
    simp only [Finset.mem_inter, CSPFormula.mem_allViolSet_iff, CSPFormula.mem_solSet_iff, violOf]
    constructor
    · rintro ⟨hsub, hdisj⟩
      refine ⟨fun c hc => by simpa [CSPFormula.violates] using (Finset.mem_filter.mp (hsub hc)).2,
        fun c hc => ?_⟩
      have hnot := Finset.disjoint_right.mp hdisj hc
      cases hs : Φ.satisfies c X with
      | true => rfl
      | false =>
        exact absurd
          (Finset.mem_filter.mpr
            ⟨Finset.sdiff_subset hc, by simp [CSPFormula.violates, hs]⟩) hnot
    · rintro ⟨hviol, hsat⟩
      refine ⟨fun c hc =>
        Finset.mem_filter.mpr ⟨hT'.1 hc, by simp [CSPFormula.violates, hviol c hc]⟩, ?_⟩
      rw [Finset.disjoint_right]
      intro c hc hmem
      have hs := hsat c hc
      have hv := (Finset.mem_filter.mp hmem).2
      simp [CSPFormula.violates, hs] at hv
  dsimp only [violOf] at hiff
  by_cases h : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
  · simp only [h, hiff.mpr h, and_self, ↓reduceIte]
  · have hnot := mt hiff.mp h
    simp only [h, hnot, ↓reduceIte, zero_mul, mul_zero]

/-- **Parity-balance identity (Eq. 38)**:
`μ_{𝒞 \ {c₀}} 1[¬c₀] + ∑_{even T} w_T ν_T = ∑_{odd T} w_T ν_T`. -/
theorem parity_balance_identity (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (X : Assignment V Q) :
    (if Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) +
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card),
        treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X =
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card),
      treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X := by
  rw [distributional_twoTree_expansion Φ hc₀ hpos X]
  rw [← Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒞 c₀) (fun T => Even T.card)]
  have heven : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card),
        (-1 : ℝ) ^ (T.card - 1) * (treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X) =
      -(∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card),
        treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp (Finset.mem_filter.mp hT).1
    have hposT : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩
    have hev : Even T.card := (Finset.mem_filter.mp hT).2
    have hodd : Odd (T.card - 1) := by
      rcases hev with ⟨m, hm⟩
      refine ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow]; ring
  have hodd : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => ¬Even T.card),
        (-1 : ℝ) ^ (T.card - 1) * (treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X) =
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card),
        treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X := by
    have hfilt : (Φ.twoTrees 𝒞 c₀).filter (fun T => ¬Even T.card) =
        (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card) := by
      ext T; simp [Nat.not_even_iff_odd]
    rw [hfilt]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hoddT : Odd T.card := (Finset.mem_filter.mp hT).2
    have hev : Even (T.card - 1) := by
      rcases hoddT with ⟨m, hm⟩
      refine ⟨m, by omega⟩
    rw [hev.neg_one_pow, one_mul]
  rw [heven, hodd]; ring

/-- Scalar parity-balance identity (`main.tex:2447`):
`∑_{odd T} w_T - ∑_{even T} w_T = r_{𝒞, c₀}`. -/
theorem sum_odd_sub_even_treeWeight (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒞 c₀ T) -
      (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒞 c₀ T) =
    Φ.marginalViolProb 𝒞 c₀ := by
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Assignment V Q))) rfl
    fun X _ => parity_balance_identity Φ hc₀ hpos X
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)] at hsum
  have h1 : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card),
        ∑ X : Assignment V Q, treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X =
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒞 c₀ T :=
    Finset.sum_congr rfl fun T hT => sum_treeCondMeasure Φ (Finset.mem_filter.mp hT).1 hpos
  have h2 : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card),
        ∑ X : Assignment V Q, treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X =
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒞 c₀ T :=
    Finset.sum_congr rfl fun T hT => sum_treeCondMeasure Φ (Finset.mem_filter.mp hT).1 hpos
  have h3 : ∑ X : Assignment V Q,
        (if Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) =
      Φ.marginalViolProb 𝒞 c₀ := by
    rw [Φ.marginalViolProb_eq_condProb hc₀ (hpos _ (Finset.erase_subset _ _))]
    unfold condProb CSPFormula.solMeasure CSPFormula.partitionFun
    have hfilt : ∑ X : Assignment V Q,
          (if Φ.violates c₀ X = true then
            if X ∈ Φ.solSet (𝒞.erase c₀) then
              (1 : ℝ) / ((Φ.solSet (𝒞.erase c₀)).card : ℝ)
            else 0
          else 0) =
        ∑ X ∈ Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀),
          (1 : ℝ) / ((Φ.solSet (𝒞.erase c₀)).card : ℝ) := by
      have hterm : ∀ X : Assignment V Q,
          (if Φ.violates c₀ X = true then
            if X ∈ Φ.solSet (𝒞.erase c₀) then
              (1 : ℝ) / ((Φ.solSet (𝒞.erase c₀)).card : ℝ)
            else 0
          else 0) =
          if X ∈ Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀) then
            (1 : ℝ) / ((Φ.solSet (𝒞.erase c₀)).card : ℝ)
          else 0 := fun X => by
        have hv : Φ.violates c₀ X = true ↔ X ∈ Φ.violSet c₀ := by
          simp [CSPFormula.mem_violSet_iff, CSPFormula.violates]
        by_cases h1 : X ∈ Φ.violSet c₀ <;> by_cases h2 : X ∈ Φ.solSet (𝒞.erase c₀)
        · simp only [Finset.mem_inter, h1, h2, and_self, hv.mpr h1, ↓reduceIte]
        · simp only [Finset.mem_inter, h1, h2, and_false, hv.mpr h1, ↓reduceIte]
        · have hnv : ¬(Φ.violates c₀ X = true) := mt hv.mp h1
          rw [ite_eq_right hnv, ite_eq_right (by simp [h1])]
        · have hnv : ¬(Φ.violates c₀ X = true) := mt hv.mp h1
          rw [ite_eq_right hnv, ite_eq_right (by simp [h1])]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [h1, h2, h3] at hsum
  linarith

/-- Unnormalized pair measure `ν_even(T, X)` from Section 6.2 (`main.tex:2377-2381`). -/
@[expose] noncomputable def nuEven (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) : ℝ :=
  (if T ∈ Φ.twoTrees 𝒞 c₀ ∧ Even T.card then
    treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) +
  (if T = {c₀} ∧ Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0)

/-- Unnormalized pair measure `ν_odd(T, X)` from Section 6.2 (`main.tex:2382-2384`). -/
@[expose] noncomputable def nuOdd (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) : ℝ :=
  if T ∈ Φ.twoTrees 𝒞 c₀ ∧ Odd T.card then
    treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0

end DistributionalExpansion

end Papers.arxiv_2608_08616
