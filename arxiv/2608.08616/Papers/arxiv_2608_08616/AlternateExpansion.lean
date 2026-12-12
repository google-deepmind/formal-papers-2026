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

public import Papers.arxiv_2608_08616.TruncatedRecursion
public import Papers.arxiv_2608_08616.CostedPMF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.SpecialFunctions.LambertWSeries

/-!
# Section 5.1: Alternate 2-Tree Recursion, Cayley–Lambert W Bounds, and Local Sampling

This module provides the shared foundations for Sections 5 and 6 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Alternate $2$-tree recursion (Lemma 5.1, `lemma:2-tree-expansion-recursion-alternate`)**:
   `nbrTwoBase`, `nbrTwoList`, `nbrTwoPrefix`, `treeEvent`, `telescoping_nbrTwoBase_ratio`, and
   Eq. (25) `twoTree_expansion_alternate` (built on **Lemma 3.5** and Eq. (23)).
2. **Cayley–Lambert $W$ series bounds** (for **Lemma 5.5**, `lem:rooted-tree-coefficients`):
   Lagrange inversion identity `tsum_upsilon_mul_exp_neg`, finite partial-sum bound
   `sum_upsilon_pow_le_of_le_mul_exp_neg` (used in **Lemma 5.6** under **Condition 1.1**), and
   derivative partial-sum bound `sum_mul_upsilon_pow_le_of_le_mul_exp_neg` (used in **Lemma 6.3**).
3. **Local product sampling space (`LocalSampleSpace`)**: `localSampleSpaceEquiv`, `swapComplete`
   involution, `selectTreePMF`, exact selection-and-completion law Eq. (29)
   `selectTreePMF_prob_some`, and raw tree selection law `selectTree_raw_prob`.
-/

public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2608_08616

/-! ### 1. Alternate 2-Tree Recursion (Section 5.1 & Lemma 5.1) -/

section AlternateExpansion

section Combinatorial

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- Base subfamily `𝒟_0^T = 𝒞 \ Γ^{≤2}_𝒞(T)` outside distance `2` from `T` (Section 5.1). -/
@[expose] def nbrTwoBase (Φ : CSPFormula V Q C) (𝒞 T : Finset C) : Finset C :=
  𝒞 \ Φ.inclNbrTwo 𝒞 T

lemma mem_inclNbrTwo_of_mem (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c : C}
    (hcC : c ∈ 𝒞) (hcT : c ∈ T) : c ∈ Φ.inclNbrTwo 𝒞 T := by
  rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
  exact ⟨hcC, Or.inl hcT⟩

variable [LinearOrder C]

/-- Ordered list `[d_1^T, ..., d_{ι^T}^T]` enumerating `Γ^{≤2}_𝒞(T) \ {c₀}`
(Eq. 24, **Lemma 5.1**). -/
@[expose] def nbrTwoList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : List C :=
  ((Φ.inclNbrTwo 𝒞 T).erase c₀).sort (· ≤ ·)

/-- Telescoping subfamily `𝒟_i^T = (𝒞 \ Γ^{≤2}_𝒞(T)) ∪ {d_1^T, ..., d_i^T}` from **Lemma 5.1**. -/
@[expose] def nbrTwoPrefix (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (i : ℕ) : Finset C :=
  nbrTwoBase Φ 𝒞 T ∪ ((nbrTwoList Φ 𝒞 c₀ T).take i).toFinset

lemma nbrTwoPrefix_subset (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hc₀T : c₀ ∈ T) (hT : T ⊆ 𝒞) (i : ℕ) :
    nbrTwoPrefix Φ 𝒞 c₀ T i ⊆ 𝒞.erase c₀ := by
  refine Finset.union_subset ?_ ?_
  · intro c hc
    rw [nbrTwoBase, Finset.mem_sdiff] at hc
    rw [Finset.mem_erase]
    refine ⟨?_, hc.1⟩
    rintro rfl
    exact hc.2 (mem_inclNbrTwo_of_mem Φ (hT hc₀T) hc₀T)
  · intro c hc
    have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
    rw [Finset.mem_erase] at hmem ⊢
    exact ⟨hmem.1, (Finset.mem_filter.mp hmem.2).1⟩

lemma nbrTwoPrefix_card_lt (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hc₀T : c₀ ∈ T) (hT : T ⊆ 𝒞) (i : ℕ) :
    (nbrTwoPrefix Φ 𝒞 c₀ T i).card < 𝒞.card := by
  have hsub := nbrTwoPrefix_subset Φ hc₀T hT i
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem (hT hc₀T))

lemma nbrTwoList_getElem_mem_prefix (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (i : Fin (nbrTwoList Φ 𝒞 c₀ T).length) :
    (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2 ∈ nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1) := by
  rw [nbrTwoPrefix, Finset.mem_union]
  refine Or.inr (List.mem_toFinset.mpr ?_)
  have hlt : i.1 < ((nbrTwoList Φ 𝒞 c₀ T).take (i.1 + 1)).length := by
    rw [List.length_take]; omega
  have hget : ((nbrTwoList Φ 𝒞 c₀ T).take (i.1 + 1))[i.1]'hlt =
      (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2 := List.getElem_take
  rw [← hget]
  exact List.getElem_mem hlt

lemma nbrTwoList_length_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (nbrTwoList Φ 𝒞 c₀ T).length ≤ (D + 1) ^ 2 * T.card := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, _⟩
  let N1 (u : C) : Finset C := 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  let N2 (u : C) : Finset C := N1 u ∪ (N1 u).biUnion N1
  have hN1_le : ∀ u ∈ 𝒞, (N1 u).card ≤ D := fun u hu => hD u hu
  have hN2_le : ∀ u ∈ 𝒞, (N2 u).card ≤ D + D ^ 2 := fun u hu => by
    have hbi : ((N1 u).biUnion N1).card ≤ D ^ 2 := by
      calc ((N1 u).biUnion N1).card
          ≤ ∑ w ∈ N1 u, (N1 w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ N1 u, D := Finset.sum_le_sum fun w hw =>
            hN1_le w (Finset.mem_filter.mp hw).1
        _ = (N1 u).card * D := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ D * D := Nat.mul_le_mul_right D (hN1_le u hu)
        _ = D ^ 2 := (sq D).symm
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hN1_le u hu) hbi)
  have hsub : Φ.inclNbrTwo 𝒞 T ⊆ T ∪ T.biUnion N2 := by
    intro v hv
    rw [CSPFormula.inclNbrTwo, Finset.mem_filter] at hv
    rcases hv.2 with hvT | ⟨u, huT, hadj⟩
    · exact Finset.mem_union_left _ hvT
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huT, ?_⟩)
      rcases hadj.symm.2 with h1 | ⟨w, hw1, hw2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv.1, h1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨hw1.2.1, hw1⟩
        · exact Finset.mem_filter.mpr ⟨hv.1, hw2⟩
  have hcard1 : (Φ.inclNbrTwo 𝒞 T).card ≤ T.card + ∑ u ∈ T, (N2 u).card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum : ∑ u ∈ T, (N2 u).card ≤ (D + D ^ 2) * T.card := by
    calc ∑ u ∈ T, (N2 u).card
        ≤ ∑ _u ∈ T, (D + D ^ 2) := Finset.sum_le_sum fun u hu => hN2_le u (hT_sub hu)
      _ = T.card * (D + D ^ 2) := by simp only [Finset.sum_const, smul_eq_mul]
      _ = (D + D ^ 2) * T.card := Nat.mul_comm _ _
  have hlen : (nbrTwoList Φ 𝒞 c₀ T).length = ((Φ.inclNbrTwo 𝒞 T).erase c₀).card := by
    simp only [nbrTwoList, Finset.length_sort]
  have hpoly : 1 + (D + D ^ 2) ≤ (D + 1) ^ 2 := by
    have hsq : (D + 1) ^ 2 = D ^ 2 + 2 * D + 1 := by ring
    omega
  rw [hlen]
  calc ((Φ.inclNbrTwo 𝒞 T).erase c₀).card
      ≤ (Φ.inclNbrTwo 𝒞 T).card := Finset.card_erase_le
    _ ≤ T.card + (D + D ^ 2) * T.card := hcard1.trans (Nat.add_le_add_left hsum _)
    _ = (1 + (D + D ^ 2)) * T.card := by ring
    _ ≤ (D + 1) ^ 2 * T.card := Nat.mul_le_mul_right _ hpoly

lemma nbrTwoBase_union_nbrTwoList (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hc₀T : c₀ ∈ T) (hT : T ⊆ 𝒞) :
    nbrTwoBase Φ 𝒞 T ∪ (nbrTwoList Φ 𝒞 c₀ T).toFinset = 𝒞.erase c₀ := by
  ext c
  simp only [nbrTwoBase, nbrTwoList, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
    Finset.mem_sort, Finset.mem_erase]
  constructor
  · rintro (⟨hcC, hnot⟩ | ⟨hne, hcN⟩)
    · refine ⟨?_, hcC⟩
      rintro rfl
      exact hnot (mem_inclNbrTwo_of_mem Φ (hT hc₀T) hc₀T)
    · exact ⟨hne, (Finset.mem_filter.mp hcN).1⟩
  · rintro ⟨hne, hcC⟩
    by_cases hN : c ∈ Φ.inclNbrTwo 𝒞 T
    · exact Or.inr ⟨hne, hN⟩
    · exact Or.inl ⟨hcC, hN⟩

end Combinatorial

section Probabilistic

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- Local tree event `ℰ_T = (⋀_{c ∈ T} ¬c) ∧ free^(1)(T)` (used in Sections 5 and 6). -/
@[expose] def treeEvent (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    Finset (Assignment V Q) :=
  Φ.allViolSet T ∩ Φ.solSet (freeOne Φ 𝒞 c₀ T)

lemma uniformProb_treeEvent_inter_nbrTwoBase (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    uniformProb (treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)) =
      uniformProb (treeEvent Φ 𝒞 c₀ T) * uniformProb (Φ.solSet (nbrTwoBase Φ 𝒞 T)) := by
  have hdisj : Disjoint (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) (Φ.vblSet (nbrTwoBase Φ 𝒞 T)) :=
    disjoint_vblSet_of_not_inclNbrTwo Φ hT
  have hdep1 : DependsOnlyOn (treeEvent Φ 𝒞 c₀ T) (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) := by
    have hsub1 : Φ.vblSet T ⊆ Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T) :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
    have hsub2 : Φ.vblSet (freeOne Φ 𝒞 c₀ T) ⊆ Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T) :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right
    have h := dependsOnlyOn_inter
      (dependsOnlyOn_mono (dependsOnlyOn_allViolSet Φ T) hsub1)
      (dependsOnlyOn_mono (dependsOnlyOn_solSet Φ (freeOne Φ 𝒞 c₀ T)) hsub2)
    rwa [Finset.union_idempotent] at h
  exact uniformProb_inter_of_disjoint hdep1 (dependsOnlyOn_solSet Φ (nbrTwoBase Φ 𝒞 T)) hdisj

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
/-- Telescoping partition-function ratio
`Z(𝒟_0^T) / Z(𝒞 \ {c₀}) = ∏_{i=1}^{ι^T} (1 - r_{𝒟_i^T, d_i^T})⁻¹` from the proof of
**Lemma 5.1**. -/
lemma telescoping_nbrTwoBase_ratio (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    (Φ.partitionFun (nbrTwoBase Φ 𝒞 T) : ℝ) / (Φ.partitionFun (𝒞.erase c₀) : ℝ) =
      ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hnodup : (nbrTwoList Φ 𝒞 c₀ T).Nodup := Finset.sort_nodup _ _
  have hdisj : ∀ c ∈ nbrTwoList Φ 𝒞 c₀ T, c ∉ nbrTwoBase Φ 𝒞 T := by
    intro c hc hmem
    have hc' := (Finset.mem_sort (· ≤ ·)).mp hc
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_erase.mp hc').2
  have hpos' : ∀ i ≤ (nbrTwoList Φ 𝒞 c₀ T).length,
      0 < Φ.partitionFun (nbrTwoBase Φ 𝒞 T ∪ ((nbrTwoList Φ 𝒞 c₀ T).take i).toFinset) :=
    fun i _ => hpos _ ((nbrTwoPrefix_subset Φ hc₀T hT_sub i).trans (Finset.erase_subset _ _))
  have ht := telescoping_partitionFun_ratio Φ (nbrTwoBase Φ 𝒞 T) (nbrTwoList Φ 𝒞 c₀ T)
    hnodup hdisj hpos'
  rwa [nbrTwoBase_union_nbrTwoList Φ hc₀T hT_sub] at ht

/-- **Lemma 5.1 (`lemma:2-tree-expansion-recursion-alternate`, Eq. 25)**:
alternate $2$-tree recursion (derived from **Lemma 3.5**) expressing `r_{𝒞, c₀}` in terms of
unconditional local probabilities `ℙ[ℰ_T]` and telescoping reciprocal factors
`(1 - r_{𝒟_i^T, d_i^T})⁻¹`. -/
theorem twoTree_expansion_alternate (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    Φ.marginalViolProb 𝒞 c₀ =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (-1 : ℝ) ^ (T.card - 1) * uniformProb (treeEvent Φ 𝒞 c₀ T) *
          ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ := by
  rw [twoTree_expansion_refined Φ hc₀ hpos]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hcut := freeConstraints_sdiff_freeOne Φ hT
  have hfree_eq : freeConstraints Φ 𝒞 c₀ T = freeOne Φ 𝒞 c₀ T ∪ nbrTwoBase Φ 𝒞 T := by
    rw [nbrTwoBase, ← hcut]
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hsol_split : Φ.solSet (freeConstraints Φ 𝒞 c₀ T) =
      Φ.solSet (freeOne Φ 𝒞 c₀ T) ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T) := by
    rw [hfree_eq]
    exact Φ.solSet_union _ _
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hfree_pos : (0 : ℝ) < (Φ.partitionFun (freeConstraints Φ 𝒞 c₀ T) : ℝ) := by
    exact_mod_cast hpos _ Finset.sdiff_subset
  have hZ_erase_ne : (Φ.partitionFun (𝒞.erase c₀) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (hpos _ (Finset.erase_subset c₀ 𝒞))
  have hterm1 :
      condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
        ((Φ.partitionFun (freeConstraints Φ 𝒞 c₀ T) : ℝ) /
          (Φ.partitionFun (𝒞.erase c₀) : ℝ)) =
      uniformProb (treeEvent Φ 𝒞 c₀ T) *
        ((Φ.partitionFun (nbrTwoBase Φ 𝒞 T) : ℝ) / (Φ.partitionFun (𝒞.erase c₀) : ℝ)) := by
    have hnum : Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T) =
        treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T) := by
      rw [hsol_split, treeEvent, Finset.inter_assoc]
    have hprob := uniformProb_treeEvent_inter_nbrTwoBase Φ hT
    unfold uniformProb at hprob
    unfold condProb CSPFormula.partitionFun at hfree_pos hZ_erase_ne ⊢
    rw [hnum]
    have hcard_eq :
        ((treeEvent Φ 𝒞 c₀ T ∩ Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) =
        uniformProb (treeEvent Φ 𝒞 c₀ T) * ((Φ.solSet (nbrTwoBase Φ 𝒞 T)).card : ℝ) := by
      unfold uniformProb
      field_simp [ne_of_gt hQpos] at hprob ⊢
      linarith
    rw [hcard_eq]
    field_simp [ne_of_gt hfree_pos, hZ_erase_ne]
  rw [mul_assoc, hterm1, telescoping_nbrTwoBase_ratio Φ hT hpos, ← mul_assoc]

end Probabilistic

end AlternateExpansion

/-! ### 2. Cayley–Lambert W Lagrange Inversion and Derivative Series Bounds -/

section CayleySeries

private lemma mul_exp_neg_lt_exp_neg_one {x : ℝ} (hx1 : x < 1) :
    x * Real.exp (-x) < Real.exp (-1) := by
  have hlt : x < Real.exp (x - 1) := by
    have hne : x - 1 ≠ 0 := by linarith
    have h := Real.add_one_lt_exp hne
    linarith
  have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-x))
  have hexp : Real.exp (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  rwa [hexp] at hmul

/-- **Lagrange inversion identity (used with Lemma 5.5 in Lemma 5.6)**: for `0 ≤ x < 1`,
`∑_{t=1}^∞ υ_t (x e^{-x})^t = x`, derived from `PaperLib`'s `Real.tsum_treeSeriesTerm`. -/
theorem tsum_upsilon_mul_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' t : ℕ, (if t = 0 then (0 : ℝ) else upsilon t * (x * Real.exp (-x)) ^ t) = x := by
  set y : ℝ := x * Real.exp (-x)
  have hy0 : 0 ≤ y := mul_nonneg hx0 (Real.exp_pos _).le
  have hy_abs : |y| < Real.exp (-1) := by
    rw [abs_of_nonneg hy0]
    exact mul_exp_neg_lt_exp_neg_one hx1
  have htsum := Real.tsum_treeSeriesTerm hy_abs
  have hlam : Real.lambertW (-y) = -x := by
    have harg : -y = (-x) * Real.exp (-x) := by simp [y]
    rw [harg]
    exact Real.lambertW_mul_exp_self (by linarith)
  rw [hlam, neg_neg] at htsum
  rw [← htsum]
  refine tsum_congr fun t => ?_
  rw [Real.treeSeriesTerm_def]
  split_ifs with ht
  · rfl
  · simp [upsilon]

/-- Finite partial-sum upper bound from Lagrange inversion (used with **Lemma 5.5** in
**Lemma 5.6** under **Condition 1.1**): for `0 ≤ x < 1` and `0 ≤ z ≤ x e^{-x}`, every finite
sum `∑_{t=1}^N υ_t z^t` is at most `x`. -/
theorem sum_upsilon_pow_le_of_le_mul_exp_neg {x z : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hz0 : 0 ≤ z) (hz : z ≤ x * Real.exp (-x)) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, upsilon t * z ^ t ≤ x := by
  set y : ℝ := x * Real.exp (-x)
  have hy0 : 0 ≤ y := mul_nonneg hx0 (Real.exp_pos _).le
  have hy_lt : y < Real.exp (-1) := mul_exp_neg_lt_exp_neg_one hx1
  have hlam : Real.lambertW (-y) = -x := by
    rw [show -y = (-x) * Real.exp (-x) by simp [y]]
    exact Real.lambertW_mul_exp_self (by linarith)
  have hmono : ∑ t ∈ Finset.Icc 1 N, upsilon t * z ^ t ≤
      ∑ t ∈ Finset.Icc 1 N, Real.treeSeriesTerm t y := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
    rw [Real.treeSeriesTerm_of_ne_zero ht0]
    have hu0 : 0 ≤ upsilon t := by unfold upsilon; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz t) hu0
  have hpart := Real.treeSeriesPartialSum_le_neg_lambertW hy0 hy_lt N
  rw [Real.treeSeriesPartialSum_def, hlam, neg_neg] at hpart
  exact hmono.trans hpart

/-- Finite partial-sum derivative bound from `Real.tendsto_deriv_treeSeriesPartialSum_inv`
(used with **Lemma 5.5** in **Lemma 6.3**): for `0 ≤ y < 1`, `0 ≤ z ≤ y e^{-y}`, and any
`N : ℕ`, `∑_{t=1}^N t υ_t z^{t - 1} ≤ e^y / (1 - y)`. -/
theorem sum_mul_upsilon_pow_le_of_le_mul_exp_neg {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hz0 : 0 ≤ z) (hz : z ≤ y * Real.exp (-y)) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * upsilon t * z ^ (t - 1) ≤ Real.exp y / (1 - y) := by
  set w : ℝ := y * Real.exp (-y)
  have hw0 : 0 ≤ w := mul_nonneg hy0 (Real.exp_pos _).le
  have hw_abs : |w| < Real.exp (-1) := by
    rw [abs_of_nonneg hw0]; exact mul_exp_neg_lt_exp_neg_one hy1
  have hlam : Real.lambertW (-w) = -y := by
    rw [show -w = (-y) * Real.exp (-y) by simp [w]]
    exact Real.lambertW_mul_exp_self (by linarith)
  let F : ℕ → ℝ := fun M =>
    ∑ t ∈ Finset.Icc 1 M, ((t : ℝ) ^ (t - 1) / (((t - 1).factorial : ℕ) : ℝ)) * w ^ (t - 1)
  have htend : Tendsto F atTop (𝓝 (((1 + Real.lambertW (-w)) * Real.exp (Real.lambertW (-w)))⁻¹)) :=
    Real.tendsto_deriv_treeSeriesPartialSum_inv hw_abs
  have hlim_eq : ((1 + Real.lambertW (-w)) * Real.exp (Real.lambertW (-w)))⁻¹ =
      Real.exp y / (1 - y) := by
    rw [hlam, Real.exp_neg, ← sub_eq_add_neg]
    have h1y : 1 - y ≠ 0 := by linarith
    have hexp : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    field_simp [h1y, hexp]
  rw [hlim_eq] at htend
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun M => by
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [F]
    rw [hIcc, Finset.sum_insert (by simp)]
    have hnn : 0 ≤ (((M + 1 : ℕ) : ℝ) ^ (M + 1 - 1) / (((M + 1 - 1).factorial : ℕ) : ℝ)) *
        w ^ (M + 1 - 1) := by positivity
    linarith
  have hFN_le : F N ≤ Real.exp y / (1 - y) := ge_of_tendsto htend (by
    filter_upwards [Filter.eventually_ge_atTop N] with M hM
    exact hF_mono hM)
  have hterm_le : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * upsilon t * z ^ (t - 1) ≤ F N := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hfac : (t.factorial : ℝ) = (t : ℝ) * (((t - 1).factorial : ℕ) : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      simp [Nat.factorial_succ]
    have heq : (t : ℝ) * upsilon t = (t : ℝ) ^ (t - 1) / (((t - 1).factorial : ℕ) : ℝ) := by
      unfold upsilon
      have htne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      have hfne : (((t - 1).factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (t - 1)
      rw [hfac]; field_simp [htne, hfne]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz (t - 1)) (by positivity)
  exact hterm_le.trans hFN_le

end CayleySeries

/-! ### 3. Local Product Sampling Space and Exact Selection Law (Eq. 29) -/

section LocalSampling

/-- Finite product sample space `(localAssign, completion)` for Lines 1–6 of Algorithm 2:
independent assignments `localAssign c` for every constraint `c ∈ C` plus fresh product
completion values `completion`. -/
@[ext]
structure LocalSampleSpace (V : Type*) (Q : V → Type*) (C : Type*) where
  /-- Independent assignment drawn for each constraint `c ∈ C`. -/
  localAssign : C → Assignment V Q
  /-- Fresh product completion assignment `τ`. -/
  completion : Assignment V Q

/-- Equivalence between `LocalSampleSpace V Q C` and `(C → Assignment V Q) × Assignment V Q`. -/
@[expose] def localSampleSpaceEquiv (V : Type*) (Q : V → Type*) (C : Type*) :
    LocalSampleSpace V Q C ≃ (C → Assignment V Q) × Assignment V Q where
  toFun ω := (ω.localAssign, ω.completion)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma localSampleSpaceEquiv_apply {V : Type*} {Q : V → Type*} {C : Type*}
    (ω : LocalSampleSpace V Q C) :
    localSampleSpaceEquiv V Q C ω = (ω.localAssign, ω.completion) := rfl

@[simp] lemma localSampleSpaceEquiv_symm_apply {V : Type*} {Q : V → Type*} {C : Type*}
    (p : (C → Assignment V Q) × Assignment V Q) :
    (localSampleSpaceEquiv V Q C).symm p = ⟨p.1, p.2⟩ := rfl

instance instFintypeLocalSampleSpace {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [Fintype C] [DecidableEq C] :
    Fintype (LocalSampleSpace V Q C) :=
  Fintype.ofEquiv ((C → Assignment V Q) × Assignment V Q) (localSampleSpaceEquiv V Q C).symm

instance instNonemptyLocalSampleSpace {V : Type*} {Q : V → Type*} {C : Type*}
    [∀ v, Nonempty (Q v)] : Nonempty (LocalSampleSpace V Q C) :=
  Nonempty.map (localSampleSpaceEquiv V Q C).symm inferInstance

instance instDecidableEqLocalSampleSpace {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [∀ v, DecidableEq (Q v)] [Fintype C] :
    DecidableEq (LocalSampleSpace V Q C) :=
  (localSampleSpaceEquiv V Q C).decidableEq

lemma card_localSampleSpace {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [Fintype C] [DecidableEq C] :
    Fintype.card (LocalSampleSpace V Q C) =
      (∏ _c : C, Fintype.card (Assignment V Q)) * Fintype.card (Assignment V Q) := by
  rw [Fintype.card_congr (localSampleSpaceEquiv V Q C), Fintype.card_prod, Fintype.card_pi]

/-- Cardinality of a product-form event on `LocalSampleSpace V Q C`:
`{ω | (∀ c, ω.localAssign c ∈ Fset c) ∧ ω.completion ∈ A}` has size
`(∏ c, (Fset c).card) * A.card`. -/
lemma card_filter_localSampleSpace_product {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [Fintype C] [DecidableEq C]
    (Fset : C → Finset (Assignment V Q)) (A : Finset (Assignment V Q))
    [DecidablePred fun ω : LocalSampleSpace V Q C =>
      (∀ c : C, ω.localAssign c ∈ Fset c) ∧ ω.completion ∈ A] :
    (Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ c : C, ω.localAssign c ∈ Fset c) ∧ ω.completion ∈ A)).card =
      (∏ c : C, (Fset c).card) * A.card := by
  classical
  have hbij : (Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ c : C, ω.localAssign c ∈ Fset c) ∧ ω.completion ∈ A)).card =
      ((Fintype.piFinset Fset) ×ˢ A).card := by
    refine Finset.card_bij (fun ω _ => localSampleSpaceEquiv V Q C ω) ?_ ?_ ?_
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨hpi, hA⟩
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hpi, hA⟩
    · intro ω₁ _ ω₂ _ heq
      exact (localSampleSpaceEquiv V Q C).injective heq
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hpi, hA⟩
      refine ⟨(localSampleSpaceEquiv V Q C).symm p, ?_,
        (localSampleSpaceEquiv V Q C).apply_symm_apply p⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mp hpi, hA⟩
  rw [hbij, Finset.card_product, Fintype.card_piFinset]

section SwapCore

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V]

/-- Set of constraints in `𝒞` violated by their independent local assignments `σ c`. -/
@[expose] def violSetOfLocal (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (σ : C → Assignment V Q) : Finset C :=
  𝒞.filter (fun c => Φ.violates c (σ c) = true)

/-- Completed global assignment `X` on `V` retaining `(σ_c)_{c ∈ T}` on `vbl(T)` and
using `τ` on all other variables (Line 5 of Algorithm 2). -/
@[expose] noncomputable def completeAssign (Φ : CSPFormula V Q C) (T : Finset C)
    (σ : C → Assignment V Q) (τ : Assignment V Q) : Assignment V Q :=
  fun v =>
    if h : ∃ c ∈ T, v ∈ Φ.vbl c then σ (Classical.choose h) v else τ v

private lemma unique_mem_of_indep (Φ : CSPFormula V Q C) {𝒞 T : Finset C}
    (hT_sub : T ⊆ 𝒞) (hindep : ∀ u ∈ T, ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj u w)
    {c₁ c₂ : C} (hc₁ : c₁ ∈ T) (hc₂ : c₂ ∈ T) {v : V}
    (hv₁ : v ∈ Φ.vbl c₁) (hv₂ : v ∈ Φ.vbl c₂) : c₁ = c₂ := by
  by_contra hne
  have hadj : (Φ.depGraph 𝒞).Adj c₁ c₂ :=
    ⟨hT_sub hc₁, hT_sub hc₂, hne, ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩⟩
  exact hindep c₁ hc₁ c₂ hc₂ hadj

lemma completeAssign_apply_of_mem (Φ : CSPFormula V Q C) {𝒞 T : Finset C}
    (hT_sub : T ⊆ 𝒞) (hindep : ∀ u ∈ T, ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj u w)
    (σ : C → Assignment V Q) (τ : Assignment V Q)
    {c : C} (hc : c ∈ T) {v : V} (hv : v ∈ Φ.vbl c) :
    completeAssign Φ T σ τ v = σ c v := by
  have hex : ∃ c' ∈ T, v ∈ Φ.vbl c' := ⟨c, hc, hv⟩
  simp only [completeAssign, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq := unique_mem_of_indep Φ hT_sub hindep hspec.1 hc hspec.2 hv
  rw [heq]

lemma completeAssign_restrict_of_mem (Φ : CSPFormula V Q C) {𝒞 T : Finset C}
    (hT_sub : T ⊆ 𝒞) (hindep : ∀ u ∈ T, ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj u w)
    (σ : C → Assignment V Q) (τ : Assignment V Q) {c : C} (hc : c ∈ T) :
    restrictAssign (completeAssign Φ T σ τ) (Φ.vbl c) = restrictAssign (σ c) (Φ.vbl c) := by
  ext ⟨v, hv⟩
  exact completeAssign_apply_of_mem Φ hT_sub hindep σ τ hc hv

/-- Scope-swapping involution on `LocalSampleSpace` exchanging `ω.localAssign c v` and
`ω.completion v` for every `c ∈ T` and `v ∈ Φ.vbl c`. -/
@[expose] noncomputable def swapComplete [DecidableEq C] (Φ : CSPFormula V Q C) (T : Finset C)
    (ω : LocalSampleSpace V Q C) : LocalSampleSpace V Q C where
  localAssign c v := if c ∈ T ∧ v ∈ Φ.vbl c then ω.completion v else ω.localAssign c v
  completion := completeAssign Φ T ω.localAssign ω.completion

lemma swapComplete_localAssign_of_notMem [DecidableEq C] (Φ : CSPFormula V Q C)
    {T : Finset C} {c : C} (hc : c ∉ T) (ω : LocalSampleSpace V Q C) :
    (swapComplete Φ T ω).localAssign c = ω.localAssign c := by
  ext v
  simp only [swapComplete, hc, false_and, ↓reduceIte]

lemma swapComplete_restrict_of_mem [DecidableEq C] (Φ : CSPFormula V Q C)
    {T : Finset C} {c : C} (hc : c ∈ T) (ω : LocalSampleSpace V Q C) :
    restrictAssign ((swapComplete Φ T ω).localAssign c) (Φ.vbl c) =
      restrictAssign ω.completion (Φ.vbl c) := by
  ext ⟨v, hv⟩
  simp only [restrictAssign, swapComplete, hc, hv, and_self, ↓reduceIte]

lemma swapComplete_involutive [DecidableEq C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C}
    (hT_sub : T ⊆ 𝒞) (hindep : ∀ u ∈ T, ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj u w) :
    Function.Involutive (swapComplete Φ T) := by
  intro ω
  refine LocalSampleSpace.ext ?_ ?_
  · ext c v
    dsimp only [swapComplete]
    split_ifs with h
    · exact completeAssign_apply_of_mem Φ hT_sub hindep ω.localAssign ω.completion h.1 h.2
    · rfl
  · ext v
    dsimp only [swapComplete]
    by_cases hex : ∃ c ∈ T, v ∈ Φ.vbl c
    · rcases hex with ⟨c, hc, hv⟩
      rw [completeAssign_apply_of_mem Φ hT_sub hindep _ _ hc hv]
      simp only [hc, hv, and_self, ↓reduceIte]
    · simp only [completeAssign, hex, ↓reduceDIte]

end SwapCore

section SelectionLaw

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

omit [∀ v, Nonempty (Q v)] [LinearOrder C] in
private lemma card_filter_swapComplete_eq (Φ : CSPFormula V Q C) {𝒞 T R : Finset C}
    (hT_sub : T ⊆ 𝒞) (hindep : ∀ u ∈ T, ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj u w)
    (hR_sub : R ⊆ 𝒞) (hdisjTR : Disjoint T R) (E : Finset (Assignment V Q)) :
    (Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
        completeAssign Φ T ω.localAssign ω.completion ∈ E)).card =
      (Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧
        ω.completion ∈ Φ.allViolSet T ∩ E)).card := by
  classical
  refine Finset.card_bij (fun ω _ => swapComplete Φ T ω) ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_allViolSet_iff] at hω ⊢
    rcases hω with ⟨hTsub, hdisjR, hE⟩
    refine ⟨fun b hb => ?_, fun c hc => ?_, hE⟩
    · have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
      rw [swapComplete_localAssign_of_notMem Φ hbT ω]
      have hnot : b ∉ violSetOfLocal Φ 𝒞 ω.localAssign := Finset.disjoint_right.mp hdisjR hb
      cases hs : Φ.satisfies b (ω.localAssign b) with
      | true => rfl
      | false =>
        exact absurd (Finset.mem_filter.mpr ⟨hR_sub hb, by simp [CSPFormula.violates, hs]⟩) hnot
    · have hrestr := completeAssign_restrict_of_mem Φ hT_sub hindep ω.localAssign ω.completion hc
      have hv := (Finset.mem_filter.mp (hTsub hc)).2
      simpa [swapComplete, CSPFormula.violates, CSPFormula.satisfies, hrestr] using hv
  · intro ω₁ _ ω₂ _ heq
    exact (swapComplete_involutive Φ hT_sub hindep).injective heq
  · intro ω' hω'
    refine ⟨swapComplete Φ T ω', ?_, swapComplete_involutive Φ hT_sub hindep ω'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_allViolSet_iff] at hω' ⊢
    rcases hω' with ⟨hRsat, hTviol, hE⟩
    have hcomp : completeAssign Φ T (swapComplete Φ T ω').localAssign
        (swapComplete Φ T ω').completion = ω'.completion :=
      congrArg LocalSampleSpace.completion (swapComplete_involutive Φ hT_sub hindep ω')
    refine ⟨fun c hc => ?_, ?_, by rwa [hcomp]⟩
    · refine Finset.mem_filter.mpr ⟨hT_sub hc, ?_⟩
      have hrestr := swapComplete_restrict_of_mem Φ hc ω'
      simp only [CSPFormula.violates, CSPFormula.satisfies, hrestr]
      simpa [CSPFormula.satisfies] using congrArg Bool.not (hTviol c hc)
    · rw [Finset.disjoint_right]
      intro b hb hmem
      have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
      have hv := (Finset.mem_filter.mp hmem).2
      rw [swapComplete_localAssign_of_notMem Φ hbT ω'] at hv
      simp [CSPFormula.violates, hRsat b hb] at hv

omit [∀ v, DecidableEq (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C] in
private lemma card_filter_sat_div_card_eq_one_sub_violProb (Φ : CSPFormula V Q C) (b : C) :
    ((Finset.univ.filter (fun a : Assignment V Q => Φ.satisfies b a = true)).card : ℝ) /
      (Fintype.card (Assignment V Q) : ℝ) = 1 - Φ.violProb b := by
  classical
  have hQne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
  have hdisj : Disjoint
      (Finset.univ.filter (fun a : Assignment V Q => Φ.satisfies b a = true)) (Φ.violSet b) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (CSPFormula.mem_violSet_iff Φ b a).mp ha2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Finset.univ.filter (fun a : Assignment V Q => Φ.satisfies b a = true) ∪
      Φ.violSet b = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      CSPFormula.mem_violSet_iff, iff_true]
    cases Φ.satisfies b a <;> simp
  have hcomp_card :
      (Finset.univ.filter (fun a : Assignment V Q => Φ.satisfies b a = true)).card +
        (Φ.violSet b).card = Fintype.card (Assignment V Q) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcast : ((Finset.univ.filter (fun a : Assignment V Q =>
        Φ.satisfies b a = true)).card : ℝ) =
      (Fintype.card (Assignment V Q) : ℝ) - ((Φ.violSet b).card : ℝ) := by
    have hsum : ((Finset.univ.filter (fun a : Assignment V Q =>
          Φ.satisfies b a = true)).card : ℝ) + ((Φ.violSet b).card : ℝ) =
        (Fintype.card (Assignment V Q) : ℝ) := by exact_mod_cast hcomp_card
    linarith
  unfold CSPFormula.violProb uniformProb
  rw [hcast]
  field_simp [hQne]

private lemma card_filter_local_event (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (E : Finset (Assignment V Q)) :
    let R := canonicalRejected Φ 𝒞 c₀ T
    ((Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
        completeAssign Φ T ω.localAssign ω.completion ∈ E)).card : ℝ) /
      (Fintype.card (LocalSampleSpace V Q C) : ℝ) =
    uniformProb (Φ.allViolSet T ∩ E) * ∏ b ∈ R, (1 - Φ.violProb b) := by
  intro R
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, hT_tree⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hdisjTR : Disjoint T R := by
    have h := hspec.disjoint_accepted_rejected
    rwa [hfix] at h
  have hbij := card_filter_swapComplete_eq Φ hT_sub hT_tree.indep hspec.rejected_sub hdisjTR E
  let Fset : C → Finset (Assignment V Q) := fun c =>
    if c ∈ R then Finset.univ.filter (fun a => Φ.satisfies c a = true) else Finset.univ
  have hfilt_eq : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧
        ω.completion ∈ Φ.allViolSet T ∩ E) =
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ c : C, ω.localAssign c ∈ Fset c) ∧ ω.completion ∈ Φ.allViolSet T ∩ E) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fset]
    refine and_congr_left' ⟨fun hR c => ?_, fun hpi b hb => ?_⟩
    · split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR c hc⟩
      · exact Finset.mem_univ _
    · have h := hpi b
      simp only [hb, ↓reduceIte] at h
      exact (Finset.mem_filter.mp h).2
  rw [hbij, hfilt_eq, card_filter_localSampleSpace_product, card_localSampleSpace]
  push_cast
  have hQne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  have hprod : ∏ c : C, ((Fset c).card : ℝ) / (Fintype.card (Assignment V Q) : ℝ) =
      ∏ b ∈ R, (1 - Φ.violProb b) := by
    rw [← Finset.prod_subset (Finset.subset_univ R)]
    · refine Finset.prod_congr rfl fun b hb => ?_
      simp only [Fset, hb, ↓reduceIte]
      exact card_filter_sat_div_card_eq_one_sub_violProb Φ b
    · intro c _ hcR
      simp only [Fset, hcR, ↓reduceIte, Finset.card_univ]
      exact div_self hQne
  rw [hprod, mul_comm]
  rfl

/-- Outcome of Lines 1–6 of Algorithm 2 (`RandMargEst`) on sample `ω` with
deferred-decision oracle query count and local step count
(**Remark 5.2**, `remark:efficient-implementation`).

**Modeling disclosure:** The step count `(maxWidth + 1) * ((maxDepDeg + 1) ^ 2 * |T| + 1)` is
a closed-form worst-case charge, not a count of the operations of an explicit BFS over the
dependency graph. The query count `|T| + |R| + |free^(1)(T)|` is likewise computed from the
outcome rather than by running an oracle interaction. -/
@[expose] noncomputable def selectTreeOutcome (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (ω : LocalSampleSpace V Q C) : CostedOutcome (Option (Finset C)) :=
  let S := violSetOfLocal Φ 𝒞 ω.localAssign
  if c₀ ∈ S then
    let T := canonicalTree Φ 𝒞 c₀ S
    let R := canonicalRejected Φ 𝒞 c₀ S
    let F := freeOne Φ 𝒞 c₀ T
    let q := T.card + R.card + F.card
    let t := (Φ.maxWidth 𝒞 + 1) * ((Φ.maxDepDeg 𝒞 + 1) ^ 2 * T.card + 1)
    if completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet F then
      ⟨some T, q, t⟩
    else
      ⟨none, q, t⟩
  else
    ⟨none, 1, 1⟩

/-- Cost-tracked distribution of Stage 1 (Lines 1–6) of Algorithm 2. -/
@[expose] noncomputable def selectTreePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    CostedPMF (Option (Finset C)) :=
  (uniformPMF (LocalSampleSpace V Q C)).map (selectTreeOutcome Φ 𝒞 c₀)

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] in
/-- Characterization of local violation sets producing a given canonical $2$-tree `T`:
`c₀ ∈ S(σ) ∧ Tree(S(σ)) = T` iff `T ⊆ S(σ)` and `S(σ)` is disjoint from `R(T)`. -/
lemma canonicalTree_violSetOfLocal_eq_iff (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (σ : C → Assignment V Q) :
    (c₀ ∈ violSetOfLocal Φ 𝒞 σ ∧ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 σ) = T) ↔
      (T ⊆ violSetOfLocal Φ 𝒞 σ ∧
        Disjoint (violSetOfLocal Φ 𝒞 σ) (canonicalRejected Φ 𝒞 c₀ T)) := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hSub : violSetOfLocal Φ 𝒞 σ ⊆ 𝒞 := Finset.filter_subset _ _
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hdisjTR : Disjoint T (canonicalRejected Φ 𝒞 c₀ T) := by
    have h := hspec.disjoint_accepted_rejected
    rwa [canonicalTree_fixed_point Φ hT] at h
  rw [show (c₀ ∈ violSetOfLocal Φ 𝒞 σ ∧ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 σ) = T) ↔
      (violSetOfLocal Φ 𝒞 σ ⊆ 𝒞 ∧ c₀ ∈ violSetOfLocal Φ 𝒞 σ ∧
        canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 σ) = T) from
      ⟨fun h => ⟨hSub, h⟩, fun h => h.2⟩, canonicalTree_eq_iff Φ hT]
  constructor
  · rintro ⟨S, hS, hEq⟩
    refine ⟨hEq ▸ Finset.subset_union_right, ?_⟩
    rw [hEq, Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_left.mpr fun c hcS hcR =>
        (Finset.mem_sdiff.mp (hS hcS)).2 (Finset.mem_union_right _ hcR), hdisjTR⟩
  · rintro ⟨hTsub, hdisj⟩
    refine ⟨violSetOfLocal Φ 𝒞 σ \ T, ?_, (Finset.sdiff_union_of_subset hTsub).symm⟩
    intro c hc
    rw [Finset.mem_sdiff] at hc
    rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨hSub hc.1, not_or.mpr ⟨hc.2, Finset.disjoint_left.mp hdisj hc.1⟩⟩

/-- **Eq. (29) (`eq:single-tree-selection`)**: exact probability of selecting `T ∈ 𝔗_{𝒞, c₀}`
and passing the completion test. -/
theorem selectTreePMF_prob_some (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.val = some T) =
      uniformProb (treeEvent Φ 𝒞 c₀ T) *
        ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 - Φ.violProb b) := by
  classical
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, hc₀T, _⟩
  rw [selectTreePMF, pmfProb_map, pmfProb_uniformOfFintype]
  have hfilt : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (selectTreeOutcome Φ 𝒞 c₀ ω).val = some T) =
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) (canonicalRejected Φ 𝒞 c₀ T) ∧
        completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet (freeOne Φ 𝒞 c₀ T)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, selectTreeOutcome]
    have hchar := canonicalTree_violSetOfLocal_eq_iff Φ hT ω.localAssign
    by_cases hc₀ : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
    · simp only [hc₀, ↓reduceIte]
      by_cases hcomp : completeAssign Φ (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign))
          ω.localAssign ω.completion ∈
          Φ.solSet (freeOne Φ 𝒞 c₀ (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)))
      · simp only [hcomp, ↓reduceIte, Option.some.injEq]
        refine ⟨fun hTeq => ?_, fun ⟨h1, h2, _⟩ => (hchar.mpr ⟨h1, h2⟩).2⟩
        have ⟨h1, h2⟩ := hchar.mp ⟨hc₀, hTeq⟩
        exact ⟨h1, h2, hTeq ▸ hcomp⟩
      · simp only [hcomp, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨h1, h2, h3⟩
        exact hcomp ((hchar.mpr ⟨h1, h2⟩).2.symm ▸ h3)
    · simp only [hc₀, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨h1, _, _⟩
      exact hc₀ (h1 hc₀T)
  rw [hfilt]
  exact card_filter_local_event Φ hT (Φ.solSet (freeOne Φ 𝒞 c₀ T))

omit [∀ v, DecidableEq (Q v)] in
/-- Exact selection probability before the completion test:
`Pr[c₀ ∈ S(σ) ∧ Tree(S(σ)) = T] = (∏_{c ∈ T} p_c) * (∏_{b ∈ R(T)} (1 - p_b))`. -/
theorem selectTree_raw_prob (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (uniformPMF (LocalSampleSpace V Q C))
      (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) = T) =
      (∏ c ∈ T, Φ.violProb c) * ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 - Φ.violProb b) := by
  classical
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, hT_tree⟩
  rw [pmfProb_uniformOfFintype]
  have hfilt : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) = T) =
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) (canonicalRejected Φ 𝒞 c₀ T) ∧
        completeAssign Φ T ω.localAssign ω.completion ∈
          (Finset.univ : Finset (Assignment V Q))) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact canonicalTree_violSetOfLocal_eq_iff Φ hT ω.localAssign
  rw [hfilt, card_filter_local_event Φ hT Finset.univ, Finset.inter_univ]
  congr 1
  exact uniformProb_allViolSet_of_indep Φ hT_sub hT_tree.indep

/-- Non-`none` probability of Stage 1 is bounded by `p_{c₀}`. -/
lemma selectTreePMF_prob_ne_none_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (_hc₀ : c₀ ∈ 𝒞) :
    pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.val ≠ none) ≤ Φ.violProb c₀ := by
  classical
  rw [selectTreePMF, pmfProb_map, pmfProb_uniformOfFintype]
  have hsub : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (selectTreeOutcome Φ 𝒞 c₀ ω).val ≠ none) ⊆
      Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        Φ.violates c₀ (ω.localAssign c₀) = true) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    by_contra hnot
    have hc₀not : c₀ ∉ violSetOfLocal Φ 𝒞 ω.localAssign :=
      fun h => hnot (Finset.mem_filter.mp h).2
    simp [selectTreeOutcome, hc₀not] at hω
  have hcard : ((Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        Φ.violates c₀ (ω.localAssign c₀) = true)).card : ℝ) /
      (Fintype.card (LocalSampleSpace V Q C) : ℝ) = Φ.violProb c₀ := by
    let Fset : C → Finset (Assignment V Q) := fun c =>
      if c = c₀ then Φ.violSet c₀ else Finset.univ
    have heq : Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          Φ.violates c₀ (ω.localAssign c₀) = true) =
        Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          (∀ c : C, ω.localAssign c ∈ Fset c) ∧
          ω.completion ∈ (Finset.univ : Finset (Assignment V Q))) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fset]
      refine ⟨fun hv c => ?_, fun hpi => ?_⟩
      · split_ifs with h
        · subst h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        · exact Finset.mem_univ _
      · have h := hpi c₀
        simp only [↓reduceIte] at h
        exact (Finset.mem_filter.mp h).2
    rw [heq, card_filter_localSampleSpace_product, card_localSampleSpace, Finset.card_univ]
    push_cast
    have hQne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Fintype.card_pos (α := Assignment V Q))
    rw [mul_div_mul_right _ _ hQne, ← Finset.prod_div_distrib, Finset.prod_eq_single c₀]
    · simp [Fset, CSPFormula.violProb, uniformProb]
    · intro c _ hne
      simp only [Fset, hne, ↓reduceIte, Finset.card_univ]
      exact div_self hQne
    · intro h
      exact absurd (Finset.mem_univ c₀) h
  rw [← hcard]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

end SelectionLaw

end LocalSampling

end Papers.arxiv_2608_08616
