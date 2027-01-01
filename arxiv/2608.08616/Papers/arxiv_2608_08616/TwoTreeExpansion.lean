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

public import Papers.arxiv_2608_08616.TwoTreeCanonical
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Canonical 2-Tree Expansion and Correlation Decay

This module re-exports `Papers.arxiv_2608_08616.TwoTreeCanonical` (Section 3.2: **Algorithm 1**
`Alg:gen-tree`, **Lemma 3.2** `lem:property-2-tree`, **Definition 3.3** `def:bad-and-free`,
**Lemma 3.4** `lem:property-gen-tree`, visited-set independence, and flip coupling) and formalizes
the remaining results of Section 3 of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and
Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Constraint marginal probability** `marginalViolProb` ($r_{\mathcal{C},c_0}$) and
   **Lemma 3.1** (`lem:marginal-bound`): $0 \le r_{\mathcal{C},c_0} \le 1.2 p$.
2. **2-Tree Expansion (Lemma 3.5, `lemma:2-tree-expansion-recursion`)**: pointwise
   inclusion–exclusion identity Eq. (11), refined form Eq. (12), and telescoping
   recurrence Eq. (10).
3. **Correlation Decay (Lemma 3.6, `lem:2-tree-expansion-correlation-decay`, and Claim 3.7,
   `claim:product-lipshitz`)**: product Lipschitz bound Eq. (18), single-tree bound Eq. (14),
   and total sensitivity bound Eq. (15) (both for any subfamily
   $\mathcal{F} \subseteq \mathfrak{T}_{\mathcal{C},c_0}$ and for the full family).
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Constraint Marginal Probability (Section 3.1 & Lemma 3.1) -/

section MarginalProbability

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]

/-- Constraint marginal violation probability `r_{𝒞, c₀} = 1 - Z(𝒞) / Z(𝒞 \ {c₀})` (Eq. 8). -/
@[expose] noncomputable def CSPFormula.marginalViolProb (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (c₀ : C) : ℝ :=
  1 - (Φ.partitionFun 𝒞 : ℝ) / (Φ.partitionFun (𝒞.erase c₀) : ℝ)

lemma CSPFormula.marginalViolProb_eq_condProb [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) (hpos : 0 < Φ.partitionFun (𝒞.erase c₀)) :
    Φ.marginalViolProb 𝒞 c₀ = condProb (Φ.violSet c₀) (Φ.solSet (𝒞.erase c₀)) := by
  unfold CSPFormula.marginalViolProb condProb CSPFormula.partitionFun
  have hsplit := Φ.partitionFun_erase_eq_add hc₀
  have hden : ((Φ.solSet (𝒞.erase c₀)).card : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  unfold CSPFormula.partitionFun at hsplit
  have hsplitR : ((Φ.solSet (𝒞.erase c₀)).card : ℝ) =
      ((Φ.solSet 𝒞).card : ℝ) + ((Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card : ℝ) := by
    exact_mod_cast hsplit
  field_simp [hden]
  linarith

lemma CSPFormula.one_sub_marginalViolProb (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (c₀ : C) :
    1 - Φ.marginalViolProb 𝒞 c₀ =
      (Φ.partitionFun 𝒞 : ℝ) / (Φ.partitionFun (𝒞.erase c₀) : ℝ) := by
  unfold CSPFormula.marginalViolProb
  ring

/-- **Lemma 3.1 (`lem:marginal-bound`)**: under Condition 1.1 (`4 e p (D+1)^2 ≤ 1`),
`0 ≤ r_{𝒞, c₀} ≤ 1.2 p` for every `c₀ ∈ 𝒞`. -/
theorem CSPFormula.marginalViolProb_bounds [∀ v, Nonempty (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    0 ≤ Φ.marginalViolProb 𝒞 c₀ ∧ Φ.marginalViolProb 𝒞 c₀ ≤ (1.2 : ℝ) * p := by
  classical
  have hsub : Φ.SatisfiesCountingLLL (𝒞.erase c₀) p D := h.mono (Finset.erase_subset c₀ 𝒞)
  have hpos : 0 < Φ.partitionFun (𝒞.erase c₀) := Φ.partitionFun_pos_of_countingLLL hsub
  rw [Φ.marginalViolProb_eq_condProb hc₀ hpos]
  refine ⟨condProb_nonneg _ _, ?_⟩
  have hcond := Φ.condProb_le_of_countingLLL hsub (Φ.violSet c₀) (Φ.vbl c₀)
    (dependsOnlyOn_violSet Φ c₀)
  obtain ⟨_, h12p_lt, hstep⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
  have hfilter_sub :
      (𝒞.erase c₀).filter (fun c => (Φ.vbl c ∩ Φ.vbl c₀).Nonempty) ⊆
        𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj c₀ c) := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_erase] at hc
    rcases hc with ⟨⟨hne, hcC⟩, ⟨v, hv⟩⟩
    exact Finset.mem_filter.mpr
      ⟨hcC, hc₀, hcC, hne.symm, ⟨v, by simpa [Finset.inter_comm] using hv⟩⟩
  have hcard_le : ((𝒞.erase c₀).filter (fun c => (Φ.vbl c ∩ Φ.vbl c₀).Nonempty)).card ≤ D :=
    (Finset.card_le_card hfilter_sub).trans (h.depDeg_le c₀ hc₀)
  have hbase_pos : 0 < 1 - (1.2 : ℝ) * p := sub_pos.mpr h12p_lt
  have hpow_le : (1 - (1.2 : ℝ) * p) ^ D ≤
      (1 - (1.2 : ℝ) * p) ^
        ((𝒞.erase c₀).filter (fun c => (Φ.vbl c ∩ Φ.vbl c₀).Nonempty)).card :=
    pow_le_pow_of_le_one (le_of_lt hbase_pos) (by linarith [h.p_nonneg]) hcard_le
  have hinv_le : ((1 - (1.2 : ℝ) * p) ^
      ((𝒞.erase c₀).filter (fun c => (Φ.vbl c ∩ Φ.vbl c₀).Nonempty)).card)⁻¹ ≤
      ((1 - (1.2 : ℝ) * p) ^ D)⁻¹ :=
    inv_anti₀ (pow_pos hbase_pos D) hpow_le
  calc condProb (Φ.violSet c₀) (Φ.solSet (𝒞.erase c₀))
      ≤ uniformProb (Φ.violSet c₀) *
          ((1 - (1.2 : ℝ) * p) ^
            ((𝒞.erase c₀).filter (fun c => (Φ.vbl c ∩ Φ.vbl c₀).Nonempty)).card)⁻¹ := hcond
    _ ≤ p * ((1 - (1.2 : ℝ) * p) ^ D)⁻¹ :=
        mul_le_mul (h.violProb_le c₀ hc₀) hinv_le (by positivity) h.p_nonneg
    _ ≤ (1.2 : ℝ) * p := by
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hbase_pos D)]
        exact hstep

end MarginalProbability

/-! ### 2. Two-Tree Expansion (Section 3.3 & Lemma 3.5) -/

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (E : Finset α) :
    ∑ S ∈ E.powerset, (-1 : ℝ) ^ S.card = if E = ∅ then 1 else 0 := by
  induction E using Finset.induction with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∑ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card =
            -(∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [hneg, add_neg_cancel]
        simp [Finset.insert_ne_empty]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun u => u.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro x hx hximg
      rw [Finset.mem_image] at hximg
      rcases hximg with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))

/-- Alternating sum over subsets of `B` containing a distinguished element `c₀ ∈ B`. -/
private lemma sum_powerset_mem_neg_one_pow {α : Type*} [DecidableEq α]
    {B : Finset α} {c₀ : α} (hc₀B : c₀ ∈ B) :
    ∑ 𝒟 ∈ B.powerset.filter (fun 𝒟 => c₀ ∈ 𝒟), (-1 : ℝ) ^ (𝒟.card - 1) =
      if B = {c₀} then (1 : ℝ) else 0 := by
  have hbij : ∑ 𝒟 ∈ B.powerset.filter (fun 𝒟 => c₀ ∈ 𝒟), (-1 : ℝ) ^ (𝒟.card - 1) =
      ∑ S ∈ (B.erase c₀).powerset, (-1 : ℝ) ^ S.card := by
    refine Finset.sum_bij (fun 𝒟 _ => 𝒟.erase c₀) ?_ ?_ ?_ ?_
    · intro 𝒟 h𝒟
      rw [Finset.mem_filter, Finset.mem_powerset] at h𝒟
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase c₀ h𝒟.1)
    · intro 𝒟₁ h₁ 𝒟₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨insert c₀ S, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨hc₀B,
          hS.trans (Finset.erase_subset c₀ B)⟩, Finset.mem_insert_self c₀ S⟩
      · exact Finset.erase_insert (fun h => (Finset.mem_erase.mp (hS h)).1 rfl)
    · intro 𝒟 h𝒟
      rw [Finset.mem_filter] at h𝒟
      rw [Finset.card_erase_of_mem h𝒟.2]
  rw [hbij, sum_powerset_neg_one_pow (B.erase c₀)]
  have hiff : B.erase c₀ = ∅ ↔ B = {c₀} := by
    constructor
    · intro hemp
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx => by_contra fun hne => ?_, fun h => h ▸ hc₀B⟩
      have hmem : x ∈ B.erase c₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty x hmem
    · rintro rfl; simp
  by_cases h : B = {c₀}
  · simp [h]
  · simp [h, mt hiff.mp h]

section TwoTreeExpansionSection

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Fiber bijection over `{𝒟 ⊆ B | c₀ ∈ 𝒟 ∧ Tree(𝒟) = T}` when `T ⊆ B`. -/
private lemma twoTree_fiber_sum_of_subset (Φ : CSPFormula V Q C) {𝒞 B T : Finset C} {c₀ : C}
    (hB : B ⊆ 𝒞) (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hTB : T ⊆ B) :
    ∑ 𝒟 ∈ (B.powerset.filter (fun 𝒟 => c₀ ∈ 𝒟)).filter (fun 𝒟 => canonicalTree Φ 𝒞 c₀ 𝒟 = T),
        (-1 : ℝ) ^ (𝒟.card - 1) =
      (-1 : ℝ) ^ (T.card - 1) *
        ∑ S ∈ (B ∩ freeConstraints Φ 𝒞 c₀ T).powerset, (-1 : ℝ) ^ S.card := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun 𝒟 _ => 𝒟 \ T) ?_ ?_ ?_ ?_
  · intro 𝒟 h𝒟
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h𝒟
    rcases (canonicalTree_eq_iff Φ hT 𝒟).mp ⟨h𝒟.1.1.trans hB, h𝒟.1.2, h𝒟.2⟩ with ⟨S, hS, hDeq⟩
    refine Finset.mem_powerset.mpr fun x hx => ?_
    rw [Finset.mem_sdiff] at hx
    refine Finset.mem_inter.mpr ⟨h𝒟.1.1 hx.1, ?_⟩
    rw [hDeq, Finset.mem_union] at hx
    exact hS (hx.1.resolve_right hx.2)
  · intro 𝒟₁ h₁ 𝒟₂ h₂ heq
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
    rcases (canonicalTree_eq_iff Φ hT 𝒟₁).mp ⟨h₁.1.1.trans hB, h₁.1.2, h₁.2⟩ with ⟨_, _, hD1⟩
    rcases (canonicalTree_eq_iff Φ hT 𝒟₂).mp ⟨h₂.1.1.trans hB, h₂.1.2, h₂.2⟩ with ⟨_, _, hD2⟩
    have hT1 : T ⊆ 𝒟₁ := hD1 ▸ Finset.subset_union_right
    have hT2 : T ⊆ 𝒟₂ := hD2 ▸ Finset.subset_union_right
    rw [← Finset.sdiff_union_of_subset hT1, ← Finset.sdiff_union_of_subset hT2, heq]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hS_B : S ⊆ B := hS.trans Finset.inter_subset_left
    have hS_free : S ⊆ freeConstraints Φ 𝒞 c₀ T := hS.trans Finset.inter_subset_right
    rcases (canonicalTree_eq_iff Φ hT (S ∪ T)).mpr ⟨S, hS_free, rfl⟩ with ⟨_, hc₀ST, htreeST⟩
    have hdisjST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      exact (Finset.mem_sdiff.mp (hS_free hxS)).2 (Finset.mem_union_left _ hxT)
    refine ⟨S ∪ T, ?_, Finset.union_sdiff_cancel_right hdisjST⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨Finset.union_subset hS_B hTB, hc₀ST⟩, htreeST⟩
  · intro 𝒟 h𝒟
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h𝒟
    rcases (canonicalTree_eq_iff Φ hT 𝒟).mp ⟨h𝒟.1.1.trans hB, h𝒟.1.2, h𝒟.2⟩ with ⟨_, _, hDeq⟩
    have hTD : T ⊆ 𝒟 := hDeq ▸ Finset.subset_union_right
    rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, _, hT_tree⟩
    have hTpos : 1 ≤ T.card := hT_tree.nonempty.card_pos
    have hcard : 𝒟.card = (𝒟 \ T).card + T.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hTD]
    have hsub : 𝒟.card - 1 = (T.card - 1) + (𝒟 \ T).card := by omega
    rw [hsub, pow_add]

/-- Pointwise 2-tree inclusion–exclusion identity (Eq. 11):
for every `B ⊆ 𝒞`,
`∑_{T ∈ 𝔗_{𝒞, c₀}} (-1)^{|T|-1} 1[T ⊆ B ∧ Disjoint B (free T)] = 1[B = {c₀}]`. -/
theorem twoTree_pointwise_identity (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) {B : Finset C} (hB : B ⊆ 𝒞) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      (if T ⊆ B ∧ Disjoint B (freeConstraints Φ 𝒞 c₀ T) then (-1 : ℝ) ^ (T.card - 1) else 0) =
    if B = {c₀} then (1 : ℝ) else 0 := by
  by_cases hc₀B : c₀ ∈ B
  · let Dom := B.powerset.filter (fun 𝒟 => c₀ ∈ 𝒟)
    rw [← sum_powerset_mem_neg_one_pow hc₀B]
    have hmaps : ∀ 𝒟 ∈ Dom, canonicalTree Φ 𝒞 c₀ 𝒟 ∈ Φ.twoTrees 𝒞 c₀ := fun 𝒟 h𝒟 =>
      canonicalTree_mem_twoTrees Φ hc₀ (Finset.mem_filter.mp h𝒟).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun T hT => ?_
    by_cases hTB : T ⊆ B
    · rw [twoTree_fiber_sum_of_subset Φ hB hT hTB, sum_powerset_neg_one_pow]
      by_cases hdisj : Disjoint B (freeConstraints Φ 𝒞 c₀ T)
      · simp [hTB, hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      · have hne : B ∩ freeConstraints Φ 𝒞 c₀ T ≠ ∅ :=
          mt Finset.disjoint_iff_inter_eq_empty.mpr hdisj
        simp [hTB, hdisj, hne]
    · have hemp : Dom.filter (fun 𝒟 => canonicalTree Φ 𝒞 c₀ 𝒟 = T) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro 𝒟 h𝒟
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h𝒟
        have hspec := canonicalTreeState_spec Φ hc₀ h𝒟.1.2
        exact hTB ((h𝒟.2 ▸ hspec.accepted_sub_D).trans h𝒟.1.1)
      rw [hemp, Finset.sum_empty]
      simp [hTB]
  · have hBne : B ≠ {c₀} := fun h => hc₀B (h ▸ Finset.mem_singleton_self c₀)
    simp only [hBne, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT => ?_
    rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, hc₀T, _⟩
    have hnot : ¬T ⊆ B := fun hsub => hc₀B (hsub hc₀T)
    simp [hnot]

variable [Fintype V] [∀ v, Fintype (Q v)]

omit [LinearOrder C] in
/-- Identifying assignments whose violated set inside `𝒞` is `{c₀}`. -/
private lemma filter_violOf_eq_singleton [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    Finset.univ.filter (fun σ : Assignment V Q =>
        𝒞.filter (fun c => Φ.violates c σ = true) = {c₀}) =
      Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    CSPFormula.mem_violSet_iff, CSPFormula.mem_solSet_iff, Finset.mem_erase]
  constructor
  · intro heq
    have hc0v : c₀ ∈ 𝒞.filter (fun c => Φ.violates c σ = true) := by
      rw [heq]; exact Finset.mem_singleton_self c₀
    rw [Finset.mem_filter, CSPFormula.violates, Bool.not_eq_true'] at hc0v
    refine ⟨hc0v.2, fun c ⟨hne, hc⟩ => ?_⟩
    cases hs : Φ.satisfies c σ with
    | true => rfl
    | false =>
      have hcv : c ∈ 𝒞.filter (fun c => Φ.violates c σ = true) :=
        Finset.mem_filter.mpr ⟨hc, by simp [CSPFormula.violates, hs]⟩
      rw [heq, Finset.mem_singleton] at hcv
      exact absurd hcv hne
  · rintro ⟨h0, hrest⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton, CSPFormula.violates, Bool.not_eq_true']
    refine ⟨fun ⟨hc, hv⟩ => by_contra fun hne => ?_, fun h => h ▸ ⟨hc₀, h0⟩⟩
    have hsat := hrest c ⟨hne, hc⟩
    rw [hv] at hsat
    exact Bool.false_ne_true hsat

/-- Identifying assignments violating all of `T` and satisfying all of `free(T)`. -/
private lemma filter_violOf_subset_disjoint [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} (hT_sub : T ⊆ 𝒞) :
    Finset.univ.filter (fun σ : Assignment V Q =>
        T ⊆ 𝒞.filter (fun c => Φ.violates c σ = true) ∧
          Disjoint (𝒞.filter (fun c => Φ.violates c σ = true)) (freeConstraints Φ 𝒞 c₀ T)) =
      Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    CSPFormula.mem_allViolSet_iff, CSPFormula.mem_solSet_iff]
  constructor
  · rintro ⟨hsub, hdisj⟩
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have hmem := Finset.mem_filter.mp (hsub hc)
      simpa [CSPFormula.violates] using hmem.2
    · have hnot : c ∉ 𝒞.filter (fun c => Φ.violates c σ = true) :=
        Finset.disjoint_right.mp hdisj hc
      have hcC : c ∈ 𝒞 := Finset.sdiff_subset hc
      cases hs : Φ.satisfies c σ with
      | true => rfl
      | false =>
        exact absurd (Finset.mem_filter.mpr ⟨hcC, by simp [CSPFormula.violates, hs]⟩) hnot
  · rintro ⟨hviol, hsat⟩
    refine ⟨fun c hc => Finset.mem_filter.mpr
      ⟨hT_sub hc, by simp [CSPFormula.violates, hviol c hc]⟩, ?_⟩
    rw [Finset.disjoint_right]
    intro c hc hmem
    have hv := (Finset.mem_filter.mp hmem).2
    have hs := hsat c hc
    simp [CSPFormula.violates, hs] at hv

/-- Refined 2-tree expansion (Eq. 12) before telescoping `Z(free(T)) / Z(𝒞 \ {c₀})`. -/
theorem twoTree_expansion_refined [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    Φ.marginalViolProb 𝒞 c₀ =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (-1 : ℝ) ^ (T.card - 1) *
          condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
          ((Φ.partitionFun (freeConstraints Φ 𝒞 c₀ T) : ℝ) /
            (Φ.partitionFun (𝒞.erase c₀) : ℝ)) := by
  have hpos_erase : 0 < Φ.partitionFun (𝒞.erase c₀) := hpos _ (Finset.erase_subset c₀ 𝒞)
  rw [Φ.marginalViolProb_eq_condProb hc₀ hpos_erase]
  unfold condProb
  have hZ_ne : (Φ.partitionFun (𝒞.erase c₀) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos_erase
  let violOf (σ : Assignment V Q) : Finset C := 𝒞.filter (fun c => Φ.violates c σ = true)
  have hsum_pt :
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ∑ σ : Assignment V Q,
          (if T ⊆ violOf σ ∧ Disjoint (violOf σ) (freeConstraints Φ 𝒞 c₀ T)
            then (-1 : ℝ) ^ (T.card - 1) else 0) =
      ((Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ σ : Assignment V Q, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            (if T ⊆ violOf σ ∧ Disjoint (violOf σ) (freeConstraints Φ 𝒞 c₀ T)
              then (-1 : ℝ) ^ (T.card - 1) else 0)
        = ∑ σ : Assignment V Q, (if violOf σ = {c₀} then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun σ _ =>
            twoTree_pointwise_identity Φ hc₀ (Finset.filter_subset _ 𝒞)
      _ = ((Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            filter_violOf_eq_singleton Φ hc₀]
  have hsum_eq :
      ((Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card : ℝ) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (-1 : ℝ) ^ (T.card - 1) *
          ((Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)).card : ℝ) := by
    rw [← hsum_pt]
    refine Finset.sum_congr rfl fun T hT => ?_
    rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, _⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      filter_violOf_subset_disjoint Φ hT_sub]
  rw [hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hfree_ne : ((Φ.solSet (freeConstraints Φ 𝒞 c₀ T)).card : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (hpos _ Finset.sdiff_subset)
  unfold CSPFormula.partitionFun
  field_simp [hZ_ne, hfree_ne]

/-- Ordered enumeration `[c^T_1, ..., c^T_{ℓ^T}]` of `𝒞 \ ({c₀} ∪ free(T))` from Lemma 3.5. -/
@[expose] def nonFreeList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : List C :=
  (𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T)).sort (· ≤ ·)

/-- Subfamily `𝒞^T_i = free(T) ∪ {c^T_1, ..., c^T_i}` (with `i ≤ ℓ^T`, 1-indexed via `Fin ℓ^T`
giving `𝒞^T_{i.1 + 1}` and constraint `c^T_{i.1 + 1}`). -/
@[expose] def nonFreePrefix (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (i : ℕ) : Finset C :=
  freeConstraints Φ 𝒞 c₀ T ∪ ((nonFreeList Φ 𝒞 c₀ T).take i).toFinset

private lemma union_take_succ_cons {α : Type*} [DecidableEq α] (Base : Finset α)
    (a : α) (tl : List α) (i : ℕ) :
    Base ∪ ((a :: tl).take (i + 1)).toFinset = insert a Base ∪ (tl.take i).toFinset := by
  ext x
  simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
  tauto

omit [LinearOrder C] in
/-- General telescoping product for incrementally inserting a nodup list `L` into `Base`. -/
theorem telescoping_partitionFun_ratio (Φ : CSPFormula V Q C) (Base : Finset C) (L : List C)
    (hnodup : L.Nodup) (hdisj : ∀ c ∈ L, c ∉ Base)
    (hpos : ∀ i ≤ L.length, 0 < Φ.partitionFun (Base ∪ (L.take i).toFinset)) :
    (Φ.partitionFun Base : ℝ) / (Φ.partitionFun (Base ∪ L.toFinset) : ℝ) =
      ∏ i : Fin L.length,
        (1 - Φ.marginalViolProb (Base ∪ (L.take (i.1 + 1)).toFinset) (L[i.1]'i.2))⁻¹ := by
  induction L generalizing Base with
  | nil =>
    have h0' := hpos 0 le_rfl
    simp only [List.take_zero, List.toFinset_nil, Finset.union_empty] at h0'
    have h0 : (Φ.partitionFun Base : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h0'
    simp [h0]
  | cons a tl ih =>
    have hnot_a : a ∉ Base := hdisj a List.mem_cons_self
    rcases List.nodup_cons.mp hnodup with ⟨hnot_tl, hnodup_tl⟩
    have hdisj_tl : ∀ c ∈ tl, c ∉ insert a Base := fun c hc hmem =>
      (Finset.mem_insert.mp hmem).elim (fun h => hnot_tl (h ▸ hc))
        (hdisj c (List.mem_cons_of_mem a hc))
    have hpos_tl : ∀ i ≤ tl.length, 0 < Φ.partitionFun (insert a Base ∪ (tl.take i).toFinset) :=
      fun i hi => by
        have h := hpos (i + 1) (Nat.succ_le_succ hi)
        rwa [union_take_succ_cons] at h
    have htail := ih (insert a Base) hnodup_tl hdisj_tl hpos_tl
    have hstep0 :
        1 - Φ.marginalViolProb (Base ∪ ((a :: tl).take 1).toFinset) a =
        (Φ.partitionFun (insert a Base) : ℝ) / (Φ.partitionFun Base : ℝ) := by
      rw [Φ.one_sub_marginalViolProb, union_take_succ_cons Base a tl 0,
        List.take_zero, List.toFinset_nil, Finset.union_empty, Finset.erase_insert hnot_a]
    have hpos0' := hpos 0 (Nat.zero_le _)
    simp only [List.take_zero, List.toFinset_nil, Finset.union_empty] at hpos0'
    have hpos0 : (Φ.partitionFun Base : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos0'
    have hpos1 : (Φ.partitionFun (insert a Base) : ℝ) ≠ 0 := by
      have h := hpos_tl 0 (Nat.zero_le _)
      simpa using (Nat.cast_ne_zero (R := ℝ)).mpr (ne_of_gt h)
    have hunion_eq : Base ∪ (a :: tl).toFinset = insert a Base ∪ tl.toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    have htail_eq :
        ∏ i : Fin tl.length,
          (1 - Φ.marginalViolProb (Base ∪ ((a :: tl).take (i.1 + 1 + 1)).toFinset)
            (tl[i.1]'i.2))⁻¹ =
        ∏ i : Fin tl.length,
          (1 - Φ.marginalViolProb (insert a Base ∪ (tl.take (i.1 + 1)).toFinset)
            (tl[i.1]'i.2))⁻¹ :=
      Finset.prod_congr rfl fun i _ => by rw [union_take_succ_cons]
    rw [htail_eq, ← htail, hstep0, hunion_eq, inv_div]
    field_simp [hpos0, hpos1]

/-- **Lemma 3.5 (`lemma:2-tree-expansion-recursion`, Eq. 10)**:
`r_{𝒞, c₀} = ∑_{T ∈ 𝔗_{𝒞, c₀}} (-1)^{|T|-1} ℙ[⋀_{c ∈ T} ¬c | free(T)]`
`· ∏_i (1 - r_{𝒞_i^T, c_i^T})⁻¹`. -/
theorem twoTree_expansion_recursion [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    Φ.marginalViolProb 𝒞 c₀ =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (-1 : ℝ) ^ (T.card - 1) *
          condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
          ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length,
            (1 - Φ.marginalViolProb (nonFreePrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nonFreeList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ := by
  rw [twoTree_expansion_refined Φ hc₀ hpos]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, hc₀T, _⟩
  have hL_nodup : (nonFreeList Φ 𝒞 c₀ T).Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hL_mem : ∀ c, c ∈ nonFreeList Φ 𝒞 c₀ T ↔ c ∈ 𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T) :=
    fun c => Finset.mem_sort (· ≤ ·)
  have hdisj : ∀ c ∈ nonFreeList Φ 𝒞 c₀ T, c ∉ freeConstraints Φ 𝒞 c₀ T := fun c hc hf =>
    (Finset.mem_sdiff.mp ((hL_mem c).mp hc)).2 (Finset.mem_union_right _ hf)
  have hsub_pref : ∀ i ≤ (nonFreeList Φ 𝒞 c₀ T).length,
      freeConstraints Φ 𝒞 c₀ T ∪ ((nonFreeList Φ 𝒞 c₀ T).take i).toFinset ⊆ 𝒞 := fun i _ =>
    Finset.union_subset Finset.sdiff_subset fun c hc =>
      (Finset.mem_sdiff.mp ((hL_mem c).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc)))).1
  have htele := telescoping_partitionFun_ratio Φ (freeConstraints Φ 𝒞 c₀ T)
    (nonFreeList Φ 𝒞 c₀ T) hL_nodup hdisj (fun i hi => hpos _ (hsub_pref i hi))
  have hunion_eq : freeConstraints Φ 𝒞 c₀ T ∪ (nonFreeList Φ 𝒞 c₀ T).toFinset = 𝒞.erase c₀ := by
    ext c
    simp only [Finset.mem_union, List.mem_toFinset, hL_mem, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_erase]
    have hc0_not_free : c₀ ∉ freeConstraints Φ 𝒞 c₀ T := fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hc₀T)
    constructor
    · rintro (hf | ⟨hcC, hnot⟩)
      · exact ⟨fun he => hc0_not_free (he ▸ hf), Finset.sdiff_subset hf⟩
      · exact ⟨fun he => hnot (Or.inl he), hcC⟩
    · rintro ⟨hne, hcC⟩
      by_cases hf : c ∈ freeConstraints Φ 𝒞 c₀ T
      · exact Or.inl hf
      · exact Or.inr ⟨hcC, not_or.mpr ⟨hne, hf⟩⟩
  rw [hunion_eq] at htele
  rw [htele]
  rfl

end TwoTreeExpansionSection

/-! ### 3. Correlation Decay for the 2-Tree Expansion (Section 3.4, Lemma 3.6 & Claim 3.7) -/

section CorrelationDecay

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- Elementary inequality `n ≤ 2.1 * (1.2)^n` for all `n ≥ 1` (used in Lemma 3.6). -/
lemma natCast_le_two_point_one_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (2.1 : ℝ) * (1.2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases hk5 : k ≤ 5
    · interval_cases k <;> norm_num
    · have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 6 ≤ k)
      calc ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        _ ≤ (1.2 : ℝ) * (k : ℝ) := by linarith
        _ ≤ (1.2 : ℝ) * ((2.1 : ℝ) * (1.2 : ℝ) ^ k) := by gcongr
        _ = (2.1 : ℝ) * (1.2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Maximum coordinatewise difference `max_{1 ≤ i ≤ ℓ} |x_i - y_i|`, interpreted as `0`
when `ℓ = 0` (matching the convention of Lemma 3.6). -/
@[expose] noncomputable def maxAbsDiff {ℓ : ℕ} (x y : Fin ℓ → ℝ) : ℝ :=
  if h : 0 < ℓ then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i => |x i - y i|)
  else
    0

lemma maxAbsDiff_nonneg {ℓ : ℕ} (x y : Fin ℓ → ℝ) : 0 ≤ maxAbsDiff x y := by
  unfold maxAbsDiff
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun i : Fin ℓ => |x i - y i|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

lemma abs_sub_le_maxAbsDiff {ℓ : ℕ} (x y : Fin ℓ → ℝ) (i : Fin ℓ) :
    |x i - y i| ≤ maxAbsDiff x y := by
  have h : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  unfold maxAbsDiff
  simp only [h, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j : Fin ℓ => |x j - y j|) (Finset.mem_univ i)

private lemma maxAbsDiff_succ_le {k : ℕ} (x y : Fin (k + 1) → ℝ) :
    maxAbsDiff (fun i : Fin k => x i.succ) (fun i => y i.succ) ≤ maxAbsDiff x y := by
  by_cases hk : 0 < k
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have h1 : maxAbsDiff (fun i : Fin k => x i.succ) (fun i => y i.succ) =
        Finset.univ.sup' hne (fun i => |x i.succ - y i.succ|) := by
      simp [maxAbsDiff, hk]
    rw [h1]
    exact Finset.sup'_le _ _ fun i _ => abs_sub_le_maxAbsDiff x y i.succ
  · have h1 : maxAbsDiff (fun i : Fin k => x i.succ) (fun i => y i.succ) = 0 := by
      simp [maxAbsDiff, hk]
    rw [h1]
    exact maxAbsDiff_nonneg x y

private lemma abs_inv_one_sub_sub_le {t a b : ℝ} (ht1 : t < 1) (ha : a ≤ t) (hb : b ≤ t) :
    |(1 - a)⁻¹ - (1 - b)⁻¹| ≤ |a - b| / (1 - t) ^ 2 := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have ha_pos : 0 < 1 - a := by linarith
  have hb_pos : 0 < 1 - b := by linarith
  have heq : (1 - a)⁻¹ - (1 - b)⁻¹ = (a - b) / ((1 - a) * (1 - b)) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]; ring
  rw [heq, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
  have hden : (1 - t) ^ 2 ≤ (1 - a) * (1 - b) := by
    have h1 : 1 - t ≤ 1 - a := by linarith
    have h2 : 1 - t ≤ 1 - b := by linarith
    nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos h1t_pos 2) hden

private lemma abs_prod_inv_one_sub_le {k : ℕ} {t : ℝ} (ht1 : t < 1)
    (y : Fin k → ℝ) (hy : ∀ i, y i ≤ t) :
    |∏ i : Fin k, (1 - y i)⁻¹| ≤ ((1 - t) ^ k)⁻¹ := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hpos : ∀ i : Fin k, 0 < (1 - y i)⁻¹ := fun i => inv_pos.mpr (by linarith [hy i])
  rw [abs_of_pos (Finset.prod_pos fun i _ => hpos i), ← inv_pow]
  have hle : ∀ i : Fin k, (1 - y i)⁻¹ ≤ (1 - t)⁻¹ := fun i =>
    inv_anti₀ h1t_pos (by linarith [hy i])
  calc ∏ i : Fin k, (1 - y i)⁻¹
      ≤ ∏ _i : Fin k, (1 - t)⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => le_of_lt (hpos i)) (fun i _ => hle i)
    _ = (1 - t)⁻¹ ^ k := by simp

/-- **Claim 3.7 (`claim:product-lipshitz`, Eq. 18)**:
for `0 ≤ t < 1` and `x, y ∈ [-t, t]^ℓ`,
`|∏ (1 - x_i)⁻¹ - ∏ (1 - y_i)⁻¹| ≤ (ℓ / (1 - t)^(ℓ + 1)) * max_i |x_i - y_i|`. -/
theorem product_reciprocal_lipschitz {ℓ : ℕ} {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t < 1)
    (x y : Fin ℓ → ℝ)
    (hx : ∀ i, -t ≤ x i ∧ x i ≤ t) (hy : ∀ i, -t ≤ y i ∧ y i ≤ t) :
    |∏ i : Fin ℓ, (1 - x i)⁻¹ - ∏ i : Fin ℓ, (1 - y i)⁻¹| ≤
      (ℓ : ℝ) / (1 - t) ^ (ℓ + 1) * maxAbsDiff x y := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  induction ℓ with
  | zero => simp [maxAbsDiff]
  | succ k ih =>
    let x' : Fin k → ℝ := fun i => x i.succ
    let y' : Fin k → ℝ := fun i => y i.succ
    have hih := ih x' y' (fun i => hx i.succ) (fun i => hy i.succ)
    have hmax_le : maxAbsDiff x' y' ≤ maxAbsDiff x y := maxAbsDiff_succ_le x y
    have hx0_pos : 0 < 1 - x 0 := by linarith [(hx 0).2]
    have hx0_inv : |(1 - x 0)⁻¹| ≤ (1 - t)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hx0_pos)]
      exact inv_anti₀ h1t_pos (by linarith [(hx 0).2])
    have hdiff0 : |(1 - x 0)⁻¹ - (1 - y 0)⁻¹| ≤ maxAbsDiff x y / (1 - t) ^ 2 :=
      (abs_inv_one_sub_sub_le ht1 (hx 0).2 (hy 0).2).trans
        (div_le_div_of_nonneg_right (abs_sub_le_maxAbsDiff x y 0) (by positivity))
    have hprod_y' : |∏ i : Fin k, (1 - y' i)⁻¹| ≤ ((1 - t) ^ k)⁻¹ :=
      abs_prod_inv_one_sub_le ht1 y' (fun i => (hy i.succ).2)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit :
        (1 - x 0)⁻¹ * (∏ i : Fin k, (1 - x i.succ)⁻¹) -
          (1 - y 0)⁻¹ * (∏ i : Fin k, (1 - y i.succ)⁻¹) =
        ((1 - x 0)⁻¹ - (1 - y 0)⁻¹) * (∏ i : Fin k, (1 - y' i)⁻¹) +
        (1 - x 0)⁻¹ * ((∏ i : Fin k, (1 - x' i)⁻¹) - (∏ i : Fin k, (1 - y' i)⁻¹)) := by
      dsimp only [x', y']; ring
    rw [hsplit]
    have htri := abs_add_le
      (((1 - x 0)⁻¹ - (1 - y 0)⁻¹) * (∏ i : Fin k, (1 - y' i)⁻¹))
      ((1 - x 0)⁻¹ * ((∏ i : Fin k, (1 - x' i)⁻¹) - (∏ i : Fin k, (1 - y' i)⁻¹)))
    rw [abs_mul, abs_mul] at htri
    have hterm1 : |(1 - x 0)⁻¹ - (1 - y 0)⁻¹| * |∏ i : Fin k, (1 - y' i)⁻¹| ≤
        maxAbsDiff x y / (1 - t) ^ (k + 2) := by
      calc |(1 - x 0)⁻¹ - (1 - y 0)⁻¹| * |∏ i : Fin k, (1 - y' i)⁻¹|
          ≤ (maxAbsDiff x y / (1 - t) ^ 2) * ((1 - t) ^ k)⁻¹ :=
            mul_le_mul hdiff0 hprod_y' (abs_nonneg _)
              (div_nonneg (maxAbsDiff_nonneg x y) (by positivity))
        _ = maxAbsDiff x y / (1 - t) ^ (k + 2) := by
            rw [pow_add]; field_simp [ne_of_gt h1t_pos]
    have hterm2 : |(1 - x 0)⁻¹| * |∏ i : Fin k, (1 - x' i)⁻¹ - ∏ i : Fin k, (1 - y' i)⁻¹| ≤
        (k : ℝ) / (1 - t) ^ (k + 2) * maxAbsDiff x y := by
      have hih' : |∏ i : Fin k, (1 - x' i)⁻¹ - ∏ i : Fin k, (1 - y' i)⁻¹| ≤
          (k : ℝ) / (1 - t) ^ (k + 1) * maxAbsDiff x y :=
        hih.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      calc |(1 - x 0)⁻¹| * |∏ i : Fin k, (1 - x' i)⁻¹ - ∏ i : Fin k, (1 - y' i)⁻¹|
          ≤ (1 - t)⁻¹ * ((k : ℝ) / (1 - t) ^ (k + 1) * maxAbsDiff x y) :=
            mul_le_mul hx0_inv hih' (abs_nonneg _) (by positivity)
        _ = (k : ℝ) / (1 - t) ^ (k + 2) * maxAbsDiff x y := by
            rw [pow_add, pow_add]; field_simp [ne_of_gt h1t_pos]
    have hsum_eq :
        maxAbsDiff x y / (1 - t) ^ (k + 2) + (k : ℝ) / (1 - t) ^ (k + 2) * maxAbsDiff x y =
        ((k + 1 : ℕ) : ℝ) / (1 - t) ^ (k + 1 + 1) * maxAbsDiff x y := by
      push_cast; ring
    linarith

/-- The 2-tree expansion functional `f_ℱ(x)` restricted to any subfamily `ℱ ⊆ 𝔗_{𝒞, c₀}`. -/
@[expose] noncomputable def twoTreeExpansionFnSub (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (c₀ : C) (ℱ : Finset (Finset C))
    (x : (T : Finset C) → Fin (nonFreeList Φ 𝒞 c₀ T).length → ℝ) : ℝ :=
  ∑ T ∈ ℱ,
    (-1 : ℝ) ^ (T.card - 1) *
      condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
      ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x T i)⁻¹

/-- Full 2-tree expansion functional `f(x)` from Section 3.4. -/
@[expose] noncomputable def twoTreeExpansionFn (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (c₀ : C)
    (x : (T : Finset C) → Fin (nonFreeList Φ 𝒞 c₀ T).length → ℝ) : ℝ :=
  twoTreeExpansionFnSub Φ 𝒞 c₀ (Φ.twoTrees 𝒞 c₀) x

/-- Conditional probability bound Eq. (16) from the proof of Lemma 3.6:
`ℙ[⋀_{c ∈ T} ¬c | free(T)] ≤ p^|T| (1 - 1.2 p)^{-D |T|}`. -/
theorem condProb_allViolSet_free_le (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C} {T : Finset C} (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) ≤
      p ^ T.card * ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹ := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, hT_tree⟩
  have hfree_lll : Φ.SatisfiesCountingLLL (freeConstraints Φ 𝒞 c₀ T) p D :=
    h.mono Finset.sdiff_subset
  have hcond := Φ.condProb_le_of_countingLLL hfree_lll (Φ.allViolSet T) (Φ.vblSet T)
    (dependsOnlyOn_allViolSet Φ T)
  have hviol_le : uniformProb (Φ.allViolSet T) ≤ p ^ T.card := by
    rw [uniformProb_allViolSet_of_indep Φ hT_sub hT_tree.indep]
    calc ∏ c ∈ T, Φ.violProb c
        ≤ ∏ _c ∈ T, p := Finset.prod_le_prod₀ (fun c _ => uniformProb_nonneg _)
            (fun c hc => h.violProb_le c (hT_sub hc))
      _ = p ^ T.card := by simp
  have hnbr_le :
      ((freeConstraints Φ 𝒞 c₀ T).filter (fun c => (Φ.vbl c ∩ Φ.vblSet T).Nonempty)).card ≤
        D * T.card := by
    have hsub : (freeConstraints Φ 𝒞 c₀ T).filter (fun c => (Φ.vbl c ∩ Φ.vblSet T).Nonempty) ⊆
        T.biUnion (fun u => 𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj u c)) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rcases hc.2 with ⟨v, hv⟩
      rw [Finset.mem_inter, CSPFormula.vblSet, Finset.mem_biUnion] at hv
      rcases hv.2 with ⟨u, huT, hvu⟩
      have hcC : c ∈ 𝒞 := Finset.sdiff_subset hc.1
      have hc_not_T : c ∉ T := fun ht =>
        (Finset.mem_sdiff.mp hc.1).2 (Finset.mem_union_left _ ht)
      have hne : u ≠ c := fun he => hc_not_T (he ▸ huT)
      exact Finset.mem_biUnion.mpr ⟨u, huT, Finset.mem_filter.mpr
        ⟨hcC, hT_sub huT, hcC, hne, ⟨v, Finset.mem_inter.mpr ⟨hvu, hv.1⟩⟩⟩⟩
    calc _ ≤ (T.biUnion (fun u => 𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj u c))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ T, (𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj u c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T, D := Finset.sum_le_sum fun u hu => h.depDeg_le u (hT_sub hu)
      _ = T.card * D := by simp
      _ = D * T.card := Nat.mul_comm _ _
  obtain ⟨_, h12p_lt, _⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
  have hbase_pos : 0 < 1 - (1.2 : ℝ) * p := sub_pos.mpr h12p_lt
  have hpow_le : (1 - (1.2 : ℝ) * p) ^ (D * T.card) ≤
      (1 - (1.2 : ℝ) * p) ^
        ((freeConstraints Φ 𝒞 c₀ T).filter (fun c => (Φ.vbl c ∩ Φ.vblSet T).Nonempty)).card :=
    pow_le_pow_of_le_one (le_of_lt hbase_pos) (by linarith [h.p_nonneg]) hnbr_le
  have hinv_le : ((1 - (1.2 : ℝ) * p) ^
      ((freeConstraints Φ 𝒞 c₀ T).filter (fun c => (Φ.vbl c ∩ Φ.vblSet T).Nonempty)).card)⁻¹ ≤
      ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹ :=
    inv_anti₀ (pow_pos hbase_pos _) hpow_le
  exact hcond.trans (mul_le_mul hviol_le hinv_le (by positivity) (pow_nonneg h.p_nonneg _))

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
/-- Length bound Eq. (17) from the proof of Lemma 3.6: `ℓ^T ≤ D^2 |T| + |T| - 1`. -/
theorem nonFreeList_length_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (nonFreeList Φ 𝒞 c₀ T).length ≤ D ^ 2 * T.card + T.card - 1 := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hlen : (nonFreeList Φ 𝒞 c₀ T).length =
      (𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T)).card := Finset.length_sort (· ≤ ·)
  have hset_eq : 𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T) =
      (T ∪ canonicalRejected Φ 𝒞 c₀ T).erase c₀ := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, freeConstraints,
      Finset.mem_erase]
    have hRsub : canonicalRejected Φ 𝒞 c₀ T ⊆ 𝒞 := hspec.rejected_sub
    constructor
    · rintro ⟨hcC, hnot⟩
      refine ⟨fun he => hnot (Or.inl he), ?_⟩
      by_contra hnotTR
      exact hnot (Or.inr ⟨hcC, hnotTR⟩)
    · rintro ⟨hne, hTR⟩
      have hcC : c ∈ 𝒞 := hTR.elim (fun h => hT_sub h) (fun h => hRsub h)
      exact ⟨hcC, fun h => h.elim hne (fun hf => hf.2 hTR)⟩
  have hdisj : Disjoint T (canonicalRejected Φ 𝒞 c₀ T) := by
    have h := hspec.disjoint_accepted_rejected
    rwa [hfix] at h
  have hmem : c₀ ∈ T ∪ canonicalRejected Φ 𝒞 c₀ T := Finset.mem_union_left _ hc₀T
  rw [hlen, hset_eq, Finset.card_erase_of_mem hmem, Finset.card_union_of_disjoint hdisj]
  have hR := card_canonicalRejected_le Φ hD hT
  omega

/-- Auxiliary constant `2 p < 1` under Condition 1.1 (`cond:sym-counting-LLL`). -/
lemma two_mul_p_lt_one {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hlll : CountingLLLCondition p D) : (2 : ℝ) * p < 1 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hD1 : (2 : ℝ) ≤ (D : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have h4 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hlll' : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hlll
  have h1 : 16 * Real.exp 1 * p ≤ 1 := by
    have : 4 * Real.exp 1 * p * 4 ≤ 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 := by gcongr
    linarith
  nlinarith

/-- **Lemma 3.6, Part 1 (`lem:2-tree-expansion-correlation-decay`, Eq. 14)**:
single-tree contribution bound `ℙ[⋀_{c ∈ T} ¬c | free(T)] ∏ (1 - x_i)⁻¹ ≤ β^|T|`. -/
theorem twoTree_single_bound (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C} {T : Finset C} (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    (x : Fin (nonFreeList Φ 𝒞 c₀ T).length → ℝ)
    (hx : ∀ i, -2 * p ≤ x i ∧ x i ≤ 2 * p) :
    condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
      ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x i)⁻¹ ≤
      (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := by
  have hp0 : 0 ≤ p := h.p_nonneg
  have h2p_lt : 2 * p < 1 := two_mul_p_lt_one hp0 h.one_le_D h.lll
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr h2p_lt
  have h1_12p_pos : 0 < 1 - (1.2 : ℝ) * p := by linarith
  have h1_2p_le1 : 1 - 2 * p ≤ 1 := by linarith
  have hcond := condProb_allViolSet_free_le Φ h hT
  have hlen := nonFreeList_length_le Φ h.depDeg_le hT
  have hprod : ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x i)⁻¹ ≤
      ((1 - 2 * p) ^ (nonFreeList Φ 𝒞 c₀ T).length)⁻¹ := by
    rw [← inv_pow]
    calc ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x i)⁻¹
        ≤ ∏ _i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - 2 * p)⁻¹ :=
          Finset.prod_le_prod₀
            (fun i _ => inv_nonneg.mpr (by linarith [(hx i).2]))
            (fun i _ => inv_anti₀ h1_2p_pos (by linarith [(hx i).2]))
      _ = (1 - 2 * p)⁻¹ ^ (nonFreeList Φ 𝒞 c₀ T).length := by simp
  have hstep1 : ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹ ≤
      ((1 - 2 * p) ^ (D * T.card))⁻¹ :=
    inv_anti₀ (pow_pos h1_2p_pos _)
      (pow_le_pow_left₀ (le_of_lt h1_2p_pos) (by linarith) _)
  have hexp : D * T.card + (nonFreeList Φ 𝒞 c₀ T).length ≤ (D + 1) ^ 2 * T.card := by
    have h1 : (D + 1) ^ 2 * T.card = (D ^ 2 + 2 * D + 1) * T.card := by ring
    have h2 : D ^ 2 * T.card + T.card - 1 ≤ D ^ 2 * T.card + T.card := Nat.sub_le _ _
    nlinarith
  have hpow_comb :
      ((1 - 2 * p) ^ (D * T.card))⁻¹ * ((1 - 2 * p) ^ (nonFreeList Φ 𝒞 c₀ T).length)⁻¹ ≤
      (((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := by
    rw [← mul_inv, ← pow_add, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos h1_2p_pos _)
      (pow_le_pow_of_le_one (le_of_lt h1_2p_pos) h1_2p_le1 hexp)
  calc condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
        ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x i)⁻¹
      ≤ (p ^ T.card * ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹) *
          ((1 - 2 * p) ^ (nonFreeList Φ 𝒞 c₀ T).length)⁻¹ :=
        mul_le_mul hcond hprod
          (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [(hx i).2])) (by positivity)
    _ ≤ (p ^ T.card * ((1 - 2 * p) ^ (D * T.card))⁻¹) *
          ((1 - 2 * p) ^ (nonFreeList Φ 𝒞 c₀ T).length)⁻¹ := by gcongr
    _ = p ^ T.card * (((1 - 2 * p) ^ (D * T.card))⁻¹ *
          ((1 - 2 * p) ^ (nonFreeList Φ 𝒞 c₀ T).length)⁻¹) := by ring
    _ ≤ p ^ T.card * (((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card :=
        mul_le_mul_of_nonneg_left hpow_comb (pow_nonneg hp0 _)
    _ = (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := (mul_pow _ _ _).symm

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
private lemma nonFreeList_length_le_exp (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) ≤
      (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2 * (1.2 : ℝ) ^ T.card := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, _, hT_tree⟩
  have hlen := nonFreeList_length_le Φ hD hT
  have hlen_real : ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
    have hnat : (nonFreeList Φ 𝒞 c₀ T).length ≤ (D + 1) ^ 2 * T.card := by
      have h1 : (D + 1) ^ 2 * T.card = (D ^ 2 + 2 * D + 1) * T.card := by ring
      have h2 : D ^ 2 * T.card + T.card - 1 ≤ D ^ 2 * T.card + T.card := Nat.sub_le _ _
      nlinarith
    exact_mod_cast hnat
  calc ((nonFreeList Φ 𝒞 c₀ T).length : ℝ)
      ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := hlen_real
    _ ≤ ((D : ℝ) + 1) ^ 2 * ((2.1 : ℝ) * (1.2 : ℝ) ^ T.card) := by
        gcongr; exact natCast_le_two_point_one_mul_pow hT_tree.nonempty.card_pos
    _ = (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2 * (1.2 : ℝ) ^ T.card := by ring

/-- Per-tree sensitivity coefficient bound used in Lemma 3.6, Part 2. -/
private lemma twoTree_term_coeff_le (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C} {T : Finset C} (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
        ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) /
          (1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1) ≤
      (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2 *
        ((1.2 : ℝ) * (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹)) ^ T.card := by
  have hp0 : 0 ≤ p := h.p_nonneg
  have h2p_lt : 2 * p < 1 := two_mul_p_lt_one hp0 h.one_le_D h.lll
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr h2p_lt
  have h1_2p_le1 : 1 - 2 * p ≤ 1 := by linarith
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, _, hT_tree⟩
  have hTpos : 1 ≤ T.card := hT_tree.nonempty.card_pos
  have hcond := condProb_allViolSet_free_le Φ h hT
  have hlen := nonFreeList_length_le Φ h.depDeg_le hT
  have hstep1 : ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹ ≤
      ((1 - 2 * p) ^ (D * T.card))⁻¹ :=
    inv_anti₀ (pow_pos h1_2p_pos _) (pow_le_pow_left₀ (le_of_lt h1_2p_pos) (by linarith) _)
  have hexp : D * T.card + ((nonFreeList Φ 𝒞 c₀ T).length + 1) ≤ (D + 1) ^ 2 * T.card := by
    have h1 : (D + 1) ^ 2 * T.card = (D ^ 2 + 2 * D + 1) * T.card := by ring
    have h2 : (nonFreeList Φ 𝒞 c₀ T).length + 1 ≤ D ^ 2 * T.card + T.card := by
      have : 1 ≤ D ^ 2 * T.card + T.card := by nlinarith
      omega
    nlinarith
  have hpow_comb :
      ((1 - 2 * p) ^ (D * T.card))⁻¹ * ((1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1))⁻¹ ≤
      (((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := by
    rw [← mul_inv, ← pow_add, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos h1_2p_pos _)
      (pow_le_pow_of_le_one (le_of_lt h1_2p_pos) h1_2p_le1 hexp)
  calc condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
        ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) /
          (1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1)
      = condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
          ((1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1))⁻¹ *
          ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) := by ring
    _ ≤ (p ^ T.card * ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹) *
          ((1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1))⁻¹ *
          ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) := by gcongr
    _ ≤ (p ^ T.card * ((1 - 2 * p) ^ (D * T.card))⁻¹) *
          ((1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1))⁻¹ *
          ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) := by gcongr
    _ = p ^ T.card * (((1 - 2 * p) ^ (D * T.card))⁻¹ *
          ((1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1))⁻¹) *
          ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) := by ring
    _ ≤ p ^ T.card * (((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card *
          ((2.1 : ℝ) * ((D : ℝ) + 1) ^ 2 * (1.2 : ℝ) ^ T.card) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_comb (pow_nonneg hp0 _))
          (nonFreeList_length_le_exp Φ h.depDeg_le hT) (Nat.cast_nonneg _) (by positivity)
    _ = (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2 *
          ((1.2 : ℝ) * (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹)) ^ T.card := by
        simp only [mul_pow]; ring

/-- **Lemma 3.6, Part 2 (`lem:2-tree-expansion-correlation-decay`, Eq. 15)** for any subfamily
`ℱ ⊆ 𝔗_{𝒞, c₀}` (used both in full for Lemma 3.6 and truncated to `|T| ≤ L` in
`lem:ratio-2-tree-correctness`). -/
theorem twoTree_correlation_decay_sub (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C} {ℱ : Finset (Finset C)} (hℱ : ℱ ⊆ Φ.twoTrees 𝒞 c₀)
    (x y : (T : Finset C) → Fin (nonFreeList Φ 𝒞 c₀ T).length → ℝ)
    (hx : ∀ T ∈ ℱ, ∀ i, -2 * p ≤ x T i ∧ x T i ≤ 2 * p)
    (hy : ∀ T ∈ ℱ, ∀ i, -2 * p ≤ y T i ∧ y T i ≤ 2 * p) :
    let α : ℝ := (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2
    let β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
    |twoTreeExpansionFnSub Φ 𝒞 c₀ ℱ x - twoTreeExpansionFnSub Φ 𝒞 c₀ ℱ y| ≤
      α * ∑ T ∈ ℱ, ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (x T) (y T) := by
  intro α β
  have hp0 : 0 ≤ p := h.p_nonneg
  have h2p_lt : 2 * p < 1 := two_mul_p_lt_one hp0 h.one_le_D h.lll
  unfold twoTreeExpansionFnSub
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ T ∈ ℱ,
          ((-1 : ℝ) ^ (T.card - 1) *
            condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
            ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x T i)⁻¹ -
           (-1 : ℝ) ^ (T.card - 1) *
            condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
            ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - y T i)⁻¹)|
      ≤ ∑ T ∈ ℱ,
          |(-1 : ℝ) ^ (T.card - 1) *
            condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
            (∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x T i)⁻¹ -
             ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - y T i)⁻¹)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun T _ => by congr 1; ring
    _ ≤ ∑ T ∈ ℱ, α * (((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (x T) (y T)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (condProb_nonneg _ _)]
        have hlip := product_reciprocal_lipschitz (t := 2 * p) (by linarith) h2p_lt
          (x T) (y T)
          (fun i => ⟨by linarith [(hx T hT i).1], (hx T hT i).2⟩)
          (fun i => ⟨by linarith [(hy T hT i).1], (hy T hT i).2⟩)
        have hmain := twoTree_term_coeff_le Φ h (hℱ hT)
        calc condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
              |∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - x T i)⁻¹ -
               ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length, (1 - y T i)⁻¹|
            ≤ condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
                (((nonFreeList Φ 𝒞 c₀ T).length : ℝ) /
                  (1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1) * maxAbsDiff (x T) (y T)) :=
              mul_le_mul_of_nonneg_left hlip (condProb_nonneg _ _)
          _ = (condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
                ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) /
                  (1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1)) * maxAbsDiff (x T) (y T) := by
              ring
          _ ≤ (α * ((1.2 : ℝ) * β) ^ T.card) * maxAbsDiff (x T) (y T) :=
              mul_le_mul_of_nonneg_right hmain (maxAbsDiff_nonneg _ _)
          _ = α * (((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (x T) (y T)) := by ring

/-- **Lemma 3.6, Part 2 (`lem:2-tree-expansion-correlation-decay`, Eq. 15)** for the full family
`𝔗_{𝒞, c₀}`. -/
theorem twoTree_correlation_decay (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C}
    (x y : (T : Finset C) → Fin (nonFreeList Φ 𝒞 c₀ T).length → ℝ)
    (hx : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ i, -2 * p ≤ x T i ∧ x T i ≤ 2 * p)
    (hy : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ i, -2 * p ≤ y T i ∧ y T i ≤ 2 * p) :
    let α : ℝ := (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2
    let β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
    |twoTreeExpansionFn Φ 𝒞 c₀ x - twoTreeExpansionFn Φ 𝒞 c₀ y| ≤
      α * ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (x T) (y T) :=
  twoTree_correlation_decay_sub Φ h Finset.Subset.rfl x y hx hy

end CorrelationDecay

end Papers.arxiv_2608_08616
