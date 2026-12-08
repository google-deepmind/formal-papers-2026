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

public import Papers.arxiv_2608_08616.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Canonical 2-Tree Expansion and Correlation Decay

This module formalizes Section 3 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Constraint marginal probability** `marginalViolProb` ($r_{\mathcal{C},c_0}$) and
   **Lemma 2** (`lem:marginal-bound`): $0 \le r_{\mathcal{C},c_0} \le 1.2 p$.
2. **Algorithm 1 (`Alg:gen-tree`)**: greedy canonical $2$-tree extractor `canonicalTree`,
   rejected set `canonicalRejected`, ordered trace `canonicalTrace`, **Lemma 3**
   (`lem:property-2-tree`), **Definition 3** (`freeConstraints`), and **Lemma 4**
   (`lem:property-gen-tree`, canonical $2$-tree inversion).
3. **2-Tree Expansion (Lemma 5, `lemma:2-tree-expansion-recursion`)**: pointwise
   inclusion–exclusion identity Eq. (11), refined form Eq. (12), and telescoping
   recurrence Eq. (10).
4. **Correlation Decay (Claim 1 & Lemma 6, `lem:2-tree-expansion-correlation-decay`)**:
   product Lipschitz bound Eq. (18), single-tree bound Eq. (14), and total sensitivity
   bound Eq. (15) (both for any subfamily $\mathcal{F} \subseteq \mathfrak{T}_{\mathcal{C},c_0}$
   and for the full family).
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Constraint Marginal Probability (Section 3.1 & Lemma 2) -/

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

/-- **Lemma 2 (`lem:marginal-bound`)**: under Condition 1 (`4 e p (D+1)^2 ≤ 1`),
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
    rw [Finset.mem_filter]
    rcases hc.2 with ⟨v, hv⟩
    exact ⟨hc.1.2, hc₀, hc.1.2, hc.1.1.symm, ⟨v, by simpa [Finset.inter_comm] using hv⟩⟩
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
    _ ≤ p * ((1 - (1.2 : ℝ) * p) ^ D)⁻¹ := by
        exact mul_le_mul (h.violProb_le c₀ hc₀) hinv_le (by positivity) h.p_nonneg
    _ ≤ (1.2 : ℝ) * p := by
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hbase_pos D)]
        exact hstep

end MarginalProbability

/-! ### 2. Canonical 2-Tree Construction (Algorithm 1, Lemmas 3–4, Definition 3) -/

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma isTwoTree_singleton {α : Type*} (G : SimpleGraph α) (c₀ : α) :
    IsTwoTree G {c₀} := by
  refine ⟨Finset.singleton_nonempty c₀, ?_, ?_⟩
  · intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact G.loopless.irrefl _
  · have : Nonempty {x : α // x ∈ (↑({c₀} : Finset α) : Set α)} :=
      ⟨⟨c₀, Finset.mem_coe.mpr (Finset.mem_singleton_self c₀)⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha : a.1 = c₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
    have hb : b.1 = c₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab; exact SimpleGraph.Reachable.refl a

private lemma card_sdiff_insert_union_lt {α : Type*} [DecidableEq α] {𝒞 T R : Finset α} {c : α}
    (hcC : c ∈ 𝒞) (hcR : c ∉ R) (hcT : c ∉ T) :
    (𝒞 \ (insert c T ∪ R)).card < (𝒞 \ (T ∪ R)).card := by
  have hmem : c ∈ 𝒞 \ (T ∪ R) := Finset.mem_sdiff.mpr ⟨hcC, by simp [hcR, hcT]⟩
  have heq : 𝒞 \ (insert c T ∪ R) = (𝒞 \ (T ∪ R)).erase c := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq]; exact Finset.card_erase_lt_of_mem hmem

/-- Adding a vertex at distance `2` from a $2$-tree preserves `IsTwoTree`. -/
private lemma isTwoTree_insert {C : Type*} [DecidableEq C] {G : SimpleGraph C} {T : Finset C}
    {c : C} (hT : IsTwoTree G T) (hno : ∀ u ∈ T, ¬G.Adj c u)
    (hsq : ∃ u ∈ T, (sqGraph G).Adj c u) :
    IsTwoTree G (insert c T) := by
  refine ⟨⟨c, Finset.mem_insert_self c T⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.loopless.irrefl _
    · exact hno y hy
    · exact fun hadj => hno x hx hadj.symm
    · exact hT.2.1 x hx y hy
  · rcases hsq with ⟨u₀, hu₀, hcu₀⟩
    have : Nonempty {x : C // x ∈ (↑(insert c T) : Set C)} :=
      ⟨⟨c, Finset.mem_coe.mpr (Finset.mem_insert_self c T)⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach_u0 : ∀ x : {x : C // x ∈ (↑(insert c T) : Set C)},
        ((sqGraph G).induce (↑(insert c T) : Set C)).Reachable x
          ⟨u₀, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu₀)⟩ := by
      intro ⟨x, hx⟩
      rw [Finset.mem_coe, Finset.mem_insert] at hx
      rcases hx with rfl | hxT
      · exact SimpleGraph.Adj.reachable hcu₀
      · have hreachT : ((sqGraph G).induce (T : Set C)).Reachable
            ⟨x, Finset.mem_coe.mpr hxT⟩ ⟨u₀, Finset.mem_coe.mpr hu₀⟩ :=
          hT.2.2 ⟨x, Finset.mem_coe.mpr hxT⟩ ⟨u₀, Finset.mem_coe.mpr hu₀⟩
        obtain ⟨w⟩ := hreachT
        let f : (sqGraph G).induce (T : Set C) →g (sqGraph G).induce (↑(insert c T) : Set C) :=
          { toFun := fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem z.2)⟩
            map_rel' := fun h => h }
        exact ⟨w.map f⟩
    exact (hreach_u0 a).trans (hreach_u0 b).symm

section CanonicalTwoTree

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- Constraints `c ∈ 𝒞 \ R` at exact graph distance `2` from `T` in `G(𝒞)`. -/
@[expose] def distTwoCandidates (Φ : CSPFormula V Q C) (𝒞 T R : Finset C) : Finset C :=
  (𝒞 \ R).filter (fun c =>
    c ∉ T ∧ (∀ u ∈ T, ¬(Φ.depGraph 𝒞).Adj c u) ∧
      (∃ u ∈ T, (sqGraph (Φ.depGraph 𝒞)).Adj c u))

lemma mem_distTwoCandidates_iff (Φ : CSPFormula V Q C) (𝒞 T R : Finset C) (c : C) :
    c ∈ distTwoCandidates Φ 𝒞 T R ↔
      c ∈ 𝒞 ∧ c ∉ R ∧ c ∉ T ∧ (∀ u ∈ T, ¬(Φ.depGraph 𝒞).Adj c u) ∧
        (∃ u ∈ T, (sqGraph (Φ.depGraph 𝒞)).Adj c u) := by
  simp [distTwoCandidates, and_assoc]

variable [LinearOrder C]

/-- Greedy loop for Algorithm 1 (`Alg:gen-tree`), returning `(T, R, revTrace)`. -/
def canonicalTreeLoop (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C) (revTrace : List C) :
    Finset C × Finset C × List C :=
  if h : (distTwoCandidates Φ 𝒞 T R).Nonempty then
    let c := (distTwoCandidates Φ 𝒞 T R).min' h
    if c ∈ 𝒟 then
      canonicalTreeLoop Φ 𝒞 𝒟 (insert c T) R (c :: revTrace)
    else
      canonicalTreeLoop Φ 𝒞 𝒟 T (insert c R) (c :: revTrace)
  else
    (T, R, revTrace)
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · have hc := (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ h)
    exact card_sdiff_insert_union_lt hc.1 hc.2.1 hc.2.2.1
  · have hc := (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ h)
    rw [Finset.union_comm T, Finset.union_comm T R]
    exact card_sdiff_insert_union_lt hc.1 hc.2.2.1 hc.2.1

/-- Full execution state `(T, R, revTrace)` of `Tree_{𝒞, c₀}(𝒟)` (Algorithm 1). -/
@[expose] def canonicalTreeState (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C × Finset C × List C :=
  canonicalTreeLoop Φ 𝒞 𝒟 {c₀} ∅ [c₀]

/-- Canonical $2$-tree `Tree_{𝒞, c₀}(𝒟)` constructed by Algorithm 1. -/
@[expose] def canonicalTree (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C :=
  (canonicalTreeState Φ 𝒞 c₀ 𝒟).1

/-- Final rejected set `R(𝒟)` constructed during the execution of `Tree_{𝒞, c₀}(𝒟)`. -/
@[expose] def canonicalRejected (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C :=
  (canonicalTreeState Φ 𝒞 c₀ 𝒟).2.1

/-- Ordered selection trace of `Tree_{𝒞, c₀}(𝒟)`, starting with `c₀` and recording every
constraint selected in Algorithm 1 in chronological order. -/
@[expose] def canonicalTrace (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    List C :=
  (canonicalTreeState Φ 𝒞 c₀ 𝒟).2.2.reverse

/-- **Definition 3 (`def:bad-and-free`)**: free constraints `free_{𝒞, c₀}(T) = 𝒞 \ (T ∪ R(T))`. -/
@[expose] def freeConstraints (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    Finset C :=
  𝒞 \ (T ∪ canonicalRejected Φ 𝒞 c₀ T)

/-- Master loop invariant for `canonicalTreeLoop`. -/
private lemma canonicalTreeLoop_spec (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C) (rev : List C)
    (hT_sub : T ⊆ 𝒞) (hR_sub : R ⊆ 𝒞) (hdisj : Disjoint T R)
    (hT_tree : IsTwoTree (Φ.depGraph 𝒞) T) (hT_D : T ⊆ 𝒟) (hR_D : Disjoint R 𝒟)
    (hR_nbr : ∀ r ∈ R, ∃ u ∈ T, (sqGraph (Φ.depGraph 𝒞)).Adj r u)
    (hrev_nodup : rev.Nodup) (hrev_set : ∀ x, x ∈ rev ↔ x ∈ T ∪ R) :
    let res := canonicalTreeLoop Φ 𝒞 𝒟 T R rev
    T ⊆ res.1 ∧ R ⊆ res.2.1 ∧ res.1 ⊆ 𝒞 ∧ res.2.1 ⊆ 𝒞 ∧ Disjoint res.1 res.2.1 ∧
    IsTwoTree (Φ.depGraph 𝒞) res.1 ∧ res.1 ⊆ 𝒟 ∧ Disjoint res.2.1 𝒟 ∧
    distTwoCandidates Φ 𝒞 res.1 res.2.1 = ∅ ∧
    (∀ r ∈ res.2.1, ∃ u ∈ res.1, (sqGraph (Φ.depGraph 𝒞)).Adj r u) ∧
    res.2.2.Nodup ∧ (∀ x, x ∈ res.2.2 ↔ x ∈ res.1 ∪ res.2.1) := by
  dsimp only
  rw [canonicalTreeLoop]
  split_ifs with hne
  · dsimp only
    set c := (distTwoCandidates Φ 𝒞 T R).min' hne
    have hc := (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ hne)
    have hc_not_rev : c ∉ rev := by rw [hrev_set]; simp [hc.2.1, hc.2.2.1]
    split_ifs with hcD
    · have ih := canonicalTreeLoop_spec Φ 𝒞 𝒟 (insert c T) R (c :: rev)
        (Finset.insert_subset_iff.mpr ⟨hc.1, hT_sub⟩) hR_sub
        (Finset.disjoint_insert_left.mpr ⟨hc.2.1, hdisj⟩)
        (isTwoTree_insert hT_tree hc.2.2.2.1 hc.2.2.2.2)
        (Finset.insert_subset_iff.mpr ⟨hcD, hT_D⟩) hR_D
        (fun r hr => let ⟨u, hu, ha⟩ := hR_nbr r hr; ⟨u, Finset.mem_insert_of_mem hu, ha⟩)
        (List.nodup_cons.mpr ⟨hc_not_rev, hrev_nodup⟩)
        (fun x => by simp [List.mem_cons, hrev_set])
      exact ⟨Finset.Subset.trans (Finset.subset_insert c T) ih.1, ih.2⟩
    · have ih := canonicalTreeLoop_spec Φ 𝒞 𝒟 T (insert c R) (c :: rev)
        hT_sub (Finset.insert_subset_iff.mpr ⟨hc.1, hR_sub⟩)
        (Finset.disjoint_insert_right.mpr ⟨hc.2.2.1, hdisj⟩) hT_tree hT_D
        (Finset.disjoint_insert_left.mpr ⟨hcD, hR_D⟩)
        (fun r hr => (Finset.mem_insert.mp hr).elim (fun e => e ▸ hc.2.2.2.2) (hR_nbr r))
        (List.nodup_cons.mpr ⟨hc_not_rev, hrev_nodup⟩)
        (fun x => by simp only [List.mem_cons, hrev_set, mem_union, mem_insert]; tauto)
      exact ⟨ih.1, Finset.Subset.trans (Finset.subset_insert c R) ih.2.1, ih.2.2⟩
  · refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, hT_sub, hR_sub, hdisj, hT_tree, hT_D,
      hR_D, Finset.not_nonempty_iff_eq_empty.mp hne, hR_nbr, hrev_nodup, hrev_set⟩
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hc.1 hc.2.1 hc.2.2.1
  · rw [Finset.union_comm T, Finset.union_comm T R]
    exact card_sdiff_insert_union_lt hc.1 hc.2.2.1 hc.2.1

/-- Coupling lemma: if `𝒟₂` agrees with `𝒟₁` on the final accepted and rejected sets of the run
on `𝒟₁`, then `canonicalTreeLoop` executes identically on `𝒟₂`. -/
private lemma canonicalTreeLoop_congr (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ T R : Finset C)
    (rev : List C)
    (hT_sub : T ⊆ 𝒞) (hR_sub : R ⊆ 𝒞) (hdisj : Disjoint T R)
    (hT_tree : IsTwoTree (Φ.depGraph 𝒞) T) (hT_D : T ⊆ 𝒟₁) (hR_D : Disjoint R 𝒟₁)
    (hR_nbr : ∀ r ∈ R, ∃ u ∈ T, (sqGraph (Φ.depGraph 𝒞)).Adj r u)
    (hrev_nodup : rev.Nodup) (hrev_set : ∀ x, x ∈ rev ↔ x ∈ T ∪ R)
    (hacc : (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).1 ⊆ 𝒟₂)
    (hrej : Disjoint (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).2.1 𝒟₂) :
    canonicalTreeLoop Φ 𝒞 𝒟₂ T R rev = canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev := by
  conv_lhs => rw [canonicalTreeLoop]
  conv_rhs => rw [canonicalTreeLoop]
  rw [canonicalTreeLoop] at hacc hrej
  by_cases hne : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · simp only [hne, ↓reduceDIte] at hacc hrej ⊢
    set c := (distTwoCandidates Φ 𝒞 T R).min' hne
    have hc := (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ hne)
    have hc_not_rev : c ∉ rev := by rw [hrev_set]; simp [hc.2.1, hc.2.2.1]
    by_cases hcD1 : c ∈ 𝒟₁ <;> by_cases hcD2 : c ∈ 𝒟₂ <;>
      simp only [hcD1, hcD2, ↓reduceIte] at hacc hrej ⊢
    · exact canonicalTreeLoop_congr Φ 𝒞 𝒟₁ 𝒟₂ (insert c T) R (c :: rev)
        (Finset.insert_subset_iff.mpr ⟨hc.1, hT_sub⟩) hR_sub
        (Finset.disjoint_insert_left.mpr ⟨hc.2.1, hdisj⟩)
        (isTwoTree_insert hT_tree hc.2.2.2.1 hc.2.2.2.2)
        (Finset.insert_subset_iff.mpr ⟨hcD1, hT_D⟩) hR_D
        (fun r hr => let ⟨u, hu, ha⟩ := hR_nbr r hr; ⟨u, Finset.mem_insert_of_mem hu, ha⟩)
        (List.nodup_cons.mpr ⟨hc_not_rev, hrev_nodup⟩)
        (fun x => by simp [List.mem_cons, hrev_set]) hacc hrej
    · have hspec := canonicalTreeLoop_spec Φ 𝒞 𝒟₁ (insert c T) R (c :: rev)
        (Finset.insert_subset_iff.mpr ⟨hc.1, hT_sub⟩) hR_sub
        (Finset.disjoint_insert_left.mpr ⟨hc.2.1, hdisj⟩)
        (isTwoTree_insert hT_tree hc.2.2.2.1 hc.2.2.2.2)
        (Finset.insert_subset_iff.mpr ⟨hcD1, hT_D⟩) hR_D
        (fun r hr => let ⟨u, hu, ha⟩ := hR_nbr r hr; ⟨u, Finset.mem_insert_of_mem hu, ha⟩)
        (List.nodup_cons.mpr ⟨hc_not_rev, hrev_nodup⟩)
        (fun x => by simp [List.mem_cons, hrev_set])
      exact absurd (hacc (hspec.1 (Finset.mem_insert_self c T))) hcD2
    · have hspec := canonicalTreeLoop_spec Φ 𝒞 𝒟₁ T (insert c R) (c :: rev)
        hT_sub (Finset.insert_subset_iff.mpr ⟨hc.1, hR_sub⟩)
        (Finset.disjoint_insert_right.mpr ⟨hc.2.2.1, hdisj⟩) hT_tree hT_D
        (Finset.disjoint_insert_left.mpr ⟨hcD1, hR_D⟩)
        (fun r hr => (Finset.mem_insert.mp hr).elim (fun e => e ▸ hc.2.2.2.2) (hR_nbr r))
        (List.nodup_cons.mpr ⟨hc_not_rev, hrev_nodup⟩)
        (fun x => by simp only [List.mem_cons, hrev_set, mem_union, mem_insert]; tauto)
      exact absurd hcD2 (Finset.disjoint_left.mp hrej (hspec.2.1 (Finset.mem_insert_self c R)))
    · exact canonicalTreeLoop_congr Φ 𝒞 𝒟₁ 𝒟₂ T (insert c R) (c :: rev)
        hT_sub (Finset.insert_subset_iff.mpr ⟨hc.1, hR_sub⟩)
        (Finset.disjoint_insert_right.mpr ⟨hc.2.2.1, hdisj⟩) hT_tree hT_D
        (Finset.disjoint_insert_left.mpr ⟨hcD1, hR_D⟩)
        (fun r hr => (Finset.mem_insert.mp hr).elim (fun e => e ▸ hc.2.2.2.2) (hR_nbr r))
        (List.nodup_cons.mpr ⟨hc_not_rev, hrev_nodup⟩)
        (fun x => by simp only [List.mem_cons, hrev_set, mem_union, mem_insert]; tauto)
        hacc hrej
  · simp only [hne, ↓reduceDIte]
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hc.1 hc.2.1 hc.2.2.1
  · rw [Finset.union_comm T, Finset.union_comm T R]
    exact card_sdiff_insert_union_lt hc.1 hc.2.2.1 hc.2.1

/-- Basic properties of `canonicalTreeState` on any `c₀ ∈ 𝒟 ⊆ 𝒞`. -/
lemma canonicalTreeState_spec (Φ : CSPFormula V Q C) {𝒞 𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hc₀D : c₀ ∈ 𝒟) :
    let T := canonicalTree Φ 𝒞 c₀ 𝒟
    let R := canonicalRejected Φ 𝒞 c₀ 𝒟
    let tr := canonicalTrace Φ 𝒞 c₀ 𝒟
    c₀ ∈ T ∧ T ⊆ 𝒞 ∧ R ⊆ 𝒞 ∧ Disjoint T R ∧ IsTwoTree (Φ.depGraph 𝒞) T ∧
    T ⊆ 𝒟 ∧ Disjoint R 𝒟 ∧ distTwoCandidates Φ 𝒞 T R = ∅ ∧
    (∀ r ∈ R, ∃ u ∈ T, (sqGraph (Φ.depGraph 𝒞)).Adj r u) ∧
    tr.Nodup ∧ (∀ x, x ∈ tr ↔ x ∈ T ∪ R) := by
  have h := canonicalTreeLoop_spec Φ 𝒞 𝒟 {c₀} ∅ [c₀]
    (Finset.singleton_subset_iff.mpr hc₀) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    (isTwoTree_singleton (Φ.depGraph 𝒞) c₀) (Finset.singleton_subset_iff.mpr hc₀D)
    (Finset.disjoint_empty_left _) (fun _ hr => absurd hr (Finset.notMem_empty _))
    (List.nodup_singleton c₀) (fun x => by simp)
  refine ⟨h.1 (Finset.mem_singleton_self c₀), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, List.nodup_reverse.mpr h.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro x
  rw [canonicalTrace, List.mem_reverse]
  exact h.2.2.2.2.2.2.2.2.2.2.2 x

/-- **Lemma 3 (`lem:property-2-tree`)**:
`Tree(𝒟) ∈ 𝔗_{𝒞, c₀}` for any `c₀ ∈ 𝒟 ⊆ 𝒞`, and `Tree(T) = T` for any `T ∈ 𝔗_{𝒞, c₀}`. -/
theorem canonicalTree_mem_twoTrees (Φ : CSPFormula V Q C) {𝒞 𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hc₀D : c₀ ∈ 𝒟) :
    canonicalTree Φ 𝒞 c₀ 𝒟 ∈ Φ.twoTrees 𝒞 c₀ := by
  have h := canonicalTreeState_spec Φ hc₀ hc₀D
  rw [mem_twoTrees_iff]
  exact ⟨h.2.1, h.1, h.2.2.2.2.1⟩

/-- Second half of **Lemma 3 (`lem:property-2-tree`)**: every `T ∈ 𝔗_{𝒞, c₀}` is a fixed point
of `canonicalTree`. -/
theorem canonicalTree_fixed_point (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    canonicalTree Φ 𝒞 c₀ T = T := by
  rw [mem_twoTrees_iff] at hT
  rcases hT with ⟨hT_sub, hc₀T, hT_tree⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  let T' := canonicalTree Φ 𝒞 c₀ T
  let R' := canonicalRejected Φ 𝒞 c₀ T
  have hsub : T' ⊆ T := hspec.2.2.2.2.2.1
  by_contra hne
  have hdiff : (T \ T').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hsub hemp)
  rcases hdiff with ⟨w, hw⟩
  rw [Finset.mem_sdiff] at hw
  -- Walk in `G^2[T]` from `c₀ ∈ T'` to `w ∈ T \ T'` must cross from `T'` to `T \ T'`.
  obtain ⟨p⟩ := hT_tree.2.2 ⟨c₀, Finset.mem_coe.mpr hc₀T⟩ ⟨w, Finset.mem_coe.mpr hw.1⟩
  have hcross : ∀ {a b : {x : C // x ∈ (T : Set C)}}
      (q : ((sqGraph (Φ.depGraph 𝒞)).induce (T : Set C)).Walk a b),
      a.1 ∈ T' → b.1 ∉ T' → ∃ u ∈ T', ∃ v ∈ T, v ∉ T' ∧ (sqGraph (Φ.depGraph 𝒞)).Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons x y z hxy q' ih =>
      intro hx hz
      by_cases hy : y.1 ∈ T'
      · exact ih hy hz
      · exact ⟨x.1, hx, y.1, y.2, hy, hxy⟩
  rcases hcross p hspec.1 hw.2 with ⟨u, huT', v, hvT, hvnotT', huv_sq⟩
  have hv_in_cand : v ∈ distTwoCandidates Φ 𝒞 T' R' := by
    rw [mem_distTwoCandidates_iff]
    refine ⟨hT_sub hvT, Finset.disjoint_right.mp hspec.2.2.2.2.2.2.1 hvT, hvnotT', ?_,
      ⟨u, huT', huv_sq.symm⟩⟩
    intro z hz
    exact hT_tree.2.1 v hvT z (hsub hz)
  rw [hspec.2.2.2.2.2.2.2.1] at hv_in_cand
  exact Finset.notMem_empty v hv_in_cand

/-- **Lemma 4 (`lem:property-gen-tree`, Canonical 2-tree inversion)**:
for every `T ∈ 𝔗_{𝒞, c₀}`, `c₀ ∈ 𝒟 ⊆ 𝒞` satisfies `Tree(𝒟) = T` iff `𝒟 = S ∪ T`
for some `S ⊆ free(T)`. -/
theorem canonicalTree_eq_iff (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (𝒟 : Finset C) :
    (𝒟 ⊆ 𝒞 ∧ c₀ ∈ 𝒟 ∧ canonicalTree Φ 𝒞 c₀ 𝒟 = T) ↔
      ∃ S ⊆ freeConstraints Φ 𝒞 c₀ T, 𝒟 = S ∪ T := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  rcases hT' with ⟨hT_sub, hc₀T, _⟩
  have hc₀C : c₀ ∈ 𝒞 := hT_sub hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  constructor
  · rintro ⟨hD_sub, hc₀D, htreeD⟩
    have hspecD := canonicalTreeState_spec Φ hc₀C hc₀D
    have hcongr : canonicalTreeState Φ 𝒞 c₀ T = canonicalTreeState Φ 𝒞 c₀ 𝒟 := by
      refine canonicalTreeLoop_congr Φ 𝒞 𝒟 T {c₀} ∅ [c₀]
        (Finset.singleton_subset_iff.mpr hc₀C) (Finset.empty_subset _)
        (Finset.disjoint_empty_right _) (isTwoTree_singleton (Φ.depGraph 𝒞) c₀)
        (Finset.singleton_subset_iff.mpr hc₀D) (Finset.disjoint_empty_left _)
        (fun _ hr => absurd hr (Finset.notMem_empty _))
        (List.nodup_singleton c₀) (fun x => by simp) ?_ ?_
      · change canonicalTree Φ 𝒞 c₀ 𝒟 ⊆ T; rw [htreeD]
      · change Disjoint (canonicalRejected Φ 𝒞 c₀ 𝒟) T
        rw [← htreeD]; exact hspecD.2.2.2.1.symm
    have hReq : canonicalRejected Φ 𝒞 c₀ T = canonicalRejected Φ 𝒞 c₀ 𝒟 :=
      congrArg (fun p => p.2.1) hcongr
    have hTD : T ⊆ 𝒟 := htreeD ▸ hspecD.2.2.2.2.2.1
    have hdisjRD : Disjoint (canonicalRejected Φ 𝒞 c₀ T) 𝒟 := hReq ▸ hspecD.2.2.2.2.2.2.1
    refine ⟨𝒟 \ T, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union]
      refine ⟨hD_sub hx.1, not_or.mpr ⟨hx.2, Finset.disjoint_right.mp hdisjRD hx.1⟩⟩
    · exact (Finset.sdiff_union_of_subset hTD).symm
  · rintro ⟨S, hS, rfl⟩
    have hS_sub : S ⊆ 𝒞 := Finset.Subset.trans hS Finset.sdiff_subset
    have hdisjSR : Disjoint (canonicalRejected Φ 𝒞 c₀ T) S := by
      rw [Finset.disjoint_right]
      intro x hxS hxR
      have hx := hS hxS
      rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union] at hx
      exact hx.2 (Or.inr hxR)
    have hspecT := canonicalTreeState_spec Φ hc₀C hc₀T
    have hdisjTR : Disjoint (canonicalRejected Φ 𝒞 c₀ T) T := by
      have := hspecT.2.2.2.1.symm
      simpa [hfix] using this
    have hcongr : canonicalTreeState Φ 𝒞 c₀ (S ∪ T) = canonicalTreeState Φ 𝒞 c₀ T := by
      refine canonicalTreeLoop_congr Φ 𝒞 T (S ∪ T) {c₀} ∅ [c₀]
        (Finset.singleton_subset_iff.mpr hc₀C) (Finset.empty_subset _)
        (Finset.disjoint_empty_right _) (isTwoTree_singleton (Φ.depGraph 𝒞) c₀)
        (Finset.singleton_subset_iff.mpr hc₀T) (Finset.disjoint_empty_left _)
        (fun _ hr => absurd hr (Finset.notMem_empty _))
        (List.nodup_singleton c₀) (fun x => by simp) ?_ ?_
      · change canonicalTree Φ 𝒞 c₀ T ⊆ S ∪ T
        rw [hfix]; exact Finset.subset_union_right
      · change Disjoint (canonicalRejected Φ 𝒞 c₀ T) (S ∪ T)
        exact Finset.disjoint_union_right.mpr ⟨hdisjSR, hdisjTR⟩
    refine ⟨Finset.union_subset hS_sub hT_sub, Finset.mem_union_right S hc₀T, ?_⟩
    change (canonicalTreeState Φ 𝒞 c₀ (S ∪ T)).1 = T
    rw [hcongr]
    exact hfix

/-- Cardinality bound `|R(T)| ≤ D^2 |T|` for any `T ∈ 𝔗_{𝒞, c₀}`. -/
theorem card_canonicalRejected_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {D : ℕ} (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (canonicalRejected Φ 𝒞 c₀ T).card ≤ D ^ 2 * T.card := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  let N1 (u : C) : Finset C := 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  let N2 (u : C) : Finset C := N1 u ∪ (N1 u).biUnion (fun w => (N1 w).erase u)
  have hsub : canonicalRejected Φ 𝒞 c₀ T ⊆ T.biUnion N2 := by
    intro r hr
    rcases hspec.2.2.2.2.2.2.2.2.1 r hr with ⟨u, hu, hadj⟩
    rw [hfix] at hu
    refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
    rcases hadj.symm.2 with h1 | ⟨w, hw1, hw2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.2.1, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,
        Finset.mem_filter.mpr ⟨hw1.2.1, hw1⟩,
        Finset.mem_erase.mpr ⟨hadj.1, Finset.mem_filter.mpr ⟨hw2.2.1, hw2⟩⟩⟩)
  have hN2 : ∀ u ∈ T, (N2 u).card ≤ D ^ 2 := by
    intro u hu
    have hdu : (N1 u).card ≤ D := hD u (hT'.1 hu)
    have hcard : (N2 u).card ≤ (N1 u).card + ∑ w ∈ N1 u, ((N1 w).erase u).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hsum : ∑ w ∈ N1 u, ((N1 w).erase u).card ≤ (N1 u).card * (D - 1) := by
      calc ∑ w ∈ N1 u, ((N1 w).erase u).card
          ≤ ∑ _w ∈ N1 u, (D - 1) := Finset.sum_le_sum fun w hw => by
            have hw' := Finset.mem_filter.mp hw
            have huw : u ∈ N1 w := Finset.mem_filter.mpr ⟨hT'.1 hu, hw'.2.symm⟩
            rw [Finset.card_erase_of_mem huw]
            exact Nat.sub_le_sub_right (hD w hw'.1) 1
        _ = (N1 u).card * (D - 1) := by simp
    cases D with
    | zero => have : (N1 u).card = 0 := Nat.le_zero.mp hdu; omega
    | succ d =>
      have : (N1 u).card + (N1 u).card * d = (N1 u).card * (d + 1) := by ring
      calc (N2 u).card ≤ (N1 u).card + (N1 u).card * d := by
            simpa using hcard.trans (Nat.add_le_add_left hsum _)
        _ = (N1 u).card * (d + 1) := this
        _ ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right _ hdu
        _ = (d + 1) ^ 2 := by ring
  calc (canonicalRejected Φ 𝒞 c₀ T).card
      ≤ (T.biUnion N2).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ T, (N2 u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ T, D ^ 2 := Finset.sum_le_sum hN2
    _ = T.card * D ^ 2 := by simp
    _ = D ^ 2 * T.card := Nat.mul_comm _ _

end CanonicalTwoTree

/-! ### 3. Two-Tree Expansion (Section 3.3 & Lemma 5) -/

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

section TwoTreeExpansionSection

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Pointwise 2-tree inclusion–exclusion identity (Eq. 11):
for every `B ⊆ 𝒞`, `∑_{T ∈ 𝔗_{𝒞, c₀}} (-1)^{|T|-1} 1[T ⊆ B ∧ Disjoint B (free T)] = 1[B = {c₀}]`. -/
theorem twoTree_pointwise_identity (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) {B : Finset C} (hB : B ⊆ 𝒞) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      (if T ⊆ B ∧ Disjoint B (freeConstraints Φ 𝒞 c₀ T) then (-1 : ℝ) ^ (T.card - 1) else 0) =
    if B = {c₀} then (1 : ℝ) else 0 := by
  by_cases hc₀B : c₀ ∈ B
  · -- Standard inclusion–exclusion over `{𝒟 ⊆ B | c₀ ∈ 𝒟}` equals `1[B = {c₀}]`.
    let Dom := B.powerset.filter (fun 𝒟 => c₀ ∈ 𝒟)
    have hIE : ∑ 𝒟 ∈ Dom, (-1 : ℝ) ^ (𝒟.card - 1) = if B = {c₀} then (1 : ℝ) else 0 := by
      have hbij : ∑ 𝒟 ∈ Dom, (-1 : ℝ) ^ (𝒟.card - 1) =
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
              Finset.Subset.trans hS (Finset.erase_subset c₀ B)⟩, Finset.mem_insert_self c₀ S⟩
          · have hc₀S : c₀ ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
            exact Finset.erase_insert hc₀S
        · intro 𝒟 h𝒟
          rw [Finset.mem_filter] at h𝒟
          rw [Finset.card_erase_of_mem h𝒟.2]
      rw [hbij, sum_powerset_neg_one_pow (B.erase c₀)]
      have hiff : B.erase c₀ = ∅ ↔ B = {c₀} := by
        constructor
        · intro hemp
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have : x ∈ B.erase c₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          · rintro rfl; exact hc₀B
        · rintro rfl; simp
      by_cases h : B = {c₀}
      · simp [h]
      · simp [h, mt hiff.mp h]
    rw [← hIE]
    -- Regroup `Dom` by `T = canonicalTree Φ 𝒞 c₀ 𝒟`.
    have hmaps : ∀ 𝒟 ∈ Dom, canonicalTree Φ 𝒞 c₀ 𝒟 ∈ Φ.twoTrees 𝒞 c₀ := by
      intro 𝒟 h𝒟
      rw [Finset.mem_filter] at h𝒟
      exact canonicalTree_mem_twoTrees Φ hc₀ h𝒟.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun T hT => ?_
    by_cases hTB : T ⊆ B
    · -- Fiber `{𝒟 ∈ Dom | Tree(𝒟) = T}` bijects with `(B ∩ free(T)).powerset`.
      have hfib :
          ∑ 𝒟 ∈ Dom.filter (fun 𝒟 => canonicalTree Φ 𝒞 c₀ 𝒟 = T), (-1 : ℝ) ^ (𝒟.card - 1) =
          (-1 : ℝ) ^ (T.card - 1) *
            ∑ S ∈ (B ∩ freeConstraints Φ 𝒞 c₀ T).powerset, (-1 : ℝ) ^ S.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun 𝒟 _ => 𝒟 \ T) ?_ ?_ ?_ ?_
        · intro 𝒟 h𝒟
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h𝒟
          have hinv := (canonicalTree_eq_iff Φ hT 𝒟).mp
            ⟨Finset.Subset.trans h𝒟.1.1 hB, h𝒟.1.2, h𝒟.2⟩
          rcases hinv with ⟨S, hS, hDeq⟩
          rw [Finset.mem_powerset]
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_inter]
          refine ⟨h𝒟.1.1 hx.1, ?_⟩
          rw [hDeq, Finset.mem_union] at hx
          exact hS (hx.1.resolve_right hx.2)
        · intro 𝒟₁ h₁ 𝒟₂ h₂ heq
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
          have h1 := (canonicalTree_eq_iff Φ hT 𝒟₁).mp
            ⟨Finset.Subset.trans h₁.1.1 hB, h₁.1.2, h₁.2⟩
          have h2 := (canonicalTree_eq_iff Φ hT 𝒟₂).mp
            ⟨Finset.Subset.trans h₂.1.1 hB, h₂.1.2, h₂.2⟩
          rcases h1 with ⟨S₁, _, hD1⟩; rcases h2 with ⟨S₂, _, hD2⟩
          have hT1 : T ⊆ 𝒟₁ := hD1 ▸ Finset.subset_union_right
          have hT2 : T ⊆ 𝒟₂ := hD2 ▸ Finset.subset_union_right
          rw [← Finset.sdiff_union_of_subset hT1, ← Finset.sdiff_union_of_subset hT2, heq]
        · intro S hS
          rw [Finset.mem_powerset] at hS
          have hS_B : S ⊆ B := Finset.Subset.trans hS Finset.inter_subset_left
          have hS_free : S ⊆ freeConstraints Φ 𝒞 c₀ T :=
            Finset.Subset.trans hS Finset.inter_subset_right
          have hinv := (canonicalTree_eq_iff Φ hT (S ∪ T)).mpr ⟨S, hS_free, rfl⟩
          have hdisjST : Disjoint S T := by
            rw [Finset.disjoint_left]
            intro x hxS hxT
            have hx := hS_free hxS
            rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union] at hx
            exact hx.2 (Or.inl hxT)
          refine ⟨S ∪ T, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨⟨Finset.union_subset hS_B hTB, hinv.2.1⟩, hinv.2.2⟩
          · exact Finset.union_sdiff_cancel_right hdisjST
        · intro 𝒟 h𝒟
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h𝒟
          have hinv := (canonicalTree_eq_iff Φ hT 𝒟).mp
            ⟨Finset.Subset.trans h𝒟.1.1 hB, h𝒟.1.2, h𝒟.2⟩
          rcases hinv with ⟨S, _, hDeq⟩
          have hTD : T ⊆ 𝒟 := hDeq ▸ Finset.subset_union_right
          have hTpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT).2.2.1.card_pos
          have hcard : 𝒟.card = (𝒟 \ T).card + T.card := by
            rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset hTD]
          have hsub : 𝒟.card - 1 = (T.card - 1) + (𝒟 \ T).card := by omega
          rw [hsub, pow_add]
      rw [hfib, sum_powerset_neg_one_pow]
      by_cases hdisj : Disjoint B (freeConstraints Φ 𝒞 c₀ T)
      · simp [hTB, hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      · have hne : B ∩ freeConstraints Φ 𝒞 c₀ T ≠ ∅ :=
          mt Finset.disjoint_iff_inter_eq_empty.mpr hdisj
        simp [hTB, hdisj, hne]
    · -- Fiber is empty since `Tree(𝒟) ⊆ 𝒟 ⊆ B` would force `T ⊆ B`.
      have hemp : Dom.filter (fun 𝒟 => canonicalTree Φ 𝒞 c₀ 𝒟 = T) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro 𝒟 h𝒟
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h𝒟
        have hspec := canonicalTreeState_spec Φ hc₀ h𝒟.1.2
        have hsub : T ⊆ B := Finset.Subset.trans (h𝒟.2 ▸ hspec.2.2.2.2.2.1) h𝒟.1.1
        exact hTB hsub
      rw [hemp, Finset.sum_empty]
      simp [hTB]
  · -- If `c₀ ∉ B`, both sides are `0`.
    have hBne : B ≠ {c₀} := fun h => hc₀B (h ▸ Finset.mem_singleton_self c₀)
    simp only [hBne, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
    have hnot : ¬T ⊆ B := fun hsub => hc₀B (hsub hT'.2.1)
    simp [hnot]

variable [Fintype V] [∀ v, Fintype (Q v)]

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
  -- Sum the pointwise identity over all `σ : Assignment V Q`.
  let violOf (σ : Assignment V Q) : Finset C := 𝒞.filter (fun c => Φ.violates c σ = true)
  have hsum_pt :
      ∑ σ : Assignment V Q,
        ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          (if T ⊆ violOf σ ∧ Disjoint (violOf σ) (freeConstraints Φ 𝒞 c₀ T)
            then (-1 : ℝ) ^ (T.card - 1) else 0) =
      ∑ σ : Assignment V Q, (if violOf σ = {c₀} then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun σ _ =>
      twoTree_pointwise_identity Φ hc₀ (Finset.filter_subset _ 𝒞)
  -- Identify the RHS with `(Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card`.
  have hRHS : ∑ σ : Assignment V Q, (if violOf σ = {c₀} then (1 : ℝ) else 0) =
      ((Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine congrArg (fun s : Finset (Assignment V Q) => (s.card : ℝ)) ?_
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_violSet_iff, CSPFormula.mem_solSet_iff, Finset.mem_erase, violOf]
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
      constructor
      · rintro ⟨hc, hv⟩
        by_contra hne
        have := hrest c ⟨hne, hc⟩
        rw [hv] at this; exact Bool.false_ne_true this
      · rintro rfl; exact ⟨hc₀, h0⟩
  -- Swap sums on the LHS and identify each inner sum with `(allViolSet T ∩ solSet (free T)).card`.
  rw [Finset.sum_comm, hRHS] at hsum_pt
  have hLHS : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      ∑ σ : Assignment V Q,
        (if T ⊆ violOf σ ∧ Disjoint (violOf σ) (freeConstraints Φ 𝒞 c₀ T)
          then (-1 : ℝ) ^ (T.card - 1) else 0) =
      (-1 : ℝ) ^ (T.card - 1) *
        ((Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)).card : ℝ) := by
    intro T hT
    have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine congrArg ((-1 : ℝ) ^ (T.card - 1) * ·)
      (congrArg (fun s : Finset (Assignment V Q) => (s.card : ℝ)) ?_)
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_allViolSet_iff, CSPFormula.mem_solSet_iff, violOf]
    constructor
    · rintro ⟨hsub, hdisj⟩
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · have := Finset.mem_filter.mp (hsub hc)
        simpa [CSPFormula.violates] using this.2
      · have hnot : c ∉ 𝒞.filter (fun c => Φ.violates c σ = true) :=
          Finset.disjoint_right.mp hdisj hc
        have hcC : c ∈ 𝒞 := Finset.sdiff_subset hc
        cases hs : Φ.satisfies c σ with
        | true => rfl
        | false =>
          exact absurd (Finset.mem_filter.mpr ⟨hcC, by simp [CSPFormula.violates, hs]⟩) hnot
    · rintro ⟨hviol, hsat⟩
      refine ⟨fun c hc => Finset.mem_filter.mpr
        ⟨hT'.1 hc, by simp [CSPFormula.violates, hviol c hc]⟩, ?_⟩
      rw [Finset.disjoint_right]
      intro c hc hmem
      have hv := (Finset.mem_filter.mp hmem).2
      have hs := hsat c hc
      simp [CSPFormula.violates, hs] at hv
  have hsum_eq :
      ((Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card : ℝ) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (-1 : ℝ) ^ (T.card - 1) *
          ((Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)).card : ℝ) := by
    rw [← hsum_pt]
    exact Finset.sum_congr rfl hLHS
  rw [hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hfree_pos : 0 < Φ.partitionFun (freeConstraints Φ 𝒞 c₀ T) :=
    hpos _ Finset.sdiff_subset
  have hfree_ne : ((Φ.solSet (freeConstraints Φ 𝒞 c₀ T)).card : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hfree_pos
  unfold CSPFormula.partitionFun
  field_simp [hZ_ne, hfree_ne]

/-- Ordered enumeration `[c^T_1, ..., c^T_{ℓ^T}]` of `𝒞 \ ({c₀} ∪ free(T))` from Lemma 5. -/
@[expose] def nonFreeList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : List C :=
  (𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T)).sort (· ≤ ·)

/-- Subfamily `𝒞^T_i = free(T) ∪ {c^T_1, ..., c^T_i}` (with `i ≤ ℓ^T`, 1-indexed via `Fin ℓ^T`
giving `𝒞^T_{i.1 + 1}` and constraint `c^T_{i.1 + 1}`). -/
@[expose] def nonFreePrefix (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (i : ℕ) : Finset C :=
  freeConstraints Φ 𝒞 c₀ T ∪ ((nonFreeList Φ 𝒞 c₀ T).take i).toFinset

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
    have hnot_tl : a ∉ tl := (List.nodup_cons.mp hnodup).1
    have hnodup_tl : tl.Nodup := (List.nodup_cons.mp hnodup).2
    have hdisj_tl : ∀ c ∈ tl, c ∉ insert a Base := by
      intro c hc hmem
      rcases Finset.mem_insert.mp hmem with rfl | hB
      · exact hnot_tl hc
      · exact hdisj c (List.mem_cons_of_mem a hc) hB
    have hpos_tl : ∀ i ≤ tl.length, 0 < Φ.partitionFun (insert a Base ∪ (tl.take i).toFinset) := by
      intro i hi
      have h := hpos (i + 1) (Nat.succ_le_succ hi)
      have heq : Base ∪ ((a :: tl).take (i + 1)).toFinset =
          insert a Base ∪ (tl.take i).toFinset := by
        ext x
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      rwa [← heq]
    have htail := ih (insert a Base) hnodup_tl hdisj_tl hpos_tl
    have hstep0 :
        1 - Φ.marginalViolProb (Base ∪ ((a :: tl).take 1).toFinset) a =
        (Φ.partitionFun (insert a Base) : ℝ) / (Φ.partitionFun Base : ℝ) := by
      rw [Φ.one_sub_marginalViolProb]
      have h1 : Base ∪ ((a :: tl).take 1).toFinset = insert a Base := by
        ext x; simp
      have h2 : (insert a Base).erase a = Base := Finset.erase_insert hnot_a
      rw [h1, h2]
    have hpos0' := hpos 0 (Nat.zero_le _)
    simp only [List.take_zero, List.toFinset_nil, Finset.union_empty] at hpos0'
    have hpos0 : (Φ.partitionFun Base : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos0'
    have hpos1 : (Φ.partitionFun (insert a Base) : ℝ) ≠ 0 := by
      have := hpos_tl 0 (Nat.zero_le _)
      simpa using (Nat.cast_ne_zero (R := ℝ)).mpr (ne_of_gt this)
    have hunion_eq : Base ∪ (a :: tl).toFinset = insert a Base ∪ tl.toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    change _ = ∏ i : Fin (tl.length + 1),
      (1 - Φ.marginalViolProb (Base ∪ ((a :: tl).take (i.1 + 1)).toFinset)
        ((a :: tl)[i.1]'i.2))⁻¹
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ]
    have htail_eq :
        ∏ i : Fin tl.length,
          (1 - Φ.marginalViolProb (Base ∪ ((a :: tl).take (i.1 + 1 + 1)).toFinset)
            ((a :: tl)[i.1 + 1]'(Nat.succ_lt_succ i.2)))⁻¹ =
        ∏ i : Fin tl.length,
          (1 - Φ.marginalViolProb (insert a Base ∪ (tl.take (i.1 + 1)).toFinset)
            (tl[i.1]'i.2))⁻¹ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have heq : Base ∪ ((a :: tl).take (i.1 + 1 + 1)).toFinset =
          insert a Base ∪ (tl.take (i.1 + 1)).toFinset := by
        ext x
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [heq]; rfl
    rw [htail_eq, ← htail, show ((a :: tl)[0]'(Nat.zero_lt_succ _)) = a from rfl, hstep0,
      hunion_eq, inv_div]
    field_simp [hpos0, hpos1]

/-- **Lemma 5 (`lemma:2-tree-expansion-recursion`, Eq. 10)**:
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
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hL_nodup : (nonFreeList Φ 𝒞 c₀ T).Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hL_mem : ∀ c, c ∈ nonFreeList Φ 𝒞 c₀ T ↔ c ∈ 𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T) :=
    fun c => Finset.mem_sort (· ≤ ·)
  have hdisj : ∀ c ∈ nonFreeList Φ 𝒞 c₀ T, c ∉ freeConstraints Φ 𝒞 c₀ T := by
    intro c hc
    have := (hL_mem c).mp hc
    rw [Finset.mem_sdiff, Finset.mem_union] at this
    exact fun hf => this.2 (Or.inr hf)
  have hsub_pref : ∀ i ≤ (nonFreeList Φ 𝒞 c₀ T).length,
      freeConstraints Φ 𝒞 c₀ T ∪ ((nonFreeList Φ 𝒞 c₀ T).take i).toFinset ⊆ 𝒞 := by
    intro i _
    refine Finset.union_subset Finset.sdiff_subset ?_
    intro c hc
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hc)
    exact (Finset.mem_sdiff.mp ((hL_mem c).mp hmem)).1
  have htele := telescoping_partitionFun_ratio Φ (freeConstraints Φ 𝒞 c₀ T)
    (nonFreeList Φ 𝒞 c₀ T) hL_nodup hdisj (fun i hi => hpos _ (hsub_pref i hi))
  have hunion_eq : freeConstraints Φ 𝒞 c₀ T ∪ (nonFreeList Φ 𝒞 c₀ T).toFinset = 𝒞.erase c₀ := by
    ext c
    simp only [Finset.mem_union, List.mem_toFinset, hL_mem, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_erase]
    have hc0_not_free : c₀ ∉ freeConstraints Φ 𝒞 c₀ T := by
      rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union]
      exact fun h => h.2 (Or.inl hT'.2.1)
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

/-! ### 4. Correlation Decay for the 2-Tree Expansion (Section 3.4, Claim 1 & Lemma 6) -/

section CorrelationDecay

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- Elementary inequality `n ≤ 2.1 * (1.2)^n` for all `n ≥ 1` (used in Lemma 6). -/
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
when `ℓ = 0` (matching the convention of Lemma 6). -/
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

/-- **Claim 1 (`claim:product-lipshitz`, Eq. 18)**:
for `0 ≤ t < 1` and `x, y ∈ [-t, t]^ℓ`,
`|∏ (1 - x_i)⁻¹ - ∏ (1 - y_i)⁻¹| ≤ (ℓ / (1 - t)^(ℓ + 1)) * max_i |x_i - y_i|`. -/
theorem product_reciprocal_lipschitz {ℓ : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (x y : Fin ℓ → ℝ)
    (hx : ∀ i, -t ≤ x i ∧ x i ≤ t) (hy : ∀ i, -t ≤ y i ∧ y i ≤ t) :
    |∏ i : Fin ℓ, (1 - x i)⁻¹ - ∏ i : Fin ℓ, (1 - y i)⁻¹| ≤
      (ℓ : ℝ) / (1 - t) ^ (ℓ + 1) * maxAbsDiff x y := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1t_le1 : 1 - t ≤ 1 := by linarith
  induction ℓ with
  | zero =>
    simp [maxAbsDiff]
  | succ k ih =>
    let x' : Fin k → ℝ := fun i => x i.succ
    let y' : Fin k → ℝ := fun i => y i.succ
    have hx' : ∀ i, -t ≤ x' i ∧ x' i ≤ t := fun i => hx i.succ
    have hy' : ∀ i, -t ≤ y' i ∧ y' i ≤ t := fun i => hy i.succ
    have hmax_le : maxAbsDiff x' y' ≤ maxAbsDiff x y := by
      by_cases hk : 0 < k
      · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        have h1 : maxAbsDiff x' y' = Finset.univ.sup' hne (fun i => |x' i - y' i|) := by
          simp [maxAbsDiff, hk]
        rw [h1]
        exact Finset.sup'_le _ _ fun i _ => abs_sub_le_maxAbsDiff x y i.succ
      · have h1 : maxAbsDiff x' y' = 0 := by simp [maxAbsDiff, hk]
        rw [h1]
        exact maxAbsDiff_nonneg x y
    have hih := ih x' y' hx' hy'
    have hx0_pos : 0 < 1 - x 0 := by linarith [(hx 0).2]
    have hy0_pos : 0 < 1 - y 0 := by linarith [(hy 0).2]
    have hx0_inv : |(1 - x 0)⁻¹| ≤ (1 - t)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hx0_pos)]
      exact inv_anti₀ h1t_pos (by linarith [(hx 0).2])
    have hdiff0 : |(1 - x 0)⁻¹ - (1 - y 0)⁻¹| ≤ maxAbsDiff x y / (1 - t) ^ 2 := by
      have heq : (1 - x 0)⁻¹ - (1 - y 0)⁻¹ = (x 0 - y 0) / ((1 - x 0) * (1 - y 0)) := by
        field_simp [ne_of_gt hx0_pos, ne_of_gt hy0_pos]; ring
      rw [heq, abs_div, abs_of_pos (mul_pos hx0_pos hy0_pos)]
      have hden : (1 - t) ^ 2 ≤ (1 - x 0) * (1 - y 0) := by
        have h1 : 1 - t ≤ 1 - x 0 := by linarith [(hx 0).2]
        have h2 : 1 - t ≤ 1 - y 0 := by linarith [(hy 0).2]
        nlinarith
      calc |x 0 - y 0| / ((1 - x 0) * (1 - y 0))
          ≤ maxAbsDiff x y / ((1 - x 0) * (1 - y 0)) := by
            gcongr; exact abs_sub_le_maxAbsDiff x y 0
        _ ≤ maxAbsDiff x y / (1 - t) ^ 2 := by
            exact div_le_div_of_nonneg_left (maxAbsDiff_nonneg x y) (pow_pos h1t_pos 2) hden
    have hprod_y' : |∏ i : Fin k, (1 - y' i)⁻¹| ≤ ((1 - t) ^ k)⁻¹ := by
      have hpos : ∀ i : Fin k, 0 < (1 - y' i)⁻¹ := fun i =>
        inv_pos.mpr (by linarith [(hy' i).2])
      rw [abs_of_pos (Finset.prod_pos fun i _ => hpos i), ← inv_pow]
      have hle : ∀ i : Fin k, (1 - y' i)⁻¹ ≤ (1 - t)⁻¹ := fun i =>
        inv_anti₀ h1t_pos (by linarith [(hy' i).2])
      calc ∏ i : Fin k, (1 - y' i)⁻¹
          ≤ ∏ _i : Fin k, (1 - t)⁻¹ :=
            Finset.prod_le_prod₀ (fun i _ => le_of_lt (hpos i)) (fun i _ => hle i)
        _ = (1 - t)⁻¹ ^ k := by simp
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit :
        (1 - x 0)⁻¹ * (∏ i : Fin k, (1 - x' i)⁻¹) - (1 - y 0)⁻¹ * (∏ i : Fin k, (1 - y' i)⁻¹) =
        ((1 - x 0)⁻¹ - (1 - y 0)⁻¹) * (∏ i : Fin k, (1 - y' i)⁻¹) +
        (1 - x 0)⁻¹ * ((∏ i : Fin k, (1 - x' i)⁻¹) - (∏ i : Fin k, (1 - y' i)⁻¹)) := by ring
    change |(1 - x 0)⁻¹ * (∏ i : Fin k, (1 - x' i)⁻¹) -
      (1 - y 0)⁻¹ * (∏ i : Fin k, (1 - y' i)⁻¹)| ≤ _
    rw [hsplit]
    have htri := abs_add_le
      (((1 - x 0)⁻¹ - (1 - y 0)⁻¹) * (∏ i : Fin k, (1 - y' i)⁻¹))
      ((1 - x 0)⁻¹ * ((∏ i : Fin k, (1 - x' i)⁻¹) - (∏ i : Fin k, (1 - y' i)⁻¹)))
    rw [abs_mul, abs_mul] at htri
    have hterm1 :
        |(1 - x 0)⁻¹ - (1 - y 0)⁻¹| * |∏ i : Fin k, (1 - y' i)⁻¹| ≤
        maxAbsDiff x y / (1 - t) ^ (k + 2) := by
      calc |(1 - x 0)⁻¹ - (1 - y 0)⁻¹| * |∏ i : Fin k, (1 - y' i)⁻¹|
          ≤ (maxAbsDiff x y / (1 - t) ^ 2) * ((1 - t) ^ k)⁻¹ := by
            exact mul_le_mul hdiff0 hprod_y' (abs_nonneg _)
              (div_nonneg (maxAbsDiff_nonneg x y) (by positivity))
        _ = maxAbsDiff x y / (1 - t) ^ (k + 2) := by
            have hne : (1 - t) ≠ 0 := ne_of_gt h1t_pos
            rw [pow_add]
            field_simp [hne]
    have hterm2 :
        |(1 - x 0)⁻¹| * |∏ i : Fin k, (1 - x' i)⁻¹ - ∏ i : Fin k, (1 - y' i)⁻¹| ≤
        (k : ℝ) / (1 - t) ^ (k + 2) * maxAbsDiff x y := by
      have hih' : |∏ i : Fin k, (1 - x' i)⁻¹ - ∏ i : Fin k, (1 - y' i)⁻¹| ≤
          (k : ℝ) / (1 - t) ^ (k + 1) * maxAbsDiff x y :=
        hih.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      calc |(1 - x 0)⁻¹| * |∏ i : Fin k, (1 - x' i)⁻¹ - ∏ i : Fin k, (1 - y' i)⁻¹|
          ≤ (1 - t)⁻¹ * ((k : ℝ) / (1 - t) ^ (k + 1) * maxAbsDiff x y) :=
            mul_le_mul hx0_inv hih' (abs_nonneg _) (by positivity)
        _ = (k : ℝ) / (1 - t) ^ (k + 2) * maxAbsDiff x y := by
            have hne : (1 - t) ≠ 0 := ne_of_gt h1t_pos
            rw [pow_add, pow_add]
            field_simp [hne]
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

/-- Conditional probability bound Eq. (16) from the proof of Lemma 6:
`ℙ[⋀_{c ∈ T} ¬c | free(T)] ≤ p^|T| (1 - 1.2 p)^{-D |T|}`. -/
theorem condProb_allViolSet_free_le (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    {c₀ : C} {T : Finset C} (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) ≤
      p ^ T.card * ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹ := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hfree_lll : Φ.SatisfiesCountingLLL (freeConstraints Φ 𝒞 c₀ T) p D :=
    h.mono Finset.sdiff_subset
  have hcond := Φ.condProb_le_of_countingLLL hfree_lll (Φ.allViolSet T) (Φ.vblSet T)
    (dependsOnlyOn_allViolSet Φ T)
  -- `ℙ[⋀_{c ∈ T} ¬c] = ∏_{c ∈ T} p_c ≤ p^|T|`.
  have hviol_le : uniformProb (Φ.allViolSet T) ≤ p ^ T.card := by
    rw [uniformProb_allViolSet_of_indep Φ hT'.1 hT'.2.2.2.1]
    calc ∏ c ∈ T, Φ.violProb c
        ≤ ∏ _c ∈ T, p := Finset.prod_le_prod₀ (fun c _ => uniformProb_nonneg _)
            (fun c hc => h.violProb_le c (hT'.1 hc))
      _ = p ^ T.card := by simp
  -- At most `D * |T|` constraints in `free(T)` intersect `vbl(T)`.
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
      have hc_not_T : c ∉ T := by
        have h1 := hc.1
        rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union] at h1
        exact fun ht => h1.2 (Or.inl ht)
      have hne : u ≠ c := fun he => hc_not_T (he ▸ huT)
      refine Finset.mem_biUnion.mpr ⟨u, huT, Finset.mem_filter.mpr
        ⟨hcC, hT'.1 huT, hcC, hne, ⟨v, Finset.mem_inter.mpr ⟨hvu, hv.1⟩⟩⟩⟩
    calc _ ≤ (T.biUnion (fun u => 𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj u c))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ T, (𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj u c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T, D := Finset.sum_le_sum fun u hu => h.depDeg_le u (hT'.1 hu)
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
/-- Length bound Eq. (17) from the proof of Lemma 6: `ℓ^T ≤ D^2 |T| + |T| - 1`. -/
theorem nonFreeList_length_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (nonFreeList Φ 𝒞 c₀ T).length ≤ D ^ 2 * T.card + T.card - 1 := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hlen : (nonFreeList Φ 𝒞 c₀ T).length =
      (𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T)).card := Finset.length_sort (· ≤ ·)
  have hset_eq : 𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T) =
      (T ∪ canonicalRejected Φ 𝒞 c₀ T).erase c₀ := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, freeConstraints,
      Finset.mem_erase]
    have hRsub : canonicalRejected Φ 𝒞 c₀ T ⊆ 𝒞 := hspec.2.2.1
    constructor
    · rintro ⟨hcC, hnot⟩
      refine ⟨fun he => hnot (Or.inl he), ?_⟩
      by_contra hnotTR
      exact hnot (Or.inr ⟨hcC, hnotTR⟩)
    · rintro ⟨hne, hTR⟩
      have hcC : c ∈ 𝒞 := hTR.elim (fun h => hT'.1 h) (fun h => hRsub h)
      exact ⟨hcC, fun h => h.elim hne (fun hf => hf.2 hTR)⟩
  have hdisj : Disjoint T (canonicalRejected Φ 𝒞 c₀ T) := by
    have := hspec.2.2.2.1; simpa [hfix] using this
  have hmem : c₀ ∈ T ∪ canonicalRejected Φ 𝒞 c₀ T := Finset.mem_union_left _ hT'.2.1
  rw [hlen, hset_eq, Finset.card_erase_of_mem hmem, Finset.card_union_of_disjoint hdisj]
  have hR := card_canonicalRejected_le Φ hD hT
  omega

/-- Auxiliary constant `2 p < 1` under Condition 1. -/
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

/-- **Lemma 6, Part 1 (`lem:2-tree-expansion-correlation-decay`, Eq. 14)**:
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
    _ ≤ p ^ T.card * (((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := by
        exact mul_le_mul_of_nonneg_left hpow_comb (pow_nonneg hp0 _)
    _ = (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := (mul_pow _ _ _).symm

/-- **Lemma 6, Part 2 (`lem:2-tree-expansion-correlation-decay`, Eq. 15)** for any subfamily
`ℱ ⊆ 𝔗_{𝒞, c₀}` (used both in full for Lemma 6 and truncated to `|T| ≤ L` in Lemma 9). -/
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
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr h2p_lt
  have h1_2p_le1 : 1 - 2 * p ≤ 1 := by linarith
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
        refine Finset.sum_congr rfl fun T _ => by congr 1; ring
    _ ≤ ∑ T ∈ ℱ, α * (((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (x T) (y T)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hT2 := hℱ hT
        have hTpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT2).2.2.1.card_pos
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (condProb_nonneg _ _)]
        have hlip := product_reciprocal_lipschitz (t := 2 * p) (by linarith) h2p_lt
          (x T) (y T)
          (fun i => ⟨by linarith [(hx T hT i).1], (hx T hT i).2⟩)
          (fun i => ⟨by linarith [(hy T hT i).1], (hy T hT i).2⟩)
        have hcond := condProb_allViolSet_free_le Φ h hT2
        have hlen := nonFreeList_length_le Φ h.depDeg_le hT2
        have hstep1 : ((1 - (1.2 : ℝ) * p) ^ (D * T.card))⁻¹ ≤
            ((1 - 2 * p) ^ (D * T.card))⁻¹ :=
          inv_anti₀ (pow_pos h1_2p_pos _)
            (pow_le_pow_left₀ (le_of_lt h1_2p_pos) (by linarith) _)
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
        have hlen_real : ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) ≤
            ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
          have hnat : (nonFreeList Φ 𝒞 c₀ T).length ≤ (D + 1) ^ 2 * T.card := by
            have h1 : (D + 1) ^ 2 * T.card = (D ^ 2 + 2 * D + 1) * T.card := by ring
            have h2 : D ^ 2 * T.card + T.card - 1 ≤ D ^ 2 * T.card + T.card := Nat.sub_le _ _
            nlinarith
          exact_mod_cast hnat
        have hlin_exp : ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) ≤ α * (1.2 : ℝ) ^ T.card := by
          calc ((nonFreeList Φ 𝒞 c₀ T).length : ℝ)
              ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := hlen_real
            _ ≤ ((D : ℝ) + 1) ^ 2 * ((2.1 : ℝ) * (1.2 : ℝ) ^ T.card) := by
                gcongr; exact natCast_le_two_point_one_mul_pow hTpos
            _ = α * (1.2 : ℝ) ^ T.card := by simp [α]; ring
        have hmain :
            condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
              ((nonFreeList Φ 𝒞 c₀ T).length : ℝ) /
                (1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1) ≤
            α * ((1.2 : ℝ) * β) ^ T.card := by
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
                  (α * (1.2 : ℝ) ^ T.card) := by
                have h1 : p ^ T.card * (((1 - 2 * p) ^ (D * T.card))⁻¹ *
                      ((1 - 2 * p) ^ ((nonFreeList Φ 𝒞 c₀ T).length + 1))⁻¹) ≤
                    p ^ T.card * (((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card :=
                  mul_le_mul_of_nonneg_left hpow_comb (pow_nonneg hp0 _)
                exact mul_le_mul h1 hlin_exp (Nat.cast_nonneg _) (by positivity)
            _ = α * ((1.2 : ℝ) * β) ^ T.card := by
                simp only [β, mul_pow]; ring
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

/-- **Lemma 6, Part 2 (`lem:2-tree-expansion-correlation-decay`, Eq. 15)** for the full family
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
