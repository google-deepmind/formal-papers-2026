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

public import Papers.arxiv_2608_08616.TwoTreeExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Boundary Free Constraints and Truncated 2-Tree Recursion

This module formalizes the boundary free-constraint reduction (**Lemma 4.2** and the cut equation
Eq. (23)) and the truncated $2$-tree marginal estimator (Eq. (21) and **Lemma 4.3**) from
Section 4.1 of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Boundary free constraints (`freeOne`) and Lemma 4.2 (`lem:free-1-probability`)**:
   cardinality bound `|free^(1)(T)| ≤ (D - 1)|T| + 1`, the cut equation Eq. (23)
   `free(T) \ free^(1)(T) = 𝒞 \ Γ^{≤2}_𝒞(T)`, and exact conditional probability reduction
   `ℙ[⋀_{c ∈ T} ¬c | free(T)] = ℙ[⋀_{c ∈ T} ¬c | free^(1)(T)]`.
2. **Truncated $2$-tree marginal estimator** `truncMargEst` ($\hat r^{(L)}_{\mathcal{C},c_0}$,
   Eq. (21), truncating **Lemma 3.5**) and **Lemma 4.3** (`lem:ratio-2-tree-correctness`):
   simultaneous induction via **Lemma 3.6** (and **Claim 3.7**) under **Condition 1.1** showing
   $-2p \le \hat r^{(L)}_{\mathcal{C},c_0} \le 2p$ and
   $|\hat r^{(L)}_{\mathcal{C},c_0} - r_{\mathcal{C},c_0}| \le 4 \cdot (0.9)^L$.
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Boundary Free Constraints, Cut Equation (Eq. 23), and Lemma 4.2 -/

section FreeOne

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Distance-1 free constraints `free^(1)(T) = {c ∈ free(T) : dist_{G(𝒞)}(c, T) = 1}`
(**Lemma 4.2**, `lem:free-1-probability`). -/
@[expose] def freeOne (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : Finset C :=
  (freeConstraints Φ 𝒞 c₀ T).filter (fun c => ∃ u ∈ T, (Φ.depGraph 𝒞).Adj c u)

/-- **Cut Equation (Eq. 23, `eq:cut-equation`)**: `free(T) \ free^(1)(T) = 𝒞 \ Γ^{≤2}_𝒞(T)` for
`T ∈ 𝔗_{𝒞, c₀}` (used in **Lemma 4.2**). -/
theorem freeConstraints_sdiff_freeOne (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    freeConstraints Φ 𝒞 c₀ T \ freeOne Φ 𝒞 c₀ T = 𝒞 \ Φ.inclNbrTwo 𝒞 T := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  ext c
  simp only [Finset.mem_sdiff, freeOne, Finset.mem_filter, freeConstraints, Finset.mem_union,
    CSPFormula.inclNbrTwo]
  constructor
  · rintro ⟨⟨hcC, hnotTR⟩, hnotAdj⟩
    refine ⟨hcC, ?_⟩
    rintro ⟨_, hcT | ⟨u, huT, hsq⟩⟩
    · exact hnotTR (Or.inl hcT)
    · have hno1 : ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj c w := fun w hw hadj =>
        hnotAdj ⟨⟨hcC, hnotTR⟩, w, hw, hadj⟩
      have hcand : c ∈ distTwoCandidates Φ 𝒞 T (canonicalRejected Φ 𝒞 c₀ T) := by
        rw [mem_distTwoCandidates_iff]
        exact ⟨hcC, fun hR => hnotTR (Or.inr hR), fun hTmem => hnotTR (Or.inl hTmem),
          hno1, u, huT, hsq⟩
      have hemp : distTwoCandidates Φ 𝒞 T (canonicalRejected Φ 𝒞 c₀ T) = ∅ := by
        have h := hspec.candidates_empty
        rwa [hfix] at h
      rw [hemp] at hcand
      exact Finset.notMem_empty c hcand
  · rintro ⟨hcC, hnotNbr2⟩
    have hc_notT : c ∉ T := fun h => hnotNbr2 ⟨hcC, Or.inl h⟩
    have hc_noSq : ∀ u ∈ T, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c u :=
      fun u hu hsq => hnotNbr2 ⟨hcC, Or.inr ⟨u, hu, hsq⟩⟩
    have hc_notR : c ∉ canonicalRejected Φ 𝒞 c₀ T := by
      intro hR
      rcases hspec.rejected_nbr c hR with ⟨u, hu, hsq⟩
      rw [hfix] at hu
      exact hc_noSq u hu hsq
    have hc_noAdj : ∀ u ∈ T, ¬(Φ.depGraph 𝒞).Adj c u :=
      fun u hu hadj => hc_noSq u hu ⟨hadj.ne, Or.inl hadj⟩
    refine ⟨⟨hcC, not_or.mpr ⟨hc_notT, hc_notR⟩⟩, ?_⟩
    rintro ⟨_, u, hu, hadj⟩
    exact hc_noAdj u hu hadj

/-- Every constraint in `𝒞 \ Γ^{≤2}_𝒞(T)` has scope disjoint from `vbl(T ∪ free^(1)(T))`. -/
theorem disjoint_vblSet_of_not_inclNbrTwo (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    Disjoint (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) (Φ.vblSet (𝒞 \ Φ.inclNbrTwo 𝒞 T)) := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, _⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [CSPFormula.vblSet, Finset.mem_biUnion] at hv1 hv2
  rcases hv1 with ⟨b, hb, hvb⟩
  rcases hv2 with ⟨c, hc, hvc⟩
  rcases Finset.mem_sdiff.mp hc with ⟨hcC, hnot2⟩
  rcases Finset.mem_union.mp hb with hbT | hbF1
  · by_cases hcb : c = b
    · exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inl (hcb ▸ hbT)⟩)
    · have hadj : (Φ.depGraph 𝒞).Adj c b :=
        ⟨hcC, hT_sub hbT, hcb, ⟨v, Finset.mem_inter.mpr ⟨hvc, hvb⟩⟩⟩
      exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inr ⟨b, hbT, ⟨hcb, Or.inl hadj⟩⟩⟩)
  · rcases Finset.mem_filter.mp hbF1 with ⟨hbFree, u, huT, hbu⟩
    have hbC : b ∈ 𝒞 := Finset.sdiff_subset hbFree
    by_cases hcu : c = u
    · exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inl (hcu ▸ huT)⟩)
    · by_cases hcb : c = b
      · exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inr ⟨u, huT, ⟨hcu, Or.inl (hcb ▸ hbu)⟩⟩⟩)
      · have hcb_adj : (Φ.depGraph 𝒞).Adj c b :=
          ⟨hcC, hbC, hcb, ⟨v, Finset.mem_inter.mpr ⟨hvc, hvb⟩⟩⟩
        exact hnot2 (Finset.mem_filter.mpr
          ⟨hcC, Or.inr ⟨u, huT, ⟨hcu, Or.inr ⟨b, hcb_adj, hbu⟩⟩⟩⟩)

/-- **Lemma 4.2, Part 2 (`lem:free-1-probability`)**:
`ℙ[⋀_{c ∈ T} ¬c | free(T)] = ℙ[⋀_{c ∈ T} ¬c | free^(1)(T)]`. -/
theorem condProb_allViolSet_free_eq_freeOne
    [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hpos : 0 < Φ.partitionFun (𝒞 \ Φ.inclNbrTwo 𝒞 T)) :
    condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) =
      condProb (Φ.allViolSet T) (Φ.solSet (freeOne Φ 𝒞 c₀ T)) := by
  have hcut := freeConstraints_sdiff_freeOne Φ hT
  have hfree_eq : freeConstraints Φ 𝒞 c₀ T =
      freeOne Φ 𝒞 c₀ T ∪ (𝒞 \ Φ.inclNbrTwo 𝒞 T) := by
    rw [← hcut]
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  rw [hfree_eq, Φ.solSet_union]
  have hdisj := disjoint_vblSet_of_not_inclNbrTwo Φ hT
  have hE : DependsOnlyOn (Φ.allViolSet T) (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) :=
    dependsOnlyOn_mono (dependsOnlyOn_allViolSet Φ T)
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)
  have hF : DependsOnlyOn (Φ.solSet (freeOne Φ 𝒞 c₀ T)) (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) :=
    dependsOnlyOn_mono (dependsOnlyOn_solSet Φ (freeOne Φ 𝒞 c₀ T))
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right)
  have hG : DependsOnlyOn (Φ.solSet (𝒞 \ Φ.inclNbrTwo 𝒞 T))
      (Φ.vblSet (𝒞 \ Φ.inclNbrTwo 𝒞 T)) := dependsOnlyOn_solSet Φ _
  have hGne : (Φ.solSet (𝒞 \ Φ.inclNbrTwo 𝒞 T)).Nonempty := Finset.card_pos.mp hpos
  exact condProb_inter_right_of_disjoint hE hF hG hdisj hGne

/-- Graph on `T` where `u ~ v` iff `u ≠ v` and some `b ∈ S` is adjacent to both in `G(𝒞)`. -/
private def commonNbrGraph (Φ : CSPFormula V Q C) (𝒞 T S : Finset C) :
    SimpleGraph {u : C // u ∈ T} where
  Adj u v := u ≠ v ∧ ∃ b ∈ S, (Φ.depGraph 𝒞).Adj b u.1 ∧ (Φ.depGraph 𝒞).Adj b v.1
  symm := ⟨by
    rintro u v ⟨hne, b, hb, h1, h2⟩
    exact ⟨hne.symm, b, hb, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [LinearOrder C] in
private lemma commonNbrGraph_le_insert (Φ : CSPFormula V Q C) (𝒞 T S : Finset C) (b : C) :
    commonNbrGraph Φ 𝒞 T S ≤ commonNbrGraph Φ 𝒞 T (insert b S) :=
  fun _ _ ⟨hne, x, hx, h1, h2⟩ => ⟨hne, x, Finset.mem_insert_of_mem hx, h1, h2⟩

omit [LinearOrder C] in
/-- A walk in `commonNbrGraph Φ 𝒞 T (insert b S)` connecting two vertices not reachable in
`commonNbrGraph Φ 𝒞 T S` must reach a neighbor of `b` inside the original graph. -/
private lemma commonNbrGraph_walk_hits_nbr (Φ : CSPFormula V Q C) (𝒞 T S : Finset C) (b : C)
    {a z : {u : C // u ∈ T}} (p : (commonNbrGraph Φ 𝒞 T (insert b S)).Walk a z)
    (hn : ¬(commonNbrGraph Φ 𝒞 T S).Reachable a z) :
    ∃ u : {u : C // u ∈ T},
      (Φ.depGraph 𝒞).Adj b u.1 ∧ (commonNbrGraph Φ 𝒞 T S).Reachable a u := by
  induction p with
  | nil => exact absurd (SimpleGraph.Reachable.refl _) hn
  | @cons a m z ham p' ih =>
    by_cases h1 : (commonNbrGraph Φ 𝒞 T S).Adj a m
    · have hn' : ¬(commonNbrGraph Φ 𝒞 T S).Reachable m z := fun hr => hn (h1.reachable.trans hr)
      rcases ih hn' with ⟨u, hu, hmu⟩
      exact ⟨u, hu, h1.reachable.trans hmu⟩
    · rcases ham with ⟨hne_am, b', hb', hba, hbm⟩
      rcases Finset.mem_insert.mp hb' with rfl | hbS
      · exact ⟨a, hba, SimpleGraph.Reachable.refl a⟩
      · exact absurd ⟨hne_am, b', hbS, hba, hbm⟩ h1

omit [LinearOrder C] in
/-- Any two distinct components of `commonNbrGraph Φ 𝒞 T S` that merge after inserting `b`
contain a neighbor of `b`. -/
private lemma commonNbrGraph_merge_of_map_eq (Φ : CSPFormula V Q C) (𝒞 T S : Finset C) (b : C)
    {c₁ c₁' : (commonNbrGraph Φ 𝒞 T S).ConnectedComponent}
    (hfeq : SimpleGraph.ConnectedComponent.map
        (SimpleGraph.Hom.ofLE (commonNbrGraph_le_insert Φ 𝒞 T S b)) c₁ =
      SimpleGraph.ConnectedComponent.map
        (SimpleGraph.Hom.ofLE (commonNbrGraph_le_insert Φ 𝒞 T S b)) c₁')
    (hne : c₁ ≠ c₁') :
    ∃ u : {u : C // u ∈ T},
      (Φ.depGraph 𝒞).Adj b u.1 ∧ c₁ = (commonNbrGraph Φ 𝒞 T S).connectedComponentMk u := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
  obtain ⟨y, rfl⟩ := Quot.exists_rep c₁'
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hfeq
  have hnot : ¬(commonNbrGraph Φ 𝒞 T S).Reachable x y :=
    fun hr => hne (SimpleGraph.ConnectedComponent.sound hr)
  rcases commonNbrGraph_walk_hits_nbr Φ 𝒞 T S b w hnot with ⟨u, hu, hxu⟩
  exact ⟨u, hu, SimpleGraph.ConnectedComponent.sound hxu⟩

omit [LinearOrder C] in
/-- Adding one vertex `b` connecting `d ≥ 1` vertices of `T` reduces the number of connected
components of `commonNbrGraph` by at most `d - 1`. -/
private lemma card_connectedComponent_insert_step (Φ : CSPFormula V Q C) (𝒞 T S : Finset C)
    (b : C) (hb_nbr : (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).Nonempty) :
    Nat.card (commonNbrGraph Φ 𝒞 T S).ConnectedComponent ≤
      Nat.card (commonNbrGraph Φ 𝒞 T (insert b S)).ConnectedComponent +
        ((T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card - 1) := by
  classical
  set H₁ := commonNbrGraph Φ 𝒞 T S
  set H₂ := commonNbrGraph Φ 𝒞 T (insert b S)
  let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₂.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (commonNbrGraph_le_insert Φ 𝒞 T S b))
  let N_b : Finset {u : C // u ∈ T} :=
    Finset.univ.filter (fun u => (Φ.depGraph 𝒞).Adj b u.1)
  have hNb_card : N_b.card = (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huT, hadj⟩
      exact ⟨⟨u, huT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  rcases hb_nbr with ⟨u₀, hu₀⟩
  rcases Finset.mem_filter.mp hu₀ with ⟨hu₀T, hbu₀⟩
  let r₀ : {u : C // u ∈ T} := ⟨u₀, hu₀T⟩
  let target : H₂.ConnectedComponent := H₂.connectedComponentMk r₀
  let ImgNb : Finset H₁.ConnectedComponent := N_b.image H₁.connectedComponentMk
  have hImg_to_target : ∀ c ∈ ImgNb, f c = target := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
    have hreach : H₂.Reachable u r₀ := by
      by_cases heq : u = r₀
      · rw [heq]
      · exact SimpleGraph.Adj.reachable
          ⟨heq, b, Finset.mem_insert_self b S, (Finset.mem_filter.mp hu).2, hbu₀⟩
    exact SimpleGraph.ConnectedComponent.sound hreach
  have hnot_merge : ∀ c₁ c₁', c₁ ∉ ImgNb → f c₁ = f c₁' → c₁ = c₁' := by
    intro c₁ c₁' hc₁ hfeq
    by_contra hne
    rcases commonNbrGraph_merge_of_map_eq Φ 𝒞 T S b hfeq hne with ⟨u, hu, rfl⟩
    exact hc₁ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
  have hinj_off : Set.InjOn f (Finset.univ \ ImgNb : Finset H₁.ConnectedComponent) :=
    fun _ hc₁ _ _ hfeq => hnot_merge _ _ (Finset.mem_sdiff.mp hc₁).2 hfeq
  have hmaps_off : ∀ c ∈ Finset.univ \ ImgNb, f c ∈ Finset.univ.erase target := fun c hc =>
    Finset.mem_erase.mpr ⟨fun hft => by
      have hr0_mem : H₁.connectedComponentMk r₀ ∈ ImgNb :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu₀⟩)
      have heq := hnot_merge c _ (Finset.mem_sdiff.mp hc).2
        (hft.trans (hImg_to_target _ hr0_mem).symm)
      exact (Finset.mem_sdiff.mp hc).2 (heq ▸ hr0_mem), Finset.mem_univ _⟩
  have hcard_off : (Finset.univ \ ImgNb).card ≤ (Finset.univ.erase target).card :=
    Finset.card_le_card_of_injOn f hmaps_off hinj_off
  have hcard_tot :
      Fintype.card H₁.ConnectedComponent = (Finset.univ \ ImgNb).card + ImgNb.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hcard_erase : (Finset.univ.erase target).card + 1 = Fintype.card H₂.ConnectedComponent := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card H₂.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨target⟩
    omega
  have hImg_le : ImgNb.card ≤ N_b.card := Finset.card_image_le
  have hNb_pos : 1 ≤ N_b.card :=
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu₀⟩⟩
  omega

omit [LinearOrder C] in
/-- Component-count invariant over subsets `S` of neighbors of `T`:
`|T| ≤ #cc(commonNbrGraph Φ 𝒞 T S) + ∑_{b ∈ S} (d_T(b) - 1)`. -/
private lemma card_le_connectedComponent_add_sum (Φ : CSPFormula V Q C) (𝒞 T S : Finset C)
    (hS : ∀ b ∈ S, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).Nonempty) :
    T.card ≤ Nat.card (commonNbrGraph Φ 𝒞 T S).ConnectedComponent +
      ∑ b ∈ S, ((T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card - 1) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    let _ : Fintype (commonNbrGraph Φ 𝒞 T ∅).ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hbot : commonNbrGraph Φ 𝒞 T ∅ = ⊥ := by
      ext u v
      exact iff_of_false (fun ⟨_, _, hb, _⟩ => Finset.notMem_empty _ hb) (fun h => h)
    have hinj : Function.Bijective (commonNbrGraph Φ 𝒞 T ∅).connectedComponentMk := by
      refine ⟨fun u v h => ?_, fun c => Quot.exists_rep c⟩
      have hr := SimpleGraph.ConnectedComponent.exact h
      rw [hbot] at hr
      obtain ⟨w⟩ := hr
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    rw [← Fintype.card_of_bijective hinj, Fintype.card_coe]
  | @insert b s hbs ih =>
    have hb_nbr := hS b (Finset.mem_insert_self b s)
    have h1 := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    have h2 := card_connectedComponent_insert_step Φ 𝒞 T s b hb_nbr
    rw [Finset.sum_insert hbs]
    omega

omit [LinearOrder C] in
/-- For a $2$-tree `T`, the common-neighbor graph on `T` induced by all outside neighbors `N(T)`
is connected and therefore has a single connected component. -/
private lemma commonNbrGraph_card_connectedComponent_eq_one (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} (hc₀T : c₀ ∈ T) (hT_tree : IsTwoTree (Φ.depGraph 𝒞) T) :
    Nat.card (commonNbrGraph Φ 𝒞 T
      (𝒞.filter (fun b => b ∉ T ∧ ∃ u ∈ T, (Φ.depGraph 𝒞).Adj b u))).ConnectedComponent = 1 := by
  classical
  set NT := 𝒞.filter (fun b => b ∉ T ∧ ∃ u ∈ T, (Φ.depGraph 𝒞).Adj b u)
  have hNT_conn : (commonNbrGraph Φ 𝒞 T NT).Connected := by
    have : Nonempty {u : C // u ∈ T} := ⟨⟨c₀, hc₀T⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := hT_tree.connected ⟨a.1, Finset.mem_coe.mpr a.2⟩ ⟨b.1, Finset.mem_coe.mpr b.2⟩
    let f : (sqGraph (Φ.depGraph 𝒞)).induce (T : Set C) →g commonNbrGraph Φ 𝒞 T NT :=
      { toFun := fun z => ⟨z.1, Finset.mem_coe.mp z.2⟩
        map_rel' := by
          intro x y hxy
          refine ⟨fun he => hxy.1 (congrArg Subtype.val he), ?_⟩
          rcases hxy.2 with hadj | ⟨w₀, hw1, hw2⟩
          · exact absurd hadj (hT_tree.indep x.1 x.2 y.1 y.2)
          · have hw0_notT : w₀ ∉ T := fun h => hT_tree.indep x.1 x.2 w₀ h hw1
            have hw0_NT : w₀ ∈ NT :=
              Finset.mem_filter.mpr ⟨hw1.2.1, hw0_notT, x.1, x.2, hw1.symm⟩
            exact ⟨w₀, hw0_NT, hw1.symm, hw2⟩ }
    exact ⟨w.map f⟩
  let _ : Fintype (commonNbrGraph Φ 𝒞 T NT).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_one_iff.mpr
    ⟨(commonNbrGraph Φ 𝒞 T NT).connectedComponentMk ⟨c₀, hc₀T⟩, fun b => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep b
      exact SimpleGraph.ConnectedComponent.sound (hNT_conn v ⟨c₀, hc₀T⟩)⟩

/-- **Lemma 4.2, Part 1 (`lem:free-1-probability`)**:
`|free^(1)(T)| + |T| ≤ D * |T| + 1`, and in particular `|free^(1)(T)| ≤ (D - 1) * |T| + 1`
for `D ≥ 1`. -/
theorem card_freeOne_add_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (freeOne Φ 𝒞 c₀ T).card + T.card ≤ D * T.card + 1 := by
  classical
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, hT_tree⟩
  set NT := 𝒞.filter (fun b => b ∉ T ∧ ∃ u ∈ T, (Φ.depGraph 𝒞).Adj b u)
  have hF1_sub : freeOne Φ 𝒞 c₀ T ⊆ NT := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbFree, hbAdj⟩
    rcases Finset.mem_sdiff.mp hbFree with ⟨hbC, hbNotTR⟩
    exact Finset.mem_filter.mpr ⟨hbC, fun h => hbNotTR (Finset.mem_union_left _ h), hbAdj⟩
  have hNT_nbr : ∀ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).Nonempty := by
    intro b hb
    rcases (Finset.mem_filter.mp hb).2.2 with ⟨u, hu, hadj⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  have hcomp := card_le_connectedComponent_add_sum Φ 𝒞 T NT hNT_nbr
  rw [commonNbrGraph_card_connectedComponent_eq_one Φ hc₀T hT_tree] at hcomp
  have hsum_split :
      (∑ b ∈ NT, ((T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card - 1)) + NT.card =
      ∑ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card := by
    have h1 : NT.card = ∑ _b ∈ NT, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hpos : 1 ≤ (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card :=
      Finset.card_pos.mpr (hNT_nbr b hb)
    omega
  have hdouble :
      ∑ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card ≤ D * T.card := by
    calc ∑ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card
        = ∑ b ∈ NT, ∑ u ∈ T, (if (Φ.depGraph 𝒞).Adj b u then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ u ∈ T, ∑ b ∈ NT, (if (Φ.depGraph 𝒞).Adj b u then 1 else 0) := Finset.sum_comm
      _ = ∑ u ∈ T, (NT.filter (fun b => (Φ.depGraph 𝒞).Adj b u)).card :=
          Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ u ∈ T, Φ.depDeg 𝒞 u := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun b hb => ?_
          rcases Finset.mem_filter.mp hb with ⟨hbNT, hadj⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbNT).1, hadj.symm⟩
      _ ≤ ∑ _u ∈ T, D := Finset.sum_le_sum fun u hu => hD u (hT_sub hu)
      _ = T.card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ = D * T.card := Nat.mul_comm _ _
  have hF1_le : (freeOne Φ 𝒞 c₀ T).card ≤ NT.card := Finset.card_le_card hF1_sub
  omega

/-- **Lemma 4.2, Part 1 (`lem:free-1-probability`)**: `|free^(1)(T)| ≤ (D - 1) * |T| + 1`
whenever `D ≥ 1`. -/
theorem card_freeOne_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD1 : 1 ≤ D) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (freeOne Φ 𝒞 c₀ T).card ≤ (D - 1) * T.card + 1 := by
  have h := card_freeOne_add_le Φ hD hT
  have hmul : (D - 1) * T.card + T.card = D * T.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hD1]
  omega

end FreeOne

/-! ### 2. Truncated Marginal Estimator and Accuracy (Eq. 21 & Lemma 4.3) -/

section TruncatedEstimator

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [DecidableEq C] [LinearOrder C]

/-- Truncated deterministic marginal estimator `r̂^{(L)}_{𝒞, c₀}`
(Eq. (21), `eq:2-tree-recursion-truncation`), truncating the $2$-tree expansion of **Lemma 3.5**. -/
@[expose] noncomputable def truncMargEst (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    ℕ → ℝ
  | 0 => 0
  | L + 1 =>
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card ≤ L + 1),
      (-1 : ℝ) ^ (T.card - 1) *
        condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
        ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length,
          (1 - (if 1 ≤ T.card then
            truncMargEst Φ (nonFreePrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nonFreeList Φ 𝒞 c₀ T)[i.1]'i.2) (L + 1 - T.card) else 0))⁻¹
termination_by L => L
decreasing_by omega

/-- Base case `r̂^{(0)}_{𝒞, c₀} = 0` of `truncMargEst`. -/
lemma truncMargEst_zero (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    truncMargEst Φ 𝒞 c₀ 0 = 0 := by
  rw [truncMargEst]

/-- Recursive unfolding Eq. (21) of `truncMargEst` at budget `L + 1`. -/
lemma truncMargEst_succ (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (L : ℕ) :
    truncMargEst Φ 𝒞 c₀ (L + 1) =
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card ≤ L + 1),
        (-1 : ℝ) ^ (T.card - 1) *
          condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) *
          ∏ i : Fin (nonFreeList Φ 𝒞 c₀ T).length,
            (1 - truncMargEst Φ (nonFreePrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nonFreeList Φ 𝒞 c₀ T)[i.1]'i.2) (L + 1 - T.card))⁻¹ := by
  rw [truncMargEst]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp (Finset.mem_filter.mp hT).1 with ⟨_, _, hT_tree⟩
  have hpos : 1 ≤ T.card := hT_tree.nonempty.card_pos
  simp only [hpos, ↓reduceIte]

/-- Auxiliary bound `(1 - 2 p)^{-(D + 1)^2} ≤ 1.22` under **Condition 1.1**
(`cond:sym-counting-LLL`). -/
private lemma inv_one_sub_two_p_pow_le {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hlll : CountingLLLCondition p D) :
    ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹ ≤ 1.22 := by
  have hlll' : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hlll
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDsq : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hp_le : p ≤ 1 / (16 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    have : 4 * Real.exp 1 * p * 4 ≤ 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 := by gcongr
    linarith
  have h2p_lt : 2 * p < 0.0461 := by
    have h1 : 2 * p ≤ 1 / (8 * Real.exp 1) := by
      calc 2 * p ≤ 2 * (1 / (16 * Real.exp 1)) := by linarith
        _ = 1 / (8 * Real.exp 1) := by ring
    have h2 : 1 / (8 * Real.exp 1) < (0.0461 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have h1_2p_pos : 0 < 1 - 2 * p := by linarith
  have hstep1 : (1 - 2 * p)⁻¹ ≤ Real.exp (2 * p / (1 - 2 * p)) := by
    have heq : (1 - 2 * p)⁻¹ = 1 + 2 * p / (1 - 2 * p) := by
      field_simp [ne_of_gt h1_2p_pos]; ring
    rw [heq]
    linarith [Real.add_one_le_exp (2 * p / (1 - 2 * p))]
  have hpow : ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹ ≤
      Real.exp (((D + 1) ^ 2 : ℕ) * (2 * p / (1 - 2 * p))) := by
    rw [← inv_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hstep1 _
  have hexp_le : (((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - 2 * p)) ≤ 0.195 := by
    have hnum : (((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p) ≤ 1 / (2 * Real.exp 1) := by
      have hcast : (((D + 1) ^ 2 : ℕ) : ℝ) = ((D : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [hcast, le_div_iff₀ (by positivity)]
      linarith
    have hnum_lt : 1 / (2 * Real.exp 1) ≤ (0.184 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - 2 * p))
        = ((((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p)) / (1 - 2 * p) := by ring
      _ ≤ 0.184 / 0.9539 :=
          div_le_div₀ (by norm_num) (hnum.trans hnum_lt) (by norm_num) (by linarith)
      _ ≤ 0.195 := by norm_num
  have hexp_195 : Real.exp (0.195 : ℝ) ≤ 1.22 := by
    have hb := Real.exp_bound (x := (0.195 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    have h1 := (abs_sub_le_iff.mp hb).1
    norm_num at h1 ⊢
    linarith
  exact hpow.trans ((Real.exp_le_exp.mpr hexp_le).trans hexp_195)

/-- Numerical constants from the proof of **Lemma 4.3** (`lem:ratio-2-tree-correctness`):
under **Condition 1.1** (`4 e p (D+1)^2 ≤ 1`) and `1 ≤ D`, with `α = 2.1 (D+1)^2` and
`β = p (1 - 2p)^{-(D+1)^2}`, we have `β ≤ 1.22 p`, `e D^2 β < 0.32`, and `α β < 0.25`. -/
lemma lemma9_constants {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hlll : CountingLLLCondition p D) :
    let α : ℝ := (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2
    let β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
    β ≤ (1.22 : ℝ) * p ∧
    Real.exp 1 * (D : ℝ) ^ 2 * β < 0.32 ∧
    α * β < 0.25 ∧
    (1.2 : ℝ) * Real.exp 1 * (D : ℝ) ^ 2 * β < 0.4 ∧
    (1.2 : ℝ) * α * β < 0.3 := by
  intro α β
  have hlll' : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hlll
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hpG : p * ((D : ℝ) + 1) ^ 2 ≤ 1 / (4 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hinv_le_122 := inv_one_sub_two_p_pow_le hp0 hD hlll
  have hβ_le : β ≤ (1.22 : ℝ) * p := by
    calc β = p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹ := rfl
      _ ≤ p * 1.22 := mul_le_mul_of_nonneg_left hinv_le_122 hp0
      _ = (1.22 : ℝ) * p := by ring
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr (two_mul_p_lt_one hp0 hD hlll)
  have hβ_nn : 0 ≤ β := by positivity
  have hD2_le : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have heD2β : Real.exp 1 * (D : ℝ) ^ 2 * β < 0.32 := by
    calc Real.exp 1 * (D : ℝ) ^ 2 * β
        ≤ Real.exp 1 * ((D : ℝ) + 1) ^ 2 * ((1.22 : ℝ) * p) := by gcongr
      _ = (1.22 : ℝ) / 4 * (4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2) := by ring
      _ ≤ (1.22 : ℝ) / 4 * 1 := by gcongr
      _ < 0.32 := by norm_num
  have hαβ : α * β < 0.25 := by
    have h1 : (2.1 : ℝ) * 1.22 / (4 * Real.exp 1) < 0.25 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    calc α * β
        ≤ (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2 * ((1.22 : ℝ) * p) := by gcongr
      _ = (2.1 : ℝ) * 1.22 * (p * ((D : ℝ) + 1) ^ 2) := by ring
      _ ≤ (2.1 : ℝ) * 1.22 * (1 / (4 * Real.exp 1)) := by gcongr
      _ = (2.1 : ℝ) * 1.22 / (4 * Real.exp 1) := by ring
      _ < 0.25 := h1
  refine ⟨hβ_le, heD2β, hαβ, ?_, ?_⟩ <;> linarith

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] in
/-- Every recursive subinstance `(𝒟_i^T, c_i^T)` stays inside `𝒟` with `c_i^T ∈ 𝒟_i^T`. -/
private lemma nonFreePrefix_subset_and_mem (Φ : CSPFormula V Q C) (𝒟 T : Finset C) (c : C)
    (i : Fin (nonFreeList Φ 𝒟 c T).length) :
    nonFreePrefix Φ 𝒟 c T (i.1 + 1) ⊆ 𝒟 ∧
    ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) ∈ nonFreePrefix Φ 𝒟 c T (i.1 + 1) := by
  refine ⟨?_, ?_⟩
  · refine Finset.union_subset Finset.sdiff_subset ?_
    intro x hx
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hx)
    exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).1
  · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
    have hlt : i.1 < ((nonFreeList Φ 𝒟 c T).take (i.1 + 1)).length := by
      rw [List.length_take]; omega
    have hget : ((nonFreeList Φ 𝒟 c T).take (i.1 + 1))[i.1]'hlt =
        (nonFreeList Φ 𝒟 c T)[i.1]'i.2 := List.getElem_take
    rw [← hget]
    exact List.getElem_mem hlt

/-- Coordinatewise upper bound transfer for `maxAbsDiff`. -/
private lemma maxAbsDiff_le_of_forall {ℓ : ℕ} {x y : Fin ℓ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin ℓ, |x i - y i| ≤ B) : maxAbsDiff x y ≤ B := by
  unfold maxAbsDiff
  split_ifs with hlen
  · exact Finset.sup'_le _ _ fun i _ => h i
  · exact hB

/-- Triangle-inequality bound on `|twoTreeExpansionFnSub Φ 𝒟 c ℱ x|` via **Lemma 3.6, Part 1**. -/
private lemma abs_twoTreeExpansionFnSub_le_sum_pow [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒟 p D)
    {c : C} {ℱ : Finset (Finset C)} (hℱ : ℱ ⊆ Φ.twoTrees 𝒟 c)
    (x : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ)
    (hx : ∀ T ∈ ℱ, ∀ i, -2 * p ≤ x T i ∧ x T i ≤ 2 * p) :
    |twoTreeExpansionFnSub Φ 𝒟 c ℱ x| ≤
      ∑ T ∈ ℱ, (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹) ^ T.card := by
  unfold twoTreeExpansionFnSub
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
  have h2p := two_mul_p_lt_one h.p_nonneg h.one_le_D h.lll
  have hprod_nn : 0 ≤ ∏ i : Fin (nonFreeList Φ 𝒟 c T).length, (1 - x T i)⁻¹ :=
    Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [(hx T hT i).2])
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (condProb_nonneg _ _), abs_of_nonneg hprod_nn]
  exact twoTree_single_bound Φ h (hℱ hT) (x T) (hx T hT)

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [LinearOrder C] in
/-- Grouping `∑ T ∈ ℱ, β ^ |T|` by tree size `t ∈ Icc a b` using the $2$-tree count bound
`card_twoTrees_size_le_exp`. -/
private lemma sum_twoTrees_sub_pow_le [Finite C] (Φ : CSPFormula V Q C)
    {𝒟 : Finset C} {D : ℕ} (hD : ∀ u ∈ 𝒟, Φ.depDeg 𝒟 u ≤ D)
    {c : C} {ℱ : Finset (Finset C)} (hℱ : ℱ ⊆ Φ.twoTrees 𝒟 c)
    {a b : ℕ} (ha : 1 ≤ a) (hmaps : ∀ T ∈ ℱ, T.card ∈ Finset.Icc a b)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∑ T ∈ ℱ, β ^ T.card ≤
      ∑ t ∈ Finset.Icc a b, (Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) * β := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht1 : 1 ≤ t := ha.trans (Finset.mem_Icc.mp ht).1
  have hfib_sub : ℱ.filter (fun T => T.card = t) ⊆
      (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) :=
    fun T hT => Finset.mem_filter.mpr
      ⟨hℱ (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
  have hpow : β ^ t = β ^ (t - 1) * β := by
    cases t with
    | zero => omega
    | succ k => exact pow_succ β k
  calc ∑ T ∈ ℱ.filter (fun T => T.card = t), β ^ T.card
      = ∑ _T ∈ ℱ.filter (fun T => T.card = t), β ^ t :=
        Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    _ = ((ℱ.filter (fun T => T.card = t)).card : ℝ) * β ^ t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) * β ^ t :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hfib_sub))
          (pow_nonneg hβ t)
    _ ≤ (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t :=
        mul_le_mul_of_nonneg_right (card_twoTrees_size_le_exp Φ hD c ht1) (pow_nonneg hβ t)
    _ = (Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) * β := by
        rw [hpow, ← mul_assoc, ← mul_pow]

/-- Finite geometric series bound `∑_{t=a}^b r^{t-1} β ≤ r^{a-1} β / (1 - r)` for `0 ≤ r < 1`. -/
private lemma sum_Icc_geom_le {r β : ℝ} {a b : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hβ : 0 ≤ β) (ha : 1 ≤ a) :
    ∑ t ∈ Finset.Icc a b, r ^ (t - 1) * β ≤ r ^ (a - 1) * β / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  by_cases hab : a ≤ b
  · let K := b + 1 - a
    have hshift : ∑ t ∈ Finset.Icc a b, r ^ (t - 1) * β =
        (∑ j ∈ Finset.range K, r ^ j) * (r ^ (a - 1) * β) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
      · intro t₁ h₁ t₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Icc] at ht
        have hexp : t - 1 = (t - a) + (a - 1) := by omega
        rw [hexp, pow_add]; ring
    rw [hshift, geom_sum_eq (ne_of_lt hr1)]
    have hle : (r ^ K - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hnn : 0 ≤ r ^ K := pow_nonneg hr0 K
      have heq : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        field_simp [ne_of_gt h1r, sub_ne_zero.mpr (ne_of_lt hr1)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
    calc ((r ^ K - 1) / (r - 1)) * (r ^ (a - 1) * β)
        ≤ (1 / (1 - r)) * (r ^ (a - 1) * β) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = r ^ (a - 1) * β / (1 - r) := by ring
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

/-- Geometric convolution bound used in the propagated-error step of **Lemma 4.3**:
`0.3 * ∑_{t=1}^{M+1} 0.4^{t-1} * (4 * 0.9^{M+1-t}) ≤ 2.4 * 0.9^{M+1}`. -/
private lemma sum_Icc_conv_04_09_le (M : ℕ) :
    (0.3 : ℝ) * ∑ t ∈ Finset.Icc 1 (M + 1),
      (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) ≤
    (2.4 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
  have hsum_eq :
      ∑ t ∈ Finset.Icc 1 (M + 1), (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) =
      (4 * (0.9 : ℝ) ^ M) * ∑ k ∈ Finset.range (M + 1), ((0.4 : ℝ) / 0.9) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro t₁ h₁ t₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have hadd : (M + 1 - t) + (t - 1) = M := by omega
      have h09 : (0.9 : ℝ) ^ (t - 1) ≠ 0 := by positivity
      have hpow : (0.9 : ℝ) ^ M = (0.9 : ℝ) ^ (M + 1 - t) * (0.9 : ℝ) ^ (t - 1) := by
        rw [← pow_add, hadd]
      rw [div_pow, hpow]
      field_simp [h09]
  rw [hsum_eq, geom_sum_eq (by norm_num : (0.4 : ℝ) / 0.9 ≠ 1)]
  have hgeom_le : (((0.4 : ℝ) / 0.9) ^ (M + 1) - 1) / ((0.4 : ℝ) / 0.9 - 1) ≤ 9 / 5 := by
    have hnn : (0 : ℝ) ≤ ((0.4 : ℝ) / 0.9) ^ (M + 1) := by positivity
    have heq : (((0.4 : ℝ) / 0.9) ^ (M + 1) - 1) / ((0.4 : ℝ) / 0.9 - 1) =
        (1 - ((0.4 : ℝ) / 0.9) ^ (M + 1)) * (9 / 5) := by ring
    rw [heq]; linarith
  calc (0.3 : ℝ) * ((4 * (0.9 : ℝ) ^ M) *
        ((((0.4 : ℝ) / 0.9) ^ (M + 1) - 1) / ((0.4 : ℝ) / 0.9 - 1)))
      ≤ (0.3 : ℝ) * ((4 * (0.9 : ℝ) ^ M) * (9 / 5)) := by gcongr
    _ = (2.4 : ℝ) * ((0.9 : ℝ) ^ M * 0.9) := by ring
    _ = (2.4 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by rw [pow_succ]

/-- Inductive stability step of **Lemma 4.3**: if all recursive calls with budget `< M + 1`
lie in `[-2p, 2p]`, then `|r̂^{(M+1)}_{𝒟, c}| ≤ 2p`. -/
private lemma truncMargEst_succ_abs_le [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒟 p D)
    {c : C} (M : ℕ)
    (hxEst_b : ∀ T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1),
      ∀ i : Fin (nonFreeList Φ 𝒟 c T).length,
        -2 * p ≤ truncMargEst Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
            ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card) ∧
          truncMargEst Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
            ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card) ≤ 2 * p) :
    |truncMargEst Φ 𝒟 c (M + 1)| ≤ 2 * p := by
  set β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
  obtain ⟨hβ_le, heD2β, _, _, _⟩ := lemma9_constants h.p_nonneg h.one_le_D h.lll
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr (two_mul_p_lt_one h.p_nonneg h.one_le_D h.lll)
  have hβ_nn : 0 ≤ β := by have := h.p_nonneg; positivity
  set ℱ_le := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
  let xEst : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ :=
    fun T i => truncMargEst Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
      ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card)
  have hmaps : ∀ T ∈ ℱ_le, T.card ∈ Finset.Icc 1 (M + 1) := fun T hT => by
    rcases Finset.mem_filter.mp hT with ⟨hT2, hle⟩
    rcases (Φ.mem_twoTrees_iff 𝒟 c T).mp hT2 with ⟨_, _, hT_tree⟩
    exact Finset.mem_Icc.mpr ⟨hT_tree.nonempty.card_pos, hle⟩
  have hstep1 : |truncMargEst Φ 𝒟 c (M + 1)| ≤ ∑ T ∈ ℱ_le, β ^ T.card := by
    have heq : truncMargEst Φ 𝒟 c (M + 1) = twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst := by
      rw [truncMargEst_succ]; rfl
    rw [heq]
    exact abs_twoTreeExpansionFnSub_le_sum_pow Φ h (Finset.filter_subset _ _) xEst hxEst_b
  have hstep2 := sum_twoTrees_sub_pow_le Φ h.depDeg_le (Finset.filter_subset _ _) le_rfl hmaps hβ_nn
  have hstep3 : ∑ t ∈ Finset.Icc 1 (M + 1), (Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) * β ≤
      ∑ t ∈ Finset.Icc 1 (M + 1), (0.32 : ℝ) ^ (t - 1) * β :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_of_lt heD2β) _) hβ_nn
  have hgeom := sum_Icc_geom_le (r := (0.32 : ℝ)) (β := β) (a := 1) (b := M + 1)
    (by norm_num) (by norm_num) hβ_nn le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hgeom
  calc |truncMargEst Φ 𝒟 c (M + 1)|
      ≤ β / (1 - 0.32) := ((hstep1.trans hstep2).trans hstep3).trans hgeom
    _ ≤ (1.22 : ℝ) * p / (1 - 0.32) := div_le_div_of_nonneg_right hβ_le (by norm_num)
    _ ≤ 2 * p := by rw [div_le_iff₀ (by norm_num)]; linarith [h.p_nonneg]

/-- Tail bound for omitted $2$-trees `|T| ≥ M + 2` in **Lemma 4.3**:
`|twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue| ≤ 1.6 * (0.9)^{M + 1}`. -/
private lemma truncMargEst_tail_bound [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒟 p D)
    {c : C} (M : ℕ) :
    let ℱ_gt := (Φ.twoTrees 𝒟 c).filter (fun T => ¬T.card ≤ M + 1)
    let yTrue : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ :=
      fun T i => Φ.marginalViolProb (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
        ((nonFreeList Φ 𝒟 c T)[i.1]'i.2)
    |twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue| ≤ (1.6 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
  intro ℱ_gt yTrue
  set α : ℝ := (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2
  set β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
  obtain ⟨_, heD2β, hαβ, _, _⟩ := lemma9_constants h.p_nonneg h.one_le_D h.lll
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr (two_mul_p_lt_one h.p_nonneg h.one_le_D h.lll)
  have hβ_nn : 0 ≤ β := by have := h.p_nonneg; positivity
  have hyTrue_b : ∀ T ∈ ℱ_gt, ∀ i, -2 * p ≤ yTrue T i ∧ yTrue T i ≤ 2 * p := fun T _ i => by
    obtain ⟨hsub, hmem⟩ := nonFreePrefix_subset_and_mem Φ 𝒟 T c i
    have hb := Φ.marginalViolProb_bounds (h.mono hsub) hmem
    exact ⟨by linarith [h.p_nonneg], by linarith [h.p_nonneg]⟩
  have h1 := abs_twoTreeExpansionFnSub_le_sum_pow Φ h (Finset.filter_subset _ _) yTrue hyTrue_b
  let Nmax := max (M + 2) 𝒟.card
  have hmaps : ∀ T ∈ ℱ_gt, T.card ∈ Finset.Icc (M + 2) Nmax := fun T hT => by
    rcases Finset.mem_filter.mp hT with ⟨hT2, hgt⟩
    have hTsub : T ⊆ 𝒟 := ((Φ.mem_twoTrees_iff 𝒟 c T).mp hT2).1
    exact Finset.mem_Icc.mpr ⟨by omega, (Finset.card_le_card hTsub).trans (le_max_right _ _)⟩
  have h2 := sum_twoTrees_sub_pow_le Φ h.depDeg_le (Finset.filter_subset _ _) (by omega) hmaps hβ_nn
  have h3 : ∑ t ∈ Finset.Icc (M + 2) Nmax, (Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) * β ≤
      ∑ t ∈ Finset.Icc (M + 2) Nmax, (0.4 : ℝ) ^ (t - 1) * β :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hβ_nn
  have h4 := sum_Icc_geom_le (r := (0.4 : ℝ)) (β := β) (a := M + 2) (b := Nmax)
    (by norm_num) (by norm_num) hβ_nn (by omega)
  have hβ_lt : β ≤ 0.1 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h.one_le_D
    have hα_ge : (8.4 : ℝ) ≤ α := by dsimp only [α]; nlinarith
    nlinarith
  have htail_le : (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) ≤ (1.6 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
    have hpow_le : (0.4 : ℝ) ^ (M + 1) ≤ (0.9 : ℝ) ^ (M + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hnum : (0.4 : ℝ) ^ (M + 1) * β ≤ (0.9 : ℝ) ^ (M + 1) * 0.1 :=
      mul_le_mul hpow_le hβ_lt hβ_nn (by positivity)
    have hdiv : (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) ≤ (0.9 : ℝ) ^ (M + 1) * 0.1 / (1 - 0.4) :=
      div_le_div_of_nonneg_right hnum (by norm_num)
    have hfin : (0.9 : ℝ) ^ (M + 1) * 0.1 / (1 - 0.4) ≤ (1.6 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
      rw [div_le_iff₀ (by norm_num)]
      have : (0 : ℝ) ≤ (0.9 : ℝ) ^ (M + 1) := by positivity
      linarith
    exact hdiv.trans hfin
  exact (((h1.trans h2).trans h3).trans h4).trans htail_le

omit [∀ v, DecidableEq (Q v)] in
/-- Per-size fiber bound in the propagated-error step of **Lemma 4.3**: for each `t ≥ 1`,
`α * ∑_{|T| = t} (1.2 β)^t * maxAbsDiff (xEst T) (yTrue T) ≤ 0.3 * 0.4^{t-1} * (4 * 0.9^{M+1-t})`.
-/
private lemma truncMargEst_prop_fiber_le [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒟 p D)
    {c : C} {M t : ℕ} (ht1 : 1 ≤ t) {ℱ : Finset (Finset C)} (hℱ : ℱ ⊆ Φ.twoTrees 𝒟 c)
    (xEst yTrue : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ)
    (hdiff : ∀ T ∈ ℱ, ∀ i, |xEst T i - yTrue T i| ≤ 4 * (0.9 : ℝ) ^ (M + 1 - T.card)) :
    ((2.1 : ℝ) * ((D : ℝ) + 1) ^ 2) *
      ∑ T ∈ ℱ.filter (fun T => T.card = t),
        ((1.2 : ℝ) * (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹)) ^ T.card *
          maxAbsDiff (xEst T) (yTrue T) ≤
    (0.3 : ℝ) * ((0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by
  set α : ℝ := (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2
  set β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
  obtain ⟨_, _, _, h12eD2β, h12αβ⟩ := lemma9_constants h.p_nonneg h.one_le_D h.lll
  have h1_2p_pos : 0 < 1 - 2 * p := sub_pos.mpr (two_mul_p_lt_one h.p_nonneg h.one_le_D h.lll)
  have hβ_nn : 0 ≤ β := by have := h.p_nonneg; positivity
  have hfib_sub : ℱ.filter (fun T => T.card = t) ⊆ (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) :=
    fun T hT => Finset.mem_filter.mpr
      ⟨hℱ (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
  have hpow : ((1.2 : ℝ) * β) ^ t = ((1.2 : ℝ) * β) * ((1.2 : ℝ) * β) ^ (t - 1) := by
    cases t with
    | zero => omega
    | succ k => exact pow_succ' ((1.2 : ℝ) * β) k
  have hstep1 :
      ∑ T ∈ ℱ.filter (fun T => T.card = t),
        ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T) ≤
      (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) *
        (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by
    calc ∑ T ∈ ℱ.filter (fun T => T.card = t),
          ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T)
        ≤ ∑ _T ∈ ℱ.filter (fun T => T.card = t),
            ((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rcases Finset.mem_filter.mp hT with ⟨hTle, hcard⟩
          rw [hcard]
          exact mul_le_mul_of_nonneg_left
            (hcard ▸ maxAbsDiff_le_of_forall (by positivity) (hdiff T hTle)) (by positivity)
      _ = ((ℱ.filter (fun T => T.card = t)).card : ℝ) *
            (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) *
            (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t))) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card hfib_sub)) (by positivity)
  calc α * ∑ T ∈ ℱ.filter (fun T => T.card = t),
        ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T)
      ≤ α * ((((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) *
          (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t)))) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ α * ((Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) *
          (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t)))) := by
        gcongr; exact card_twoTrees_size_le_exp Φ h.depDeg_le c ht1
    _ = ((1.2 : ℝ) * α * β) * ((1.2 : ℝ) * Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) *
          (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
        rw [hpow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ (0.3 : ℝ) * (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_of_lt h12αβ) (pow_le_pow_left₀ (by positivity) (le_of_lt h12eD2β) _)
            (by positivity) (by norm_num)) (by positivity)
    _ = (0.3 : ℝ) * ((0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by ring

/-- Propagated-error bound on retained $2$-trees `|T| ≤ M + 1` in **Lemma 4.3** via
**Lemma 3.6, Part 2** (`twoTree_correlation_decay_sub`, using **Claim 3.7**). -/
private lemma truncMargEst_prop_bound [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒟 p D)
    {c : C} (M : ℕ)
    (xEst yTrue : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ)
    (hxEst_b : ∀ T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1),
      ∀ i, -2 * p ≤ xEst T i ∧ xEst T i ≤ 2 * p)
    (hyTrue_b : ∀ T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1),
      ∀ i, -2 * p ≤ yTrue T i ∧ yTrue T i ≤ 2 * p)
    (hdiff : ∀ T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1),
      ∀ i, |xEst T i - yTrue T i| ≤ 4 * (0.9 : ℝ) ^ (M + 1 - T.card)) :
    |twoTreeExpansionFnSub Φ 𝒟 c ((Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)) xEst -
      twoTreeExpansionFnSub Φ 𝒟 c ((Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)) yTrue| ≤
    (2.4 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
  set ℱ_le := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
  have hdec := twoTree_correlation_decay_sub Φ h (Finset.filter_subset _ _) xEst yTrue
    hxEst_b hyTrue_b
  have hmaps : ∀ T ∈ ℱ_le, T.card ∈ Finset.Icc 1 (M + 1) := fun T hT => by
    rcases Finset.mem_filter.mp hT with ⟨hT2, hle⟩
    rcases (Φ.mem_twoTrees_iff 𝒟 c T).mp hT2 with ⟨_, _, hT_tree⟩
    exact Finset.mem_Icc.mpr ⟨hT_tree.nonempty.card_pos, hle⟩
  have hsum_le :
      ((2.1 : ℝ) * ((D : ℝ) + 1) ^ 2) *
        ∑ T ∈ ℱ_le, ((1.2 : ℝ) * (p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹)) ^ T.card *
          maxAbsDiff (xEst T) (yTrue T) ≤
      (0.3 : ℝ) * ∑ t ∈ Finset.Icc 1 (M + 1),
        (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht =>
      truncMargEst_prop_fiber_le Φ h (Finset.mem_Icc.mp ht).1 (Finset.filter_subset _ _)
        xEst yTrue hdiff
  exact (hdec.trans hsum_le).trans (sum_Icc_conv_04_09_le M)

/-- **Lemma 4.3 (`lem:ratio-2-tree-correctness`)**:
for any CSP formula satisfying **Condition 1.1** (`cond:sym-counting-LLL`), every `c₀ ∈ 𝒞`, and
truncation budget `L ≥ 0`, `-2p ≤ r̂^{(L)}_{𝒞, c₀} ≤ 2p` and
`|r̂^{(L)}_{𝒞, c₀} - r_{𝒞, c₀}| ≤ 4 * (0.9)^L`. -/
theorem truncMargEst_correctness [∀ v, Nonempty (Q v)] [Finite C] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    (L : ℕ) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c ∈ 𝒟,
      (-2 * p ≤ truncMargEst Φ 𝒟 c L ∧ truncMargEst Φ 𝒟 c L ≤ 2 * p) ∧
      |truncMargEst Φ 𝒟 c L - Φ.marginalViolProb 𝒟 c| ≤ 4 * (0.9 : ℝ) ^ L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro 𝒟 hDsub c hc
    have hp0 : 0 ≤ p := h.p_nonneg
    have hDlll : Φ.SatisfiesCountingLLL 𝒟 p D := h.mono hDsub
    have hrb := Φ.marginalViolProb_bounds hDlll hc
    cases L with
    | zero =>
      rw [truncMargEst_zero]
      have h2p : 2 * p < 1 := two_mul_p_lt_one hp0 h.one_le_D h.lll
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [zero_sub, abs_neg, abs_of_nonneg hrb.1, pow_zero, mul_one]
      linarith
    | succ M =>
      set ℱ_le := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
      set ℱ_gt := (Φ.twoTrees 𝒟 c).filter (fun T => ¬T.card ≤ M + 1)
      let xEst : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ :=
        fun T i => truncMargEst Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
          ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card)
      let yTrue : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ :=
        fun T i => Φ.marginalViolProb (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
          ((nonFreeList Φ 𝒟 c T)[i.1]'i.2)
      have hih_le : ∀ T ∈ ℱ_le, ∀ i : Fin (nonFreeList Φ 𝒟 c T).length,
          (-2 * p ≤ xEst T i ∧ xEst T i ≤ 2 * p) ∧
          |xEst T i - yTrue T i| ≤ 4 * (0.9 : ℝ) ^ (M + 1 - T.card) := fun T hT i => by
        rcases (Φ.mem_twoTrees_iff 𝒟 c T).mp (Finset.mem_filter.mp hT).1 with ⟨_, _, hT_tree⟩
        have hTpos : 1 ≤ T.card := hT_tree.nonempty.card_pos
        obtain ⟨hsub, hmem⟩ := nonFreePrefix_subset_and_mem Φ 𝒟 T c i
        exact ih (M + 1 - T.card) (by omega) _ (hsub.trans hDsub) _ hmem
      have hyTrue_b : ∀ T ∈ ℱ_le, ∀ i, -2 * p ≤ yTrue T i ∧ yTrue T i ≤ 2 * p := fun T _ i => by
        obtain ⟨hsub, hmem⟩ := nonFreePrefix_subset_and_mem Φ 𝒟 T c i
        have hb := Φ.marginalViolProb_bounds (hDlll.mono hsub) hmem
        exact ⟨by linarith, by linarith⟩
      have habs_est : |truncMargEst Φ 𝒟 c (M + 1)| ≤ 2 * p :=
        truncMargEst_succ_abs_le Φ hDlll M (fun T hT i => (hih_le T hT i).1)
      have herr : |truncMargEst Φ 𝒟 c (M + 1) - Φ.marginalViolProb 𝒟 c| ≤
          4 * (0.9 : ℝ) ^ (M + 1) := by
        have htrue : Φ.marginalViolProb 𝒟 c =
            twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue + twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue := by
          rw [twoTree_expansion_recursion Φ hc
            (fun ℰ hℰ => Φ.partitionFun_pos_of_countingLLL (hDlll.mono hℰ))]
          unfold twoTreeExpansionFnSub
          rw [← Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒟 c) (fun T => T.card ≤ M + 1)]
        have hest_eq : truncMargEst Φ 𝒟 c (M + 1) = twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst := by
          rw [truncMargEst_succ]; rfl
        rw [hest_eq, htrue, show twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst -
            (twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue + twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue) =
            (twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst - twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue) -
            twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue by ring]
        have htri := abs_sub
          (twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst - twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue)
          (twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue)
        have hprop := truncMargEst_prop_bound Φ hDlll M xEst yTrue
          (fun T hT i => (hih_le T hT i).1) hyTrue_b (fun T hT i => (hih_le T hT i).2)
        have htail := truncMargEst_tail_bound Φ hDlll (c := c) M
        linarith
      have habs' := abs_le.mp habs_est
      exact ⟨⟨by linarith [habs'.1], habs'.2⟩, herr⟩

end TruncatedEstimator

end Papers.arxiv_2608_08616
