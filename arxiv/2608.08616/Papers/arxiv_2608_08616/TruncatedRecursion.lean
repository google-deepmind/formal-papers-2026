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

This module formalizes the boundary free-constraint reduction (Lemma 8 and the cut equation
Eq. (23)) and the truncated 2-tree marginal estimator (Eq. (21) and Lemma 9) from
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Boundary free constraints (`freeOne`) and Lemma 8 (`lem:free-1-probability`)**:
   cardinality bound `|free^(1)(T)| ≤ (D - 1)|T| + 1`, the cut equation Eq. (23)
   `free(T) \ free^(1)(T) = 𝒞 \ Γ^{≤2}_𝒞(T)`, and exact conditional probability reduction
   `ℙ[⋀_{c ∈ T} ¬c | free(T)] = ℙ[⋀_{c ∈ T} ¬c | free^(1)(T)]`.
2. **Truncated 2-tree marginal estimator** `truncMargEst` ($\hat r^{(L)}_{\mathcal{C},c_0}$,
   Eq. (21)) and **Lemma 9** (`lem:ratio-2-tree-correctness`): simultaneous induction showing
   $-2p \le \hat r^{(L)}_{\mathcal{C},c_0} \le 2p$ and
   $|\hat r^{(L)}_{\mathcal{C},c_0} - r_{\mathcal{C},c_0}| \le 4 \cdot (0.9)^L$.
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Boundary Free Constraints, Cut Equation (Eq. 23), and Lemma 8 -/

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

section FreeOne

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Distance-1 free constraints `free^(1)(T) = {c ∈ free(T) : dist_{G(𝒞)}(c, T) = 1}`
(Lemma 8). -/
@[expose] def freeOne (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : Finset C :=
  (freeConstraints Φ 𝒞 c₀ T).filter (fun c => ∃ u ∈ T, (Φ.depGraph 𝒞).Adj c u)

/-- **Cut Equation (Eq. 23)**: `free(T) \ free^(1)(T) = 𝒞 \ Γ^{≤2}_𝒞(T)` for `T ∈ 𝔗_{𝒞, c₀}`. -/
theorem freeConstraints_sdiff_freeOne (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    freeConstraints Φ 𝒞 c₀ T \ freeOne Φ 𝒞 c₀ T = 𝒞 \ Φ.inclNbrTwo 𝒞 T := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  ext c
  simp only [Finset.mem_sdiff, freeOne, Finset.mem_filter, freeConstraints, Finset.mem_union,
    CSPFormula.inclNbrTwo]
  constructor
  · rintro ⟨⟨hcC, hnotTR⟩, hnotAdj⟩
    refine ⟨hcC, ?_⟩
    rintro ⟨_, hcT | ⟨u, huT, hsq⟩⟩
    · exact hnotTR (Or.inl hcT)
    · have hno1 : ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj c w := by
        intro w hw hadj
        exact hnotAdj ⟨⟨hcC, hnotTR⟩, w, hw, hadj⟩
      have hcand : c ∈ distTwoCandidates Φ 𝒞 T (canonicalRejected Φ 𝒞 c₀ T) := by
        rw [mem_distTwoCandidates_iff]
        exact ⟨hcC, fun hR => hnotTR (Or.inr hR), fun hTmem => hnotTR (Or.inl hTmem),
          hno1, u, huT, hsq⟩
      have hemp : distTwoCandidates Φ 𝒞 T (canonicalRejected Φ 𝒞 c₀ T) = ∅ := by
        have := hspec.2.2.2.2.2.2.2.1; simpa [hfix] using this
      rw [hemp] at hcand
      exact Finset.notMem_empty c hcand
  · rintro ⟨hcC, hnotNbr2⟩
    have hc_notT : c ∉ T := fun h => hnotNbr2 ⟨hcC, Or.inl h⟩
    have hc_noSq : ∀ u ∈ T, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c u :=
      fun u hu hsq => hnotNbr2 ⟨hcC, Or.inr ⟨u, hu, hsq⟩⟩
    have hc_notR : c ∉ canonicalRejected Φ 𝒞 c₀ T := by
      intro hR
      rcases hspec.2.2.2.2.2.2.2.2.1 c hR with ⟨u, hu, hsq⟩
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
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [CSPFormula.vblSet, Finset.mem_biUnion] at hv1 hv2
  rcases hv1 with ⟨b, hb, hvb⟩
  rcases hv2 with ⟨c, hc, hvc⟩
  rw [Finset.mem_sdiff] at hc
  have hcC : c ∈ 𝒞 := hc.1
  have hnot2 : c ∉ Φ.inclNbrTwo 𝒞 T := hc.2
  rw [Finset.mem_union] at hb
  rcases hb with hbT | hbF1
  · by_cases hcb : c = b
    · exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inl (hcb ▸ hbT)⟩)
    · have hadj : (Φ.depGraph 𝒞).Adj c b :=
        ⟨hcC, hT'.1 hbT, hcb, ⟨v, Finset.mem_inter.mpr ⟨hvc, hvb⟩⟩⟩
      exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inr ⟨b, hbT, ⟨hcb, Or.inl hadj⟩⟩⟩)
  · rw [freeOne, Finset.mem_filter] at hbF1
    rcases hbF1.2 with ⟨u, huT, hbu⟩
    have hbC : b ∈ 𝒞 := Finset.sdiff_subset hbF1.1
    by_cases hcu : c = u
    · exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inl (hcu ▸ huT)⟩)
    · by_cases hcb : c = b
      · exact hnot2 (Finset.mem_filter.mpr ⟨hcC, Or.inr ⟨u, huT, ⟨hcu, Or.inl (hcb ▸ hbu)⟩⟩⟩)
      · have hcb_adj : (Φ.depGraph 𝒞).Adj c b :=
          ⟨hcC, hbC, hcb, ⟨v, Finset.mem_inter.mpr ⟨hvc, hvb⟩⟩⟩
        exact hnot2 (Finset.mem_filter.mpr
          ⟨hcC, Or.inr ⟨u, huT, ⟨hcu, Or.inr ⟨b, hcb_adj, hbu⟩⟩⟩⟩)

/-- **Lemma 8, Part 2 (`lem:free-1-probability`)**:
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
  have hGne : (Φ.solSet (𝒞 \ Φ.inclNbrTwo 𝒞 T)).Nonempty :=
    Finset.card_pos.mp hpos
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
/-- Adding one vertex `b` connecting `d ≥ 1` vertices of `T` reduces the number of connected
components of `commonNbrGraph` by at most `d - 1`. -/
private lemma card_connectedComponent_insert_step (Φ : CSPFormula V Q C) (𝒞 T S : Finset C)
    (b : C) (hb_nbr : (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).Nonempty) :
    Nat.card (commonNbrGraph Φ 𝒞 T S).ConnectedComponent ≤
      Nat.card (commonNbrGraph Φ 𝒞 T (insert b S)).ConnectedComponent +
        ((T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card - 1) := by
  classical
  let H₁ := commonNbrGraph Φ 𝒞 T S
  let H₂ := commonNbrGraph Φ 𝒞 T (insert b S)
  let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₂.ConnectedComponent := Fintype.ofFinite _
  change Nat.card H₁.ConnectedComponent ≤ Nat.card H₂.ConnectedComponent + _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : H₁ ≤ H₂ := fun u v ⟨hne, x, hx, h1, h2⟩ =>
    ⟨hne, x, Finset.mem_insert_of_mem hx, h1, h2⟩
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  let N_b : Finset {u : C // u ∈ T} :=
    Finset.univ.filter (fun u => (Φ.depGraph 𝒞).Adj b u.1)
  have hNb_card : N_b.card = (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨u.2, hu.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu; rw [Finset.mem_filter] at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  rcases hb_nbr with ⟨u₀, hu₀⟩
  rw [Finset.mem_filter] at hu₀
  let r₀ : {u : C // u ∈ T} := ⟨u₀, hu₀.1⟩
  let target : H₂.ConnectedComponent := H₂.connectedComponentMk r₀
  have hmerge : ∀ c₁ c₁' : H₁.ConnectedComponent, f c₁ = f c₁' → c₁ ≠ c₁' →
      ∃ u ∈ N_b, c₁ = H₁.connectedComponentMk u := by
    intro c₁ c₁' hfeq hne
    obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quot.exists_rep c₁'
    have hreach : H₂.Reachable x y := SimpleGraph.ConnectedComponent.exact hfeq
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {a z : {u : C // u ∈ T}} (p : H₂.Walk a z),
        ¬H₁.Reachable a z → ∃ u ∈ N_b, H₁.Reachable a u := by
      intro a z p
      induction p with
      | nil => intro hn; exact absurd (SimpleGraph.Reachable.refl _) hn
      | @cons a m z ham p' ih =>
        intro hn
        by_cases h1 : H₁.Adj a m
        · have hn' : ¬H₁.Reachable m z := fun hr => hn (h1.reachable.trans hr)
          rcases ih hn' with ⟨u, hu, hmu⟩
          exact ⟨u, hu, h1.reachable.trans hmu⟩
        · rcases ham with ⟨hne_am, b', hb', hba, hbm⟩
          rcases Finset.mem_insert.mp hb' with rfl | hbS
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, SimpleGraph.Reachable.refl a⟩
          · exact absurd ⟨hne_am, b', hbS, hba, hbm⟩ h1
    have hnot : ¬H₁.Reachable x y := fun hr => hne (SimpleGraph.ConnectedComponent.sound hr)
    rcases hwalk w hnot with ⟨u, hu, hxu⟩
    exact ⟨u, hu, SimpleGraph.ConnectedComponent.sound hxu⟩
  let ImgNb : Finset H₁.ConnectedComponent := N_b.image H₁.connectedComponentMk
  have hImg_to_target : ∀ c ∈ ImgNb, f c = target := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    change H₂.connectedComponentMk u = H₂.connectedComponentMk r₀
    by_cases heq : u = r₀
    · rw [heq]
    · exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ⟨heq, b, Finset.mem_insert_self b S, hu.2, hu₀.2⟩)
  have hinj_off : Set.InjOn f (Finset.univ \ ImgNb : Finset H₁.ConnectedComponent) := by
    intro c₁ hc₁ c₁' hc₁' hfeq
    by_contra hne
    rcases hmerge c₁ c₁' hfeq hne with ⟨u, hu, rfl⟩
    exact (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_image_of_mem _ hu)
  have hmaps_off : ∀ c ∈ Finset.univ \ ImgNb, f c ∈ Finset.univ.erase target := by
    intro c hc
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hft
    have hr0_mem : H₁.connectedComponentMk r₀ ∈ ImgNb :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀.2⟩)
    have hne : c ≠ H₁.connectedComponentMk r₀ := fun he => (Finset.mem_sdiff.mp hc).2 (he ▸ hr0_mem)
    have hfeq : f c = f (H₁.connectedComponentMk r₀) := hft.trans (hImg_to_target _ hr0_mem).symm
    rcases hmerge c (H₁.connectedComponentMk r₀) hfeq hne with ⟨u, hu, rfl⟩
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_image_of_mem _ hu)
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
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀.2⟩⟩
  omega

/-- **Lemma 8, Part 1 (`lem:free-1-probability`)**:
`|free^(1)(T)| + |T| ≤ D * |T| + 1`, and in particular `|free^(1)(T)| ≤ (D - 1) * |T| + 1`
for `D ≥ 1`. -/
theorem card_freeOne_add_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (freeOne Φ 𝒞 c₀ T).card + T.card ≤ D * T.card + 1 := by
  classical
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  let NT := 𝒞.filter (fun b => b ∉ T ∧ ∃ u ∈ T, (Φ.depGraph 𝒞).Adj b u)
  have hF1_sub : freeOne Φ 𝒞 c₀ T ⊆ NT := by
    intro b hb
    rw [freeOne, Finset.mem_filter, freeConstraints, Finset.mem_sdiff, Finset.mem_union] at hb
    rw [Finset.mem_filter]
    exact ⟨hb.1.1, fun h => hb.1.2 (Or.inl h), hb.2⟩
  -- Step 1: induction over `S ⊆ NT` on `commonNbrGraph`:
  -- `|T| ≤ #cc(H(S)) + ∑_{b ∈ S} (d_T(b) - 1)`.
  have hind : ∀ S : Finset C, S ⊆ NT →
      T.card ≤ Nat.card (commonNbrGraph Φ 𝒞 T S).ConnectedComponent +
        ∑ b ∈ S, ((T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card - 1) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp only [Finset.sum_empty, add_zero]
      let _ : Fintype (commonNbrGraph Φ 𝒞 T ∅).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hcard : Fintype.card (commonNbrGraph Φ 𝒞 T ∅).ConnectedComponent = T.card := by
        have hbot : commonNbrGraph Φ 𝒞 T ∅ = ⊥ := by
          ext u v; simp [commonNbrGraph]
        have hinj : Function.Bijective (commonNbrGraph Φ 𝒞 T ∅).connectedComponentMk := by
          refine ⟨fun u v h => ?_, fun c => Quot.exists_rep c⟩
          have hr := SimpleGraph.ConnectedComponent.exact h
          rw [hbot] at hr
          obtain ⟨w⟩ := hr
          cases w with
          | nil => rfl
          | cons hadj _ => exact absurd hadj (by simp)
        rw [← Fintype.card_of_bijective hinj, Fintype.card_coe]
      omega
    | @insert b s hbs ih =>
      intro hsub
      have hb_NT : b ∈ NT := hsub (Finset.mem_insert_self b s)
      have hb_nbr : (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).Nonempty := by
        rcases (Finset.mem_filter.mp hb_NT).2.2 with ⟨u, hu, hadj⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
      have hs_sub : s ⊆ NT := Finset.Subset.trans (Finset.subset_insert b s) hsub
      have h1 := ih hs_sub
      have h2 := card_connectedComponent_insert_step Φ 𝒞 T s b hb_nbr
      rw [Finset.sum_insert hbs]
      omega
  -- Step 2: `commonNbrGraph Φ 𝒞 T NT` is connected, so it has exactly 1 connected component!
  have hNT_conn : (commonNbrGraph Φ 𝒞 T NT).Connected := by
    have : Nonempty {u : C // u ∈ T} := ⟨⟨c₀, hT'.2.1⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := hT'.2.2.2.2 ⟨a.1, Finset.mem_coe.mpr a.2⟩ ⟨b.1, Finset.mem_coe.mpr b.2⟩
    let f : (sqGraph (Φ.depGraph 𝒞)).induce (T : Set C) →g commonNbrGraph Φ 𝒞 T NT :=
      { toFun := fun z => ⟨z.1, Finset.mem_coe.mp z.2⟩
        map_rel' := by
          intro x y hxy
          refine ⟨fun he => hxy.1 (congrArg Subtype.val he), ?_⟩
          rcases hxy.2 with hadj | ⟨w₀, hw1, hw2⟩
          · exact absurd hadj (hT'.2.2.2.1 x.1 x.2 y.1 y.2)
          · have hw0_notT : w₀ ∉ T := fun h => hT'.2.2.2.1 x.1 x.2 w₀ h hw1
            have hw0_NT : w₀ ∈ NT :=
              Finset.mem_filter.mpr ⟨hw1.2.1, hw0_notT, x.1, x.2, hw1.symm⟩
            exact ⟨w₀, hw0_NT, hw1.symm, hw2⟩ }
    exact ⟨w.map f⟩
  have hcc1 : Nat.card (commonNbrGraph Φ 𝒞 T NT).ConnectedComponent = 1 := by
    let _ : Fintype (commonNbrGraph Φ 𝒞 T NT).ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_one_iff.mpr
      ⟨(commonNbrGraph Φ 𝒞 T NT).connectedComponentMk ⟨c₀, hT'.2.1⟩, fun b => by
        obtain ⟨v, rfl⟩ := Quot.exists_rep b
        exact SimpleGraph.ConnectedComponent.sound (hNT_conn v ⟨c₀, hT'.2.1⟩)⟩
  have hcomp := hind NT Finset.Subset.rfl
  rw [hcc1] at hcomp
  -- Step 3: `∑_{b ∈ NT} d_T(b) = ∑_{b ∈ NT} (d_T(b) - 1) + |NT|` and `≤ D * |T|`.
  have hsum_split :
      (∑ b ∈ NT, ((T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card - 1)) + NT.card =
      ∑ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card := by
    have h1 : NT.card = ∑ _b ∈ NT, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rcases (Finset.mem_filter.mp hb).2.2 with ⟨u, hu, hadj⟩
    have hpos : 1 ≤ (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
    omega
  have hdouble :
      ∑ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card ≤ D * T.card := by
    calc ∑ b ∈ NT, (T.filter (fun u => (Φ.depGraph 𝒞).Adj b u)).card
        = ∑ b ∈ NT, ∑ u ∈ T, (if (Φ.depGraph 𝒞).Adj b u then 1 else 0) := by
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
      _ = ∑ u ∈ T, ∑ b ∈ NT, (if (Φ.depGraph 𝒞).Adj b u then 1 else 0) := Finset.sum_comm
      _ = ∑ u ∈ T, (NT.filter (fun b => (Φ.depGraph 𝒞).Adj b u)).card := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ ≤ ∑ u ∈ T, Φ.depDeg 𝒞 u := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun b hb => ?_
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨(Finset.mem_filter.mp hb.1).1, hb.2.symm⟩
      _ ≤ ∑ _u ∈ T, D := Finset.sum_le_sum fun u hu => hD u (hT'.1 hu)
      _ = T.card * D := by simp
      _ = D * T.card := Nat.mul_comm _ _
  have hF1_le : (freeOne Φ 𝒞 c₀ T).card ≤ NT.card := Finset.card_le_card hF1_sub
  omega

theorem card_freeOne_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD1 : 1 ≤ D) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (freeOne Φ 𝒞 c₀ T).card ≤ (D - 1) * T.card + 1 := by
  have h := card_freeOne_add_le Φ hD hT
  have hmul : (D - 1) * T.card + T.card = D * T.card := by
    cases D with
    | zero => omega
    | succ d => simp [Nat.succ_mul]
  omega

end FreeOne

/-! ### 2. Truncated Marginal Estimator and Accuracy (Eq. 21 & Lemma 9) -/

section TruncatedEstimator

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [DecidableEq C] [LinearOrder C]

/-- Truncated deterministic marginal estimator `r̂^{(L)}_{𝒞, c₀}` (Eq. 21). -/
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

lemma truncMargEst_zero (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    truncMargEst Φ 𝒞 c₀ 0 = 0 := by
  rw [truncMargEst]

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
  have hT2 := (Finset.mem_filter.mp hT).1
  have hpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT2).2.2.1.card_pos
  simp only [hpos, ↓reduceIte]

/-- Numerical constants from the proof of Lemma 9 (`main.tex:1626-1634`):
under `4 e p (D+1)^2 ≤ 1` and `1 ≤ D`, with `α = 2.1 (D+1)^2` and `β = p (1 - 2p)^{-(D+1)^2}`,
we have `β ≤ 1.22 p`, `e D^2 β < 0.32`, and `α β < 0.25`. -/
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
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDsq : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hpG : p * ((D : ℝ) + 1) ^ 2 ≤ 1 / (4 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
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
  -- Upper bound `(1 - 2p)^{-(D+1)^2} ≤ exp(2p(D+1)^2 / (1 - 2p)) ≤ exp(0.195) ≤ 1.22`.
  have hinv_le_122 : ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹ ≤ 1.22 := by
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
      have hden : (0.9539 : ℝ) ≤ 1 - 2 * p := by linarith
      have hnum_lt : 1 / (2 * Real.exp 1) ≤ (0.184 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hnum' : (((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p) ≤ 0.184 := hnum.trans hnum_lt
      calc (((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - 2 * p))
          = ((((D + 1) ^ 2 : ℕ) : ℝ) * (2 * p)) / (1 - 2 * p) := by ring
        _ ≤ 0.184 / 0.9539 :=
            div_le_div₀ (by norm_num) hnum' (by norm_num) hden
        _ ≤ 0.195 := by norm_num
    have hexp_195 : Real.exp (0.195 : ℝ) ≤ 1.22 := by
      have hb := Real.exp_bound (x := (0.195 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at hb
      have h1 := (abs_sub_le_iff.mp hb).1
      norm_num at h1 ⊢
      linarith
    exact hpow.trans ((Real.exp_le_exp.mpr hexp_le).trans hexp_195)
  have hβ_le : β ≤ (1.22 : ℝ) * p := by
    calc β = p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹ := rfl
      _ ≤ p * 1.22 := mul_le_mul_of_nonneg_left hinv_le_122 hp0
      _ = (1.22 : ℝ) * p := by ring
  have hβ_nonneg : 0 ≤ β := by positivity
  have hD2_lt : (D : ℝ) ^ 2 < ((D : ℝ) + 1) ^ 2 := by nlinarith
  have heD2β : Real.exp 1 * (D : ℝ) ^ 2 * β < 0.32 := by
    calc Real.exp 1 * (D : ℝ) ^ 2 * β
        ≤ Real.exp 1 * ((D : ℝ) + 1) ^ 2 * ((1.22 : ℝ) * p) := by
          have h1 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := le_of_lt hD2_lt
          gcongr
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

/-- **Lemma 9 (`lem:ratio-2-tree-correctness`)**:
for any CSP formula satisfying Condition 1, every `c₀ ∈ 𝒞` and truncation budget `L ≥ 0`,
`-2p ≤ r̂^{(L)}_{𝒞, c₀} ≤ 2p` and `|r̂^{(L)}_{𝒞, c₀} - r_{𝒞, c₀}| ≤ 4 * (0.9)^L`. -/
theorem truncMargEst_correctness [∀ v, Nonempty (Q v)] [Finite C] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    (L : ℕ) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c ∈ 𝒟,
      (-2 * p ≤ truncMargEst Φ 𝒟 c L ∧ truncMargEst Φ 𝒟 c L ≤ 2 * p) ∧
      |truncMargEst Φ 𝒟 c L - Φ.marginalViolProb 𝒟 c| ≤ 4 * (0.9 : ℝ) ^ L := by
  -- Strong induction on `L`.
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
      set α : ℝ := (2.1 : ℝ) * ((D : ℝ) + 1) ^ 2
      set β : ℝ := p * ((1 - 2 * p) ^ ((D + 1) ^ 2))⁻¹
      obtain ⟨hβ_le, heD2β, hαβ, h12eD2β, h12αβ⟩ :=
        lemma9_constants hp0 h.one_le_D h.lll
      have hβ_nonneg : 0 ≤ β := by
        have h2p := two_mul_p_lt_one hp0 h.one_le_D h.lll
        have : 0 < 1 - 2 * p := sub_pos.mpr h2p
        positivity
      -- Helper: every recursive call `(nonFreePrefix Φ 𝒟 c T (i+1), c_i^T)` stays inside `𝒟`.
      have hrec_sub : ∀ T ∈ Φ.twoTrees 𝒟 c, ∀ i : Fin (nonFreeList Φ 𝒟 c T).length,
          nonFreePrefix Φ 𝒟 c T (i.1 + 1) ⊆ 𝒟 ∧
          ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) ∈ nonFreePrefix Φ 𝒟 c T (i.1 + 1) := by
        intro T _ i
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
      let ℱ_le := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
      let ℱ_gt := (Φ.twoTrees 𝒟 c).filter (fun T => ¬T.card ≤ M + 1)
      let xEst : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ :=
        fun T i => truncMargEst Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
          ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card)
      let yTrue : (T : Finset C) → Fin (nonFreeList Φ 𝒟 c T).length → ℝ :=
        fun T i => Φ.marginalViolProb (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
          ((nonFreeList Φ 𝒟 c T)[i.1]'i.2)
      -- Bounds on `xEst` and `yTrue` for retained trees `T ∈ ℱ_le` (by IH on `M + 1 - |T|`).
      have hxEst_b : ∀ T ∈ ℱ_le, ∀ i, -2 * p ≤ xEst T i ∧ xEst T i ≤ 2 * p := by
        intro T hT i
        have hT2 := (Finset.mem_filter.mp hT).1
        have hTpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒟 c T).mp hT2).2.2.1.card_pos
        have hlt : M + 1 - T.card < M + 1 := by omega
        obtain ⟨hsub, hmem⟩ := hrec_sub T hT2 i
        exact (ih _ hlt _ (Finset.Subset.trans hsub hDsub) _ hmem).1
      have hyTrue_b : ∀ T ∈ Φ.twoTrees 𝒟 c, ∀ i, -2 * p ≤ yTrue T i ∧ yTrue T i ≤ 2 * p := by
        intro T hT i
        obtain ⟨hsub, hmem⟩ := hrec_sub T hT i
        have hb := Φ.marginalViolProb_bounds (hDlll.mono hsub) hmem
        exact ⟨by linarith, by linarith⟩
      -- Part A: `|truncMargEst Φ 𝒟 c (M + 1)| ≤ 2 p`.
      have habs_est : |truncMargEst Φ 𝒟 c (M + 1)| ≤ 2 * p := by
        have htri : |∑ T ∈ ℱ_le,
            (-1 : ℝ) ^ (T.card - 1) *
              condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒟 c T)) *
              ∏ i : Fin (nonFreeList Φ 𝒟 c T).length, (1 - xEst T i)⁻¹| ≤
            ∑ T ∈ ℱ_le, β ^ T.card := by
          calc _ ≤ ∑ T ∈ ℱ_le,
                |(-1 : ℝ) ^ (T.card - 1) *
                  condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒟 c T)) *
                  ∏ i : Fin (nonFreeList Φ 𝒟 c T).length, (1 - xEst T i)⁻¹| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ T ∈ ℱ_le, β ^ T.card := by
                refine Finset.sum_le_sum fun T hT => ?_
                have hT2 := (Finset.mem_filter.mp hT).1
                have h2p := two_mul_p_lt_one hp0 h.one_le_D h.lll
                have hprod_nn : 0 ≤ ∏ i : Fin (nonFreeList Φ 𝒟 c T).length, (1 - xEst T i)⁻¹ :=
                  Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [(hxEst_b T hT i).2])
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (condProb_nonneg _ _), abs_of_nonneg hprod_nn]
                exact twoTree_single_bound Φ hDlll hT2 (xEst T) (hxEst_b T hT)
        -- Group `ℱ_le` by tree size `t ∈ Icc 1 (M + 1)`.
        have hgroup : ∑ T ∈ ℱ_le, β ^ T.card ≤
            ∑ t ∈ Finset.Icc 1 (M + 1), (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t := by
          have hmaps : ∀ T ∈ ℱ_le, T.card ∈ Finset.Icc 1 (M + 1) := by
            intro T hT
            rw [Finset.mem_filter] at hT
            rw [Finset.mem_Icc]
            exact ⟨((mem_twoTrees_iff Φ 𝒟 c T).mp hT.1).2.2.1.card_pos, hT.2⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_Icc] at ht
          have hfib_eq : ℱ_le.filter (fun T => T.card = t) =
              (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) := by
            ext T; simp only [ℱ_le, Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ ht.2⟩, h3⟩⟩
          rw [hfib_eq]
          calc ∑ T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t), β ^ T.card
              = ∑ _T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t), β ^ t :=
                Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
            _ = (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) * β ^ t := by
                simp
            _ ≤ (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t :=
                mul_le_mul_of_nonneg_right (card_twoTrees_size_le_exp Φ hDlll.depDeg_le c ht.1)
                  (pow_nonneg hβ_nonneg t)
        have hgeom : ∑ t ∈ Finset.Icc 1 (M + 1), (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t ≤
            β / (1 - 0.32) := by
          have hterm : ∀ t ∈ Finset.Icc 1 (M + 1),
              (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t ≤ (0.32 : ℝ) ^ (t - 1) * β := by
            intro t ht
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            have hpow : β ^ t = β ^ (t - 1) * β := by
              cases t with
              | zero => omega
              | succ k => simp [pow_succ]
            rw [hpow, ← mul_assoc, ← mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (le_of_lt heD2β) _) hβ_nonneg
          calc ∑ t ∈ Finset.Icc 1 (M + 1), (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t
              ≤ ∑ t ∈ Finset.Icc 1 (M + 1), (0.32 : ℝ) ^ (t - 1) * β := Finset.sum_le_sum hterm
            _ = (∑ k ∈ Finset.range (M + 1), (0.32 : ℝ) ^ k) * β := by
                rw [← Finset.sum_mul]
                refine congrArg (· * β) ?_
                refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
                · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
                · intro t₁ h₁ t₂ h₂ heq
                  rw [Finset.mem_Icc] at h₁ h₂; omega
                · intro k hk; rw [Finset.mem_range] at hk
                  exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro t _; rfl
            _ = ((1 - (0.32 : ℝ) ^ (M + 1)) / (1 - 0.32)) * β := by
                rw [geom_sum_eq (by norm_num : (0.32 : ℝ) ≠ 1)]
                ring
            _ ≤ (1 / (1 - 0.32)) * β := by
                have hnn : (0 : ℝ) ≤ (0.32 : ℝ) ^ (M + 1) := by positivity
                have : (1 - (0.32 : ℝ) ^ (M + 1)) / (1 - 0.32) ≤ 1 / (1 - 0.32) :=
                  div_le_div_of_nonneg_right (by linarith) (by norm_num)
                exact mul_le_mul_of_nonneg_right this hβ_nonneg
            _ = β / (1 - 0.32) := by ring
        calc |truncMargEst Φ 𝒟 c (M + 1)|
            = |∑ T ∈ ℱ_le,
                (-1 : ℝ) ^ (T.card - 1) *
                  condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒟 c T)) *
                  ∏ i : Fin (nonFreeList Φ 𝒟 c T).length, (1 - xEst T i)⁻¹| := by
                rw [truncMargEst_succ]
          _ ≤ ∑ T ∈ ℱ_le, β ^ T.card := htri
          _ ≤ β / (1 - 0.32) := hgroup.trans hgeom
          _ ≤ (1.22 : ℝ) * p / (1 - 0.32) := div_le_div_of_nonneg_right hβ_le (by norm_num)
          _ ≤ 2 * p := by rw [div_le_iff₀ (by norm_num)]; linarith
      -- Part B: `|truncMargEst Φ 𝒟 c (M + 1) - r_{𝒟, c}| ≤ 4 * (0.9)^(M + 1)`.
      have herr : |truncMargEst Φ 𝒟 c (M + 1) - Φ.marginalViolProb 𝒟 c| ≤
          4 * (0.9 : ℝ) ^ (M + 1) := by
        have htrue : Φ.marginalViolProb 𝒟 c =
            twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue + twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue := by
          have hexp := twoTree_expansion_recursion Φ hc
            (fun ℰ hℰ => Φ.partitionFun_pos_of_countingLLL (hDlll.mono hℰ))
          rw [hexp]
          unfold twoTreeExpansionFnSub
          rw [← Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒟 c) (fun T => T.card ≤ M + 1)]
        have hest_eq : truncMargEst Φ 𝒟 c (M + 1) = twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst := by
          rw [truncMargEst_succ]; rfl
        rw [hest_eq, htrue]
        have hsplit : twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst -
            (twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue + twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue) =
            (twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst - twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue) -
            twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue := by ring
        rw [hsplit]
        have htri :
            |twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst - twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue -
              twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue| ≤
            |twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst - twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue| +
            |twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue| := abs_sub _ _
        -- Tail bound for omitted trees `ℱ_gt` (`|T| ≥ M + 2`):
        have htail : |twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue| ≤
            (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) := by
          have h1 : |twoTreeExpansionFnSub Φ 𝒟 c ℱ_gt yTrue| ≤ ∑ T ∈ ℱ_gt, β ^ T.card := by
            unfold twoTreeExpansionFnSub
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
            have hT2 := (Finset.mem_filter.mp hT).1
            have h2p := two_mul_p_lt_one hp0 h.one_le_D h.lll
            have hprod_nn : 0 ≤ ∏ i : Fin (nonFreeList Φ 𝒟 c T).length, (1 - yTrue T i)⁻¹ :=
              Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [(hyTrue_b T hT2 i).2])
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (condProb_nonneg _ _), abs_of_nonneg hprod_nn]
            exact twoTree_single_bound Φ hDlll hT2 (yTrue T) (hyTrue_b T hT2)
          -- Bound over sizes `t ∈ Icc (M + 2) (max (M + 2) 𝒟.card)`.
          let Nmax := max (M + 2) 𝒟.card
          have hmaps : ∀ T ∈ ℱ_gt, T.card ∈ Finset.Icc (M + 2) Nmax := by
            intro T hT
            rw [Finset.mem_filter] at hT
            rw [Finset.mem_Icc]
            have hTsub : T ⊆ 𝒟 := ((mem_twoTrees_iff Φ 𝒟 c T).mp hT.1).1
            exact ⟨by omega, (Finset.card_le_card hTsub).trans (le_max_right _ _)⟩
          have h2 : ∑ T ∈ ℱ_gt, β ^ T.card ≤
              ∑ t ∈ Finset.Icc (M + 2) Nmax, (0.4 : ℝ) ^ (t - 1) * β := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_le_sum fun t ht => ?_
            rw [Finset.mem_Icc] at ht
            have hfib_sub : ℱ_gt.filter (fun T => T.card = t) ⊆
                (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) := by
              intro T hT; rw [Finset.mem_filter] at hT ⊢
              exact ⟨(Finset.mem_filter.mp hT.1).1, hT.2⟩
            have hpow : β ^ t = β ^ (t - 1) * β := by
              cases t with
              | zero => omega
              | succ k => simp [pow_succ]
            calc ∑ T ∈ ℱ_gt.filter (fun T => T.card = t), β ^ T.card
                = ∑ _T ∈ ℱ_gt.filter (fun T => T.card = t), β ^ t :=
                  Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
              _ = ((ℱ_gt.filter (fun T => T.card = t)).card : ℝ) * β ^ t := by simp
              _ ≤ (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) * β ^ t :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hfib_sub))
                    (pow_nonneg hβ_nonneg t)
              _ ≤ (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) * β ^ t :=
                  mul_le_mul_of_nonneg_right
                    (card_twoTrees_size_le_exp Φ hDlll.depDeg_le c (by omega))
                    (pow_nonneg hβ_nonneg t)
              _ = (Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) * β := by
                  rw [hpow, ← mul_assoc, ← mul_pow]
              _ ≤ (0.4 : ℝ) ^ (t - 1) * β :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by positivity) (by linarith) _) hβ_nonneg
          have h3 : ∑ t ∈ Finset.Icc (M + 2) Nmax, (0.4 : ℝ) ^ (t - 1) * β ≤
              (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) := by
            let K := Nmax + 1 - (M + 2)
            have hshift : ∑ t ∈ Finset.Icc (M + 2) Nmax, (0.4 : ℝ) ^ (t - 1) * β =
                (∑ j ∈ Finset.range K, (0.4 : ℝ) ^ j) * ((0.4 : ℝ) ^ (M + 1) * β) := by
              rw [Finset.sum_mul]
              refine Finset.sum_bij (fun t _ => t - (M + 2)) ?_ ?_ ?_ ?_
              · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
              · intro t₁ h₁ t₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨j + (M + 2), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro t ht
                rw [Finset.mem_Icc] at ht
                have hexp : t - 1 = (t - (M + 2)) + (M + 1) := by omega
                rw [hexp, pow_add]; ring
            rw [hshift, geom_sum_eq (by norm_num : (0.4 : ℝ) ≠ 1)]
            have hle : ((0.4 : ℝ) ^ K - 1) / ((0.4 : ℝ) - 1) ≤ 1 / (1 - 0.4) := by
              have hnn : (0 : ℝ) ≤ (0.4 : ℝ) ^ K := by positivity
              have : ((0.4 : ℝ) ^ K - 1) / ((0.4 : ℝ) - 1) = (1 - (0.4 : ℝ) ^ K) / (1 - 0.4) := by
                ring
              rw [this]
              exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
            calc (((0.4 : ℝ) ^ K - 1) / ((0.4 : ℝ) - 1)) * ((0.4 : ℝ) ^ (M + 1) * β)
                ≤ (1 / (1 - 0.4)) * ((0.4 : ℝ) ^ (M + 1) * β) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) := by ring
          exact (h1.trans h2).trans h3
        -- Propagated-error bound on `ℱ_le` via Lemma 6 (`twoTree_correlation_decay_sub`):
        have hprop :
            |twoTreeExpansionFnSub Φ 𝒟 c ℱ_le xEst - twoTreeExpansionFnSub Φ 𝒟 c ℱ_le yTrue| ≤
            (0.3 : ℝ) * ∑ t ∈ Finset.Icc 1 (M + 1),
              (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
          have hdec := twoTree_correlation_decay_sub Φ hDlll (Finset.filter_subset _ _) xEst yTrue
            hxEst_b (fun T hT => hyTrue_b T (Finset.mem_filter.mp hT).1)
          have hmax_ih : ∀ T ∈ ℱ_le, maxAbsDiff (xEst T) (yTrue T) ≤
              4 * (0.9 : ℝ) ^ (M + 1 - T.card) := by
            intro T hT
            have hT2 := (Finset.mem_filter.mp hT).1
            have hTpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒟 c T).mp hT2).2.2.1.card_pos
            have hlt : M + 1 - T.card < M + 1 := by omega
            by_cases hlen : 0 < (nonFreeList Φ 𝒟 c T).length
            · have hne : (Finset.univ : Finset (Fin (nonFreeList Φ 𝒟 c T).length)).Nonempty :=
                ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
              have h1 : maxAbsDiff (xEst T) (yTrue T) =
                  Finset.univ.sup' hne (fun i => |xEst T i - yTrue T i|) := by
                simp [maxAbsDiff, hlen]
              rw [h1]
              refine Finset.sup'_le _ _ fun i _ => ?_
              obtain ⟨hsub, hmem⟩ := hrec_sub T hT2 i
              exact (ih _ hlt _ (Finset.Subset.trans hsub hDsub) _ hmem).2
            · rw [show maxAbsDiff (xEst T) (yTrue T) = 0 by simp [maxAbsDiff, hlen]]
              positivity
          have hmaps : ∀ T ∈ ℱ_le, T.card ∈ Finset.Icc 1 (M + 1) := by
            intro T hT
            rw [Finset.mem_filter] at hT
            rw [Finset.mem_Icc]
            exact ⟨((mem_twoTrees_iff Φ 𝒟 c T).mp hT.1).2.2.1.card_pos, hT.2⟩
          have hsum_le :
              α * ∑ T ∈ ℱ_le, ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T) ≤
              (0.3 : ℝ) * ∑ t ∈ Finset.Icc 1 (M + 1),
                (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht => ?_
            rw [Finset.mem_Icc] at ht
            have hfib_eq : ℱ_le.filter (fun T => T.card = t) =
                (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) := by
              ext T; simp only [ℱ_le, Finset.mem_filter]
              exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ ht.2⟩, h3⟩⟩
            have hpow : ((1.2 : ℝ) * β) ^ t = ((1.2 : ℝ) * β) * ((1.2 : ℝ) * β) ^ (t - 1) := by
              cases t with
              | zero => omega
              | succ k => simp [pow_succ']
            have hstep1 :
                ∑ T ∈ ℱ_le.filter (fun T => T.card = t),
                  ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T) ≤
                (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) *
                  (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by
              calc ∑ T ∈ ℱ_le.filter (fun T => T.card = t),
                    ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T)
                  ≤ ∑ T ∈ ℱ_le.filter (fun T => T.card = t),
                      ((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
                    refine Finset.sum_le_sum fun T hT => ?_
                    rw [Finset.mem_filter] at hT
                    rw [hT.2]
                    exact mul_le_mul_of_nonneg_left (hT.2 ▸ hmax_ih T hT.1) (by positivity)
                _ = ((ℱ_le.filter (fun T => T.card = t)).card : ℝ) *
                      (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by simp
                _ = (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) *
                      (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by rw [hfib_eq]
            have hα_nn : 0 ≤ α := by positivity
            calc α * ∑ T ∈ ℱ_le.filter (fun T => T.card = t),
                  ((1.2 : ℝ) * β) ^ T.card * maxAbsDiff (xEst T) (yTrue T)
                ≤ α * ((((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) *
                    (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t)))) :=
                  mul_le_mul_of_nonneg_left hstep1 hα_nn
              _ ≤ α * ((Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) *
                    (((1.2 : ℝ) * β) ^ t * (4 * (0.9 : ℝ) ^ (M + 1 - t)))) := by
                  gcongr; exact card_twoTrees_size_le_exp Φ hDlll.depDeg_le c ht.1
              _ = ((1.2 : ℝ) * α * β) *
                    ((1.2 : ℝ) * Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) *
                    (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
                  rw [hpow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
              _ ≤ (0.3 : ℝ) * (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) := by
                  have h1 : (1.2 : ℝ) * α * β ≤ 0.3 := le_of_lt h12αβ
                  have h2 : ((1.2 : ℝ) * Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) ≤
                      (0.4 : ℝ) ^ (t - 1) :=
                    pow_le_pow_left₀ (by positivity) (le_of_lt h12eD2β) _
                  have h12 : ((1.2 : ℝ) * α * β) *
                      ((1.2 : ℝ) * Real.exp 1 * (D : ℝ) ^ 2 * β) ^ (t - 1) ≤
                      (0.3 : ℝ) * (0.4 : ℝ) ^ (t - 1) :=
                    mul_le_mul h1 h2 (by positivity) (by norm_num)
                  exact mul_le_mul_of_nonneg_right h12 (by positivity)
              _ = (0.3 : ℝ) * ((0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t))) := by ring
          exact hdec.trans hsum_le
        -- Combine tail + propagated geometric sums and verify `≤ 4 * (0.9)^(M + 1)`.
        have hprop_geom :
            (0.3 : ℝ) * ∑ t ∈ Finset.Icc 1 (M + 1),
              (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) ≤
            (2.4 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
          have hsum_eq :
              ∑ t ∈ Finset.Icc 1 (M + 1),
                (0.4 : ℝ) ^ (t - 1) * (4 * (0.9 : ℝ) ^ (M + 1 - t)) =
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
              rw [div_pow]
              have h09 : (0.9 : ℝ) ^ (t - 1) ≠ 0 := by positivity
              have hpow : (0.9 : ℝ) ^ M = (0.9 : ℝ) ^ (M + 1 - t) * (0.9 : ℝ) ^ (t - 1) := by
                rw [← pow_add, hadd]
              rw [hpow]
              field_simp [h09]
          rw [hsum_eq, geom_sum_eq (by norm_num : (0.4 : ℝ) / 0.9 ≠ 1)]
          have hgeom_le : (((0.4 : ℝ) / 0.9) ^ (M + 1) - 1) / ((0.4 : ℝ) / 0.9 - 1) ≤ 9 / 5 := by
            have hnn : (0 : ℝ) ≤ ((0.4 : ℝ) / 0.9) ^ (M + 1) := by positivity
            have : (((0.4 : ℝ) / 0.9) ^ (M + 1) - 1) / ((0.4 : ℝ) / 0.9 - 1) =
                (1 - ((0.4 : ℝ) / 0.9) ^ (M + 1)) * (9 / 5) := by ring
            rw [this]; linarith
          calc (0.3 : ℝ) * ((4 * (0.9 : ℝ) ^ M) *
                ((((0.4 : ℝ) / 0.9) ^ (M + 1) - 1) / ((0.4 : ℝ) / 0.9 - 1)))
              ≤ (0.3 : ℝ) * ((4 * (0.9 : ℝ) ^ M) * (9 / 5)) := by gcongr
            _ = (2.4 : ℝ) * ((0.9 : ℝ) ^ M * 0.9) := by ring
            _ = (2.4 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by rw [pow_succ]
        have htail_le : (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) ≤
            (1.6 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
          have hβ_lt : β ≤ 0.1 := by
            have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h.one_le_D
            have hα_ge : (8.4 : ℝ) ≤ α := by dsimp [α]; nlinarith
            nlinarith
          have hpow_le : (0.4 : ℝ) ^ (M + 1) ≤ (0.9 : ℝ) ^ (M + 1) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have h1 : (0.4 : ℝ) ^ (M + 1) * β ≤ (0.9 : ℝ) ^ (M + 1) * 0.1 :=
            mul_le_mul hpow_le hβ_lt hβ_nonneg (by positivity)
          have h2 : (0.4 : ℝ) ^ (M + 1) * β / (1 - 0.4) ≤
              (0.9 : ℝ) ^ (M + 1) * 0.1 / (1 - 0.4) :=
            div_le_div_of_nonneg_right h1 (by norm_num)
          have h3 : (0.9 : ℝ) ^ (M + 1) * 0.1 / (1 - 0.4) ≤ (1.6 : ℝ) * (0.9 : ℝ) ^ (M + 1) := by
            rw [div_le_iff₀ (by norm_num)]
            have : (0 : ℝ) ≤ (0.9 : ℝ) ^ (M + 1) := by positivity
            linarith
          exact h2.trans h3
        linarith
      have habs' := abs_le.mp habs_est
      exact ⟨⟨by linarith [habs'.1], habs'.2⟩, herr⟩

end TruncatedEstimator


end Papers.arxiv_2608_08616
