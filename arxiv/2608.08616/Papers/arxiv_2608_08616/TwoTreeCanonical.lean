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

import Mathlib.Tactic.Ring

/-!
# Section 3.2: Canonical 2-Tree Construction, Inversion, and Coupling

This module formalizes Algorithm 1 and its structural properties from Section 3.2 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`), together with the
visited-set independence and single-constraint flip-coupling lemmas needed downstream:

1. **Algorithm 1 (`Alg:gen-tree`)**: `CanonicalTreeState`, distance-2 candidate set
   `distTwoCandidates`, greedy loop `canonicalTreeLoop`, execution state `canonicalTreeState`,
   canonical $2$-tree `canonicalTree` ($\mathrm{Tree}_{\mathcal{C},c_0}(\mathcal{D})$),
   rejected set `canonicalRejected` ($R(\mathcal{D})$), ordered trace `canonicalTrace`,
   and **Definition 3.3** (`def:bad-and-free`, `freeConstraints`).
2. **Invariants and Lemma 3.2 (`lem:property-2-tree`)**: bundled specification
   `CanonicalTreeStateSpec`, `canonicalTreeState_spec`, `canonicalTrace_head?`,
   `canonicalTree_mem_twoTrees`, and `canonicalTree_fixed_point`.
3. **Lemma 3.4 (`lem:property-gen-tree`, Canonical 2-tree inversion)**:
   `canonicalTree_eq_iff` and the rejected-set cardinality bound `card_canonicalRejected_le`.
4. **Deferred-decision visited independence and parity-routing flip coupling**:
   `mem_canonicalTree_union_rejected_indep` (for randomized counting) and
   `CanonicalTreeFlipCoupling` / `canonicalTreeState_flip_coupling` (for parity routing).
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Algorithm 1 (`Alg:gen-tree`) and Execution State -/

/-- Execution state `(accepted, rejected, revTrace)` of Algorithm 1 (`Alg:gen-tree`). -/
@[ext]
structure CanonicalTreeState (C : Type*) where
  /-- Accepted constraints `T` forming the partial canonical $2$-tree. -/
  accepted : Finset C
  /-- Rejected constraints `R` found at distance `2` from `T` outside `𝒟`. -/
  rejected : Finset C
  /-- Reverse chronological list of all constraints examined so far. -/
  revTrace : List C

/-- Strictly decreasing termination measure when inserting a fresh constraint into `T`. -/
lemma card_sdiff_insert_union_lt {α : Type*} [DecidableEq α] {𝒞 T R : Finset α} {c : α}
    (hcC : c ∈ 𝒞) (hcR : c ∉ R) (hcT : c ∉ T) :
    (𝒞 \ (insert c T ∪ R)).card < (𝒞 \ (T ∪ R)).card := by
  have hmem : c ∈ 𝒞 \ (T ∪ R) := Finset.mem_sdiff.mpr ⟨hcC, by simp [hcR, hcT]⟩
  have heq : 𝒞 \ (insert c T ∪ R) = (𝒞 \ (T ∪ R)).erase c := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq]
  exact Finset.card_erase_lt_of_mem hmem

/-- Strictly decreasing termination measure when inserting a fresh constraint into `R`. -/
lemma card_sdiff_union_insert_lt {α : Type*} [DecidableEq α] {𝒞 T R : Finset α} {c : α}
    (hcC : c ∈ 𝒞) (hcR : c ∉ R) (hcT : c ∉ T) :
    (𝒞 \ (T ∪ insert c R)).card < (𝒞 \ (T ∪ R)).card := by
  rw [Finset.union_comm T (insert c R), Finset.union_comm T R]
  exact card_sdiff_insert_union_lt hcC hcT hcR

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
    · exact hT.indep x hx y hy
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
      · obtain ⟨w⟩ := hT.connected ⟨x, Finset.mem_coe.mpr hxT⟩ ⟨u₀, Finset.mem_coe.mpr hu₀⟩
        let f : (sqGraph G).induce (T : Set C) →g
            (sqGraph G).induce (↑(insert c T) : Set C) :=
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

/-- Greedy loop for **Algorithm 1** (`Alg:gen-tree`), returning a `CanonicalTreeState C`. -/
@[expose] def canonicalTreeLoop (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C) (revTrace : List C) :
    CanonicalTreeState C :=
  if h : (distTwoCandidates Φ 𝒞 T R).Nonempty then
    let c := (distTwoCandidates Φ 𝒞 T R).min' h
    if c ∈ 𝒟 then
      canonicalTreeLoop Φ 𝒞 𝒟 (insert c T) R (c :: revTrace)
    else
      canonicalTreeLoop Φ 𝒞 𝒟 T (insert c R) (c :: revTrace)
  else
    ⟨T, R, revTrace⟩
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ h) with
      ⟨hcC, hcR, hcT, _, _⟩
    exact card_sdiff_insert_union_lt hcC hcR hcT
  · rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ h) with
      ⟨hcC, hcR, hcT, _, _⟩
    exact card_sdiff_union_insert_lt hcC hcR hcT

/-- Termination equation for `canonicalTreeLoop` when no distance-2 candidate exists. -/
lemma canonicalTreeLoop_of_not_nonempty (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (revTrace : List C) (h : ¬(distTwoCandidates Φ 𝒞 T R).Nonempty) :
    canonicalTreeLoop Φ 𝒞 𝒟 T R revTrace = ⟨T, R, revTrace⟩ := by
  rw [canonicalTreeLoop, dite_eq_right h]

/-- One-step unfolding of `canonicalTreeLoop` when the minimum candidate lies in `𝒟`. -/
lemma canonicalTreeLoop_step_mem (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (revTrace : List C) (h : (distTwoCandidates Φ 𝒞 T R).Nonempty)
    (hcD : (distTwoCandidates Φ 𝒞 T R).min' h ∈ 𝒟) :
    canonicalTreeLoop Φ 𝒞 𝒟 T R revTrace =
      canonicalTreeLoop Φ 𝒞 𝒟
        (insert ((distTwoCandidates Φ 𝒞 T R).min' h) T) R
        (((distTwoCandidates Φ 𝒞 T R).min' h) :: revTrace) := by
  conv_lhs => rw [canonicalTreeLoop]
  rw [dite_eq_left h, ite_eq_left hcD]

/-- One-step unfolding of `canonicalTreeLoop` when the minimum candidate does not lie in `𝒟`. -/
lemma canonicalTreeLoop_step_notMem (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (revTrace : List C) (h : (distTwoCandidates Φ 𝒞 T R).Nonempty)
    (hcD : (distTwoCandidates Φ 𝒞 T R).min' h ∉ 𝒟) :
    canonicalTreeLoop Φ 𝒞 𝒟 T R revTrace =
      canonicalTreeLoop Φ 𝒞 𝒟 T
        (insert ((distTwoCandidates Φ 𝒞 T R).min' h) R)
        (((distTwoCandidates Φ 𝒞 T R).min' h) :: revTrace) := by
  conv_lhs => rw [canonicalTreeLoop]
  rw [dite_eq_left h, ite_eq_right hcD]

/-- Full execution state `CanonicalTreeState` of `Tree_{𝒞, c₀}(𝒟)` (**Algorithm 1**). -/
@[expose] def canonicalTreeState (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    CanonicalTreeState C :=
  canonicalTreeLoop Φ 𝒞 𝒟 {c₀} ∅ [c₀]

/-- Canonical $2$-tree `Tree_{𝒞, c₀}(𝒟)` constructed by **Algorithm 1** (`Alg:gen-tree`). -/
@[expose] def canonicalTree (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C :=
  (canonicalTreeState Φ 𝒞 c₀ 𝒟).accepted

/-- Final rejected set `R(𝒟)` constructed during the execution of `Tree_{𝒞, c₀}(𝒟)`. -/
@[expose] def canonicalRejected (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Finset C :=
  (canonicalTreeState Φ 𝒞 c₀ 𝒟).rejected

/-- Ordered selection trace of `Tree_{𝒞, c₀}(𝒟)`, starting with `c₀` and recording every
constraint selected in **Algorithm 1** in chronological order. -/
@[expose] def canonicalTrace (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    List C :=
  (canonicalTreeState Φ 𝒞 c₀ 𝒟).revTrace.reverse

/-- **Definition 3.3 (`def:bad-and-free`)**: free constraints
`free_{𝒞, c₀}(T) = 𝒞 \ (T ∪ R(T))`. -/
@[expose] def freeConstraints (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    Finset C :=
  𝒞 \ (T ∪ canonicalRejected Φ 𝒞 c₀ T)

/-! ### 2. Loop Invariants, Specification, and Lemma 3.2 -/

/-- Bundled specification satisfied by `canonicalTreeState Φ 𝒞 c₀ 𝒟` whenever `c₀ ∈ 𝒞`
and `c₀ ∈ 𝒟`. -/
structure CanonicalTreeStateSpec (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (𝒟 : Finset C) :
    Prop where
  /-- Every accepted constraint belongs to `𝒞`. -/
  accepted_sub : canonicalTree Φ 𝒞 c₀ 𝒟 ⊆ 𝒞
  /-- The root constraint `c₀` is accepted. -/
  c0_mem : c₀ ∈ canonicalTree Φ 𝒞 c₀ 𝒟
  /-- Every accepted constraint lies in `𝒟`. -/
  accepted_sub_D : canonicalTree Φ 𝒞 c₀ 𝒟 ⊆ 𝒟
  /-- The accepted set is a $2$-tree in `G(𝒞)`. -/
  accepted_isTwoTree : IsTwoTree (Φ.depGraph 𝒞) (canonicalTree Φ 𝒞 c₀ 𝒟)
  /-- Every rejected constraint belongs to `𝒞`. -/
  rejected_sub : canonicalRejected Φ 𝒞 c₀ 𝒟 ⊆ 𝒞
  /-- Accepted and rejected constraints are disjoint. -/
  disjoint_accepted_rejected :
    Disjoint (canonicalTree Φ 𝒞 c₀ 𝒟) (canonicalRejected Φ 𝒞 c₀ 𝒟)
  /-- No rejected constraint lies in `𝒟`. -/
  disjoint_rejected_D : Disjoint (canonicalRejected Φ 𝒞 c₀ 𝒟) 𝒟
  /-- No distance-2 candidates remain upon termination. -/
  candidates_empty :
    distTwoCandidates Φ 𝒞 (canonicalTree Φ 𝒞 c₀ 𝒟) (canonicalRejected Φ 𝒞 c₀ 𝒟) = ∅
  /-- Every rejected constraint has a `G(𝒞)^2`-neighbor in the accepted set. -/
  rejected_nbr : ∀ r ∈ canonicalRejected Φ 𝒞 c₀ 𝒟,
    ∃ u ∈ canonicalTree Φ 𝒞 c₀ 𝒟, (sqGraph (Φ.depGraph 𝒞)).Adj r u
  /-- The reverse selection trace has no duplicate entries. -/
  revTrace_nodup : (canonicalTreeState Φ 𝒞 c₀ 𝒟).revTrace.Nodup
  /-- The reverse selection trace contains exactly the accepted and rejected constraints. -/
  revTrace_set : ∀ x, x ∈ (canonicalTreeState Φ 𝒞 c₀ 𝒟).revTrace ↔
    x ∈ canonicalTree Φ 𝒞 c₀ 𝒟 ∪ canonicalRejected Φ 𝒞 c₀ 𝒟
  /-- The chronological trace `revTrace.reverse` starts with `c₀`. -/
  revTrace_head_reverse : (canonicalTreeState Φ 𝒞 c₀ 𝒟).revTrace.reverse.head? = some c₀

lemma CanonicalTreeStateSpec.trace_nodup {Φ : CSPFormula V Q C} {𝒞 𝒟 : Finset C} {c₀ : C}
    (h : CanonicalTreeStateSpec Φ 𝒞 c₀ 𝒟) : (canonicalTrace Φ 𝒞 c₀ 𝒟).Nodup :=
  List.nodup_reverse.mpr h.revTrace_nodup

lemma CanonicalTreeStateSpec.trace_set {Φ : CSPFormula V Q C} {𝒞 𝒟 : Finset C} {c₀ : C}
    (h : CanonicalTreeStateSpec Φ 𝒞 c₀ 𝒟) (x : C) :
    x ∈ canonicalTrace Φ 𝒞 c₀ 𝒟 ↔
      x ∈ canonicalTree Φ 𝒞 c₀ 𝒟 ∪ canonicalRejected Φ 𝒞 c₀ 𝒟 :=
  List.mem_reverse.trans (h.revTrace_set x)

lemma CanonicalTreeStateSpec.trace_head? {Φ : CSPFormula V Q C} {𝒞 𝒟 : Finset C} {c₀ : C}
    (h : CanonicalTreeStateSpec Φ 𝒞 c₀ 𝒟) : (canonicalTrace Φ 𝒞 c₀ 𝒟).head? = some c₀ :=
  h.revTrace_head_reverse

/-- Inductive loop invariant for `canonicalTreeLoop`. -/
private structure LoopInv (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C) (rev : List C) : Prop where
  T_sub : T ⊆ 𝒞
  R_sub : R ⊆ 𝒞
  disjoint_TR : Disjoint T R
  T_tree : IsTwoTree (Φ.depGraph 𝒞) T
  T_sub_D : T ⊆ 𝒟
  disjoint_RD : Disjoint R 𝒟
  R_nbr : ∀ r ∈ R, ∃ u ∈ T, (sqGraph (Φ.depGraph 𝒞)).Adj r u
  rev_nodup : rev.Nodup
  rev_set : ∀ x, x ∈ rev ↔ x ∈ T ∪ R

/-- Inductive postcondition for `canonicalTreeLoop`. -/
private structure LoopPost (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (res : CanonicalTreeState C) : Prop where
  T_le : T ⊆ res.accepted
  R_le : R ⊆ res.rejected
  inv : LoopInv Φ 𝒞 𝒟 res.accepted res.rejected res.revTrace
  candidates_empty : distTwoCandidates Φ 𝒞 res.accepted res.rejected = ∅

omit [LinearOrder C] in
private lemma LoopInv.init (Φ : CSPFormula V Q C) {𝒞 𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hc₀D : c₀ ∈ 𝒟) : LoopInv Φ 𝒞 𝒟 {c₀} ∅ [c₀] where
  T_sub := Finset.singleton_subset_iff.mpr hc₀
  R_sub := Finset.empty_subset _
  disjoint_TR := Finset.disjoint_empty_right _
  T_tree := IsTwoTree.singleton (Φ.depGraph 𝒞) c₀
  T_sub_D := Finset.singleton_subset_iff.mpr hc₀D
  disjoint_RD := Finset.disjoint_empty_left _
  R_nbr _ hr := absurd hr (Finset.notMem_empty _)
  rev_nodup := List.nodup_singleton c₀
  rev_set x := by simp

omit [LinearOrder C] in
private lemma LoopInv.step_accept {Φ : CSPFormula V Q C} {𝒞 𝒟 T R : Finset C} {rev : List C}
    (h : LoopInv Φ 𝒞 𝒟 T R rev) {c : C} (hc : c ∈ distTwoCandidates Φ 𝒞 T R) (hcD : c ∈ 𝒟) :
    LoopInv Φ 𝒞 𝒟 (insert c T) R (c :: rev) := by
  rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp hc with ⟨hcC, hcR, hcT, hcNoAdj, hcSq⟩
  have hc_not_rev : c ∉ rev := by
    rw [h.rev_set, Finset.mem_union]
    exact not_or.mpr ⟨hcT, hcR⟩
  exact
    { T_sub := Finset.insert_subset_iff.mpr ⟨hcC, h.T_sub⟩
      R_sub := h.R_sub
      disjoint_TR := Finset.disjoint_insert_left.mpr ⟨hcR, h.disjoint_TR⟩
      T_tree := isTwoTree_insert h.T_tree hcNoAdj hcSq
      T_sub_D := Finset.insert_subset_iff.mpr ⟨hcD, h.T_sub_D⟩
      disjoint_RD := h.disjoint_RD
      R_nbr := fun r hr =>
        let ⟨u, hu, ha⟩ := h.R_nbr r hr
        ⟨u, Finset.mem_insert_of_mem hu, ha⟩
      rev_nodup := List.nodup_cons.mpr ⟨hc_not_rev, h.rev_nodup⟩
      rev_set := fun x => by
        simp only [List.mem_cons, h.rev_set, Finset.mem_union, Finset.mem_insert]
        tauto }

omit [LinearOrder C] in
private lemma LoopInv.step_reject {Φ : CSPFormula V Q C} {𝒞 𝒟 T R : Finset C} {rev : List C}
    (h : LoopInv Φ 𝒞 𝒟 T R rev) {c : C} (hc : c ∈ distTwoCandidates Φ 𝒞 T R) (hcD : c ∉ 𝒟) :
    LoopInv Φ 𝒞 𝒟 T (insert c R) (c :: rev) := by
  rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp hc with ⟨hcC, hcR, hcT, _, hcSq⟩
  have hc_not_rev : c ∉ rev := by
    rw [h.rev_set, Finset.mem_union]
    exact not_or.mpr ⟨hcT, hcR⟩
  exact
    { T_sub := h.T_sub
      R_sub := Finset.insert_subset_iff.mpr ⟨hcC, h.R_sub⟩
      disjoint_TR := Finset.disjoint_insert_right.mpr ⟨hcT, h.disjoint_TR⟩
      T_tree := h.T_tree
      T_sub_D := h.T_sub_D
      disjoint_RD := Finset.disjoint_insert_left.mpr ⟨hcD, h.disjoint_RD⟩
      R_nbr := fun r hr => (Finset.mem_insert.mp hr).elim (fun e => e ▸ hcSq) (h.R_nbr r)
      rev_nodup := List.nodup_cons.mpr ⟨hc_not_rev, h.rev_nodup⟩
      rev_set := fun x => by
        simp only [List.mem_cons, h.rev_set, Finset.mem_union, Finset.mem_insert]
        tauto }

/-- Preserving the initial element of `rev.reverse` across every step of `canonicalTreeLoop`. -/
private lemma canonicalTreeLoop_revTrace_head? (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (rev : List C) (c₀ : C) (hhead : rev.reverse.head? = some c₀) :
    (canonicalTreeLoop Φ 𝒞 𝒟 T R rev).revTrace.reverse.head? = some c₀ := by
  have hcons : ∀ a : C, (a :: rev).reverse.head? = some c₀ := fun a => by
    cases hrev : rev.reverse with
    | nil =>
      rw [hrev] at hhead
      simp at hhead
    | cons x xs =>
      rw [hrev] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [List.reverse_cons, hrev, hhead]
  by_cases hne : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · set c := (distTwoCandidates Φ 𝒞 T R).min' hne
    rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ hne) with
      ⟨hcC, hcR, hcT, _, _⟩
    by_cases hcD : c ∈ 𝒟
    · rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟 T R rev hne hcD]
      exact canonicalTreeLoop_revTrace_head? Φ 𝒞 𝒟 (insert c T) R (c :: rev) c₀ (hcons c)
    · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟 T R rev hne hcD]
      exact canonicalTreeLoop_revTrace_head? Φ 𝒞 𝒟 T (insert c R) (c :: rev) c₀ (hcons c)
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟 T R rev hne]
    exact hhead
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hcC hcR hcT
  · exact card_sdiff_union_insert_lt hcC hcR hcT

/-- The chronological trace `canonicalTrace Φ 𝒞 c₀ 𝒟` always starts with the root `c₀`. -/
lemma canonicalTrace_head? (Φ : CSPFormula V Q C) (𝒞 𝒟 : Finset C) (c₀ : C) :
    (canonicalTrace Φ 𝒞 c₀ 𝒟).head? = some c₀ :=
  canonicalTreeLoop_revTrace_head? Φ 𝒞 𝒟 {c₀} ∅ [c₀] c₀ rfl

/-- Master loop invariant for `canonicalTreeLoop`. -/
private lemma canonicalTreeLoop_spec (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C) (rev : List C)
    (hinv : LoopInv Φ 𝒞 𝒟 T R rev) :
    LoopPost Φ 𝒞 𝒟 T R (canonicalTreeLoop Φ 𝒞 𝒟 T R rev) := by
  by_cases hne : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · set c := (distTwoCandidates Φ 𝒞 T R).min' hne
    have hcmem : c ∈ distTwoCandidates Φ 𝒞 T R := Finset.min'_mem _ hne
    rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp hcmem with ⟨hcC, hcR, hcT, _, _⟩
    by_cases hcD : c ∈ 𝒟
    · rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟 T R rev hne hcD]
      have ih := canonicalTreeLoop_spec Φ 𝒞 𝒟 (insert c T) R (c :: rev)
        (hinv.step_accept hcmem hcD)
      exact ⟨(Finset.subset_insert c T).trans ih.T_le, ih.R_le, ih.inv, ih.candidates_empty⟩
    · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟 T R rev hne hcD]
      have ih := canonicalTreeLoop_spec Φ 𝒞 𝒟 T (insert c R) (c :: rev)
        (hinv.step_reject hcmem hcD)
      exact ⟨ih.T_le, (Finset.subset_insert c R).trans ih.R_le, ih.inv, ih.candidates_empty⟩
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟 T R rev hne]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, hinv, Finset.not_nonempty_iff_eq_empty.mp hne⟩
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hcC hcR hcT
  · exact card_sdiff_union_insert_lt hcC hcR hcT

/-- Coupling lemma: if `𝒟₂` agrees with `𝒟₁` on the final accepted and rejected sets of the run
on `𝒟₁`, then `canonicalTreeLoop` executes identically on `𝒟₂`. -/
private lemma canonicalTreeLoop_congr (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ T R : Finset C)
    (rev : List C) (hinv : LoopInv Φ 𝒞 𝒟₁ T R rev)
    (hacc : (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).accepted ⊆ 𝒟₂)
    (hrej : Disjoint (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).rejected 𝒟₂) :
    canonicalTreeLoop Φ 𝒞 𝒟₂ T R rev = canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev := by
  by_cases hne : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · set c := (distTwoCandidates Φ 𝒞 T R).min' hne
    have hcmem : c ∈ distTwoCandidates Φ 𝒞 T R := Finset.min'_mem _ hne
    rcases (mem_distTwoCandidates_iff Φ 𝒞 T R c).mp hcmem with ⟨hcC, hcR, hcT, _, _⟩
    by_cases hcD1 : c ∈ 𝒟₁
    · rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟₁ T R rev hne hcD1] at hacc hrej ⊢
      have hspec := canonicalTreeLoop_spec Φ 𝒞 𝒟₁ (insert c T) R (c :: rev)
        (hinv.step_accept hcmem hcD1)
      have hcD2 : c ∈ 𝒟₂ := hacc (hspec.T_le (Finset.mem_insert_self c T))
      rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟₂ T R rev hne hcD2]
      exact canonicalTreeLoop_congr Φ 𝒞 𝒟₁ 𝒟₂ (insert c T) R (c :: rev)
        (hinv.step_accept hcmem hcD1) hacc hrej
    · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₁ T R rev hne hcD1] at hacc hrej ⊢
      have hspec := canonicalTreeLoop_spec Φ 𝒞 𝒟₁ T (insert c R) (c :: rev)
        (hinv.step_reject hcmem hcD1)
      have hcD2 : c ∉ 𝒟₂ := Finset.disjoint_left.mp hrej (hspec.R_le (Finset.mem_insert_self c R))
      rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ T R rev hne hcD2]
      exact canonicalTreeLoop_congr Φ 𝒞 𝒟₁ 𝒟₂ T (insert c R) (c :: rev)
        (hinv.step_reject hcmem hcD1) hacc hrej
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₂ T R rev hne,
      canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₁ T R rev hne]
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hcC hcR hcT
  · exact card_sdiff_union_insert_lt hcC hcR hcT

/-- Basic properties of `canonicalTreeState` on any `c₀ ∈ 𝒞` with `c₀ ∈ 𝒟`. -/
lemma canonicalTreeState_spec (Φ : CSPFormula V Q C) {𝒞 𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hc₀D : c₀ ∈ 𝒟) :
    CanonicalTreeStateSpec Φ 𝒞 c₀ 𝒟 := by
  have h := canonicalTreeLoop_spec Φ 𝒞 𝒟 {c₀} ∅ [c₀] (LoopInv.init Φ hc₀ hc₀D)
  exact
    { accepted_sub := h.inv.T_sub
      c0_mem := h.T_le (Finset.mem_singleton_self c₀)
      accepted_sub_D := h.inv.T_sub_D
      accepted_isTwoTree := h.inv.T_tree
      rejected_sub := h.inv.R_sub
      disjoint_accepted_rejected := h.inv.disjoint_TR
      disjoint_rejected_D := h.inv.disjoint_RD
      candidates_empty := h.candidates_empty
      rejected_nbr := h.inv.R_nbr
      revTrace_nodup := h.inv.rev_nodup
      revTrace_set := h.inv.rev_set
      revTrace_head_reverse := canonicalTrace_head? Φ 𝒞 𝒟 c₀ }

/-- Congruence of `canonicalTreeState`: if `𝒟₂` agrees with `𝒟₁` on the final accepted and
rejected sets of the run on `𝒟₁`, then Algorithm 1 yields the exact same state on `𝒟₂`. -/
lemma canonicalTreeState_congr (Φ : CSPFormula V Q C) {𝒞 𝒟₁ 𝒟₂ : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hc₀D : c₀ ∈ 𝒟₁)
    (hacc : canonicalTree Φ 𝒞 c₀ 𝒟₁ ⊆ 𝒟₂)
    (hrej : Disjoint (canonicalRejected Φ 𝒞 c₀ 𝒟₁) 𝒟₂) :
    canonicalTreeState Φ 𝒞 c₀ 𝒟₂ = canonicalTreeState Φ 𝒞 c₀ 𝒟₁ :=
  canonicalTreeLoop_congr Φ 𝒞 𝒟₁ 𝒟₂ {c₀} ∅ [c₀] (LoopInv.init Φ hc₀ hc₀D) hacc hrej

/-- **Lemma 3.2 (`lem:property-2-tree`), first half**:
`Tree(𝒟) ∈ 𝔗_{𝒞, c₀}` for any `c₀ ∈ 𝒞` with `c₀ ∈ 𝒟`. -/
theorem canonicalTree_mem_twoTrees (Φ : CSPFormula V Q C) {𝒞 𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (hc₀D : c₀ ∈ 𝒟) :
    canonicalTree Φ 𝒞 c₀ 𝒟 ∈ Φ.twoTrees 𝒞 c₀ := by
  have h := canonicalTreeState_spec Φ hc₀ hc₀D
  rw [Φ.mem_twoTrees_iff]
  exact ⟨h.accepted_sub, h.c0_mem, h.accepted_isTwoTree⟩

/-- **Lemma 3.2 (`lem:property-2-tree`), second half**: every `T ∈ 𝔗_{𝒞, c₀}` is a fixed point
of `canonicalTree`. -/
theorem canonicalTree_fixed_point (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    canonicalTree Φ 𝒞 c₀ T = T := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, hT_tree⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  let T' := canonicalTree Φ 𝒞 c₀ T
  let R' := canonicalRejected Φ 𝒞 c₀ T
  have hsub : T' ⊆ T := hspec.accepted_sub_D
  by_contra hne
  have hdiff : (T \ T').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hsub hemp)
  rcases hdiff with ⟨w, hw⟩
  rw [Finset.mem_sdiff] at hw
  obtain ⟨p⟩ := hT_tree.connected ⟨c₀, Finset.mem_coe.mpr hc₀T⟩ ⟨w, Finset.mem_coe.mpr hw.1⟩
  have hcross : ∀ {a b : {x : C // x ∈ (T : Set C)}}
      (q : ((sqGraph (Φ.depGraph 𝒞)).induce (T : Set C)).Walk a b),
      a.1 ∈ T' → b.1 ∉ T' →
      ∃ u ∈ T', ∃ v ∈ T, v ∉ T' ∧ (sqGraph (Φ.depGraph 𝒞)).Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons x y z hxy q' ih =>
      intro hx hz
      by_cases hy : y.1 ∈ T'
      · exact ih hy hz
      · exact ⟨x.1, hx, y.1, y.2, hy, hxy⟩
  rcases hcross p hspec.c0_mem hw.2 with ⟨u, huT', v, hvT, hvnotT', huv_sq⟩
  have hv_in_cand : v ∈ distTwoCandidates Φ 𝒞 T' R' := by
    rw [mem_distTwoCandidates_iff]
    refine ⟨hT_sub hvT, Finset.disjoint_right.mp hspec.disjoint_rejected_D hvT, hvnotT', ?_,
      ⟨u, huT', huv_sq.symm⟩⟩
    intro z hz
    exact hT_tree.indep v hvT z (hsub hz)
  rw [hspec.candidates_empty] at hv_in_cand
  exact Finset.notMem_empty v hv_in_cand

/-! ### 3. Lemma 3.4 (Canonical 2-Tree Inversion) and Rejected-Set Cardinality -/

/-- **Lemma 3.4 (`lem:property-gen-tree`, Canonical 2-tree inversion)**:
for every `T ∈ 𝔗_{𝒞, c₀}`, `c₀ ∈ 𝒟 ⊆ 𝒞` satisfies `Tree(𝒟) = T` iff `𝒟 = S ∪ T`
for some `S ⊆ free(T)`. -/
theorem canonicalTree_eq_iff (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (𝒟 : Finset C) :
    (𝒟 ⊆ 𝒞 ∧ c₀ ∈ 𝒟 ∧ canonicalTree Φ 𝒞 c₀ 𝒟 = T) ↔
      ∃ S ⊆ freeConstraints Φ 𝒞 c₀ T, 𝒟 = S ∪ T := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hc₀C : c₀ ∈ 𝒞 := hT_sub hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  constructor
  · rintro ⟨hD_sub, hc₀D, htreeD⟩
    have hspecD := canonicalTreeState_spec Φ hc₀C hc₀D
    have hcongr : canonicalTreeState Φ 𝒞 c₀ T = canonicalTreeState Φ 𝒞 c₀ 𝒟 :=
      canonicalTreeState_congr Φ hc₀C hc₀D (htreeD ▸ Finset.Subset.rfl)
        (htreeD ▸ hspecD.disjoint_accepted_rejected.symm)
    have hReq : canonicalRejected Φ 𝒞 c₀ T = canonicalRejected Φ 𝒞 c₀ 𝒟 :=
      congrArg CanonicalTreeState.rejected hcongr
    have hTD : T ⊆ 𝒟 := htreeD ▸ hspecD.accepted_sub_D
    have hdisjRD : Disjoint (canonicalRejected Φ 𝒞 c₀ T) 𝒟 := hReq ▸ hspecD.disjoint_rejected_D
    refine ⟨𝒟 \ T, ?_, (Finset.sdiff_union_of_subset hTD).symm⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [freeConstraints, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨hD_sub hx.1, not_or.mpr ⟨hx.2, Finset.disjoint_right.mp hdisjRD hx.1⟩⟩
  · rintro ⟨S, hS, rfl⟩
    have hS_sub : S ⊆ 𝒞 := hS.trans Finset.sdiff_subset
    have hdisjSR : Disjoint (canonicalRejected Φ 𝒞 c₀ T) S := by
      rw [Finset.disjoint_right]
      intro x hxS hxR
      exact (Finset.mem_sdiff.mp (hS hxS)).2 (Finset.mem_union_right _ hxR)
    have hspecT := canonicalTreeState_spec Φ hc₀C hc₀T
    have hdisjTR : Disjoint (canonicalRejected Φ 𝒞 c₀ T) T := by
      have hdisj := hspecT.disjoint_accepted_rejected.symm
      rwa [hfix] at hdisj
    have hcongr : canonicalTreeState Φ 𝒞 c₀ (S ∪ T) = canonicalTreeState Φ 𝒞 c₀ T :=
      canonicalTreeState_congr Φ hc₀C hc₀T
        (hfix.symm ▸ Finset.subset_union_right)
        (Finset.disjoint_union_right.mpr ⟨hdisjSR, hdisjTR⟩)
    refine ⟨Finset.union_subset hS_sub hT_sub, Finset.mem_union_right S hc₀T, ?_⟩
    rw [canonicalTree, hcongr]
    exact hfix

/-- Cardinality bound `|R(T)| ≤ D^2 |T|` for any `T ∈ 𝔗_{𝒞, c₀}`. -/
theorem card_canonicalRejected_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {D : ℕ} (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (canonicalRejected Φ 𝒞 c₀ T).card ≤ D ^ 2 * T.card := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  let N1 (u : C) : Finset C := 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  let N2 (u : C) : Finset C := N1 u ∪ (N1 u).biUnion (fun w => (N1 w).erase u)
  have hsub : canonicalRejected Φ 𝒞 c₀ T ⊆ T.biUnion N2 := by
    intro r hr
    rcases hspec.rejected_nbr r hr with ⟨u, hu, hadj⟩
    rw [hfix] at hu
    refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
    rcases hadj.symm.2 with h1 | ⟨w, hw1, hw2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.2.1, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,
        Finset.mem_filter.mpr ⟨hw1.2.1, hw1⟩,
        Finset.mem_erase.mpr ⟨hadj.1, Finset.mem_filter.mpr ⟨hw2.2.1, hw2⟩⟩⟩)
  have hN2 : ∀ u ∈ T, (N2 u).card ≤ D ^ 2 := by
    intro u hu
    have hdu : (N1 u).card ≤ D := hD u (hT_sub hu)
    have hcard : (N2 u).card ≤ (N1 u).card + ∑ w ∈ N1 u, ((N1 w).erase u).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hsum : ∑ w ∈ N1 u, ((N1 w).erase u).card ≤ (N1 u).card * (D - 1) := by
      calc ∑ w ∈ N1 u, ((N1 w).erase u).card
          ≤ ∑ _w ∈ N1 u, (D - 1) := Finset.sum_le_sum fun w hw => by
            have hw' := Finset.mem_filter.mp hw
            have huw : u ∈ N1 w := Finset.mem_filter.mpr ⟨hT_sub hu, hw'.2.symm⟩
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

/-! ### 4. Visited Monotonicity and Deferred-Decision Coordinate Independence -/

/-- Monotonicity of the visited constraint set `T ∪ R` across `canonicalTreeLoop`. -/
lemma canonicalTreeLoop_visited_subset (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (rev : List C) :
    T ∪ R ⊆ (canonicalTreeLoop Φ 𝒞 𝒟 T R rev).accepted ∪
      (canonicalTreeLoop Φ 𝒞 𝒟 T R rev).rejected := by
  by_cases h1 : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · set a := (distTwoCandidates Φ 𝒞 T R).min' h1
    rcases (mem_distTwoCandidates_iff Φ 𝒞 T R a).mp (Finset.min'_mem _ h1) with
      ⟨haC, haR, haT, _, _⟩
    by_cases haD : a ∈ 𝒟
    · rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟 T R rev h1 haD]
      have ih := canonicalTreeLoop_visited_subset Φ 𝒞 𝒟 (insert a T) R (a :: rev)
      exact (Finset.union_subset_union_left (Finset.subset_insert _ _)).trans ih
    · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟 T R rev h1 haD]
      have ih := canonicalTreeLoop_visited_subset Φ 𝒞 𝒟 T (insert a R) (a :: rev)
      exact (Finset.union_subset_union_right (Finset.subset_insert _ _)).trans ih
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟 T R rev h1]
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt haC haR haT
  · exact card_sdiff_union_insert_lt haC haR haT

/-- Deferred-decision coordinate independence for `canonicalTreeLoop`: whether an unvisited
constraint `c ∉ T ∪ R` is eventually examined does not depend on whether `c ∈ 𝒟`. -/
lemma mem_canonicalTreeLoop_visited_indep (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ T R : Finset C)
    (rev : List C) {c : C} (hc : c ∉ T ∪ R) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂)) :
    c ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).accepted ∪
        (canonicalTreeLoop Φ 𝒞 𝒟₁ T R rev).rejected ↔
      c ∈ (canonicalTreeLoop Φ 𝒞 𝒟₂ T R rev).accepted ∪
        (canonicalTreeLoop Φ 𝒞 𝒟₂ T R rev).rejected := by
  by_cases h1 : (distTwoCandidates Φ 𝒞 T R).Nonempty
  · set a := (distTwoCandidates Φ 𝒞 T R).min' h1
    rcases (mem_distTwoCandidates_iff Φ 𝒞 T R a).mp (Finset.min'_mem _ h1) with
      ⟨haC, haR, haT, _, _⟩
    by_cases hac : a = c
    · subst hac
      have hmem : ∀ 𝒟' : Finset C,
          a ∈ (canonicalTreeLoop Φ 𝒞 𝒟' T R rev).accepted ∪
            (canonicalTreeLoop Φ 𝒞 𝒟' T R rev).rejected := fun 𝒟' => by
        by_cases haD' : a ∈ 𝒟'
        · rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟' T R rev h1 haD']
          exact canonicalTreeLoop_visited_subset Φ 𝒞 𝒟' (insert a T) R (a :: rev)
            (Finset.mem_union_left _ (Finset.mem_insert_self a T))
        · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟' T R rev h1 haD']
          exact canonicalTreeLoop_visited_subset Φ 𝒞 𝒟' T (insert a R) (a :: rev)
            (Finset.mem_union_right _ (Finset.mem_insert_self a R))
      exact iff_of_true (hmem 𝒟₁) (hmem 𝒟₂)
    · have hiff := hagree a hac
      by_cases ha1 : a ∈ 𝒟₁
      · have ha2 : a ∈ 𝒟₂ := hiff.mp ha1
        rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟₁ T R rev h1 ha1,
          canonicalTreeLoop_step_mem Φ 𝒞 𝒟₂ T R rev h1 ha2]
        have hc' : c ∉ insert a T ∪ R := by
          rw [Finset.mem_union, Finset.mem_insert]; push Not
          exact ⟨⟨Ne.symm hac, (Finset.notMem_union.mp hc).1⟩, (Finset.notMem_union.mp hc).2⟩
        exact mem_canonicalTreeLoop_visited_indep Φ 𝒞 𝒟₁ 𝒟₂ (insert a T) R (a :: rev) hc' hagree
      · have ha2 : a ∉ 𝒟₂ := fun h => ha1 (hiff.mpr h)
        rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₁ T R rev h1 ha1,
          canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ T R rev h1 ha2]
        have hc' : c ∉ T ∪ insert a R := by
          rw [Finset.mem_union, Finset.mem_insert]; push Not
          exact ⟨(Finset.notMem_union.mp hc).1, ⟨Ne.symm hac, (Finset.notMem_union.mp hc).2⟩⟩
        exact mem_canonicalTreeLoop_visited_indep Φ 𝒞 𝒟₁ 𝒟₂ T (insert a R) (a :: rev) hc' hagree
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₁ T R rev h1,
      canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₂ T R rev h1]
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt haC haR haT
  · exact card_sdiff_union_insert_lt haC haR haT

/-- Deferred-decision coordinate independence on `canonicalTreeState`: whether a nonroot
constraint `c ≠ c₀` is examined by Algorithm 1 does not depend on whether `c ∈ 𝒟`. -/
theorem mem_canonicalTree_union_rejected_indep (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ : Finset C)
    {c₀ c : C} (hne : c ≠ c₀) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂)) :
    c ∈ canonicalTree Φ 𝒞 c₀ 𝒟₁ ∪ canonicalRejected Φ 𝒞 c₀ 𝒟₁ ↔
      c ∈ canonicalTree Φ 𝒞 c₀ 𝒟₂ ∪ canonicalRejected Φ 𝒞 c₀ 𝒟₂ := by
  have hc : c ∉ ({c₀} : Finset C) ∪ ∅ := by simp [hne]
  exact mem_canonicalTreeLoop_visited_indep Φ 𝒞 𝒟₁ 𝒟₂ {c₀} ∅ [c₀] hc hagree

/-! ### 5. Single-Constraint Flip Coupling for Parity Routing -/

/-- Coupled-run agreement for two executions `canonicalTreeState Φ 𝒞 c₀ 𝒟₁` and
`canonicalTreeState Φ 𝒞 c₀ 𝒟₂` differing only at a single flipped constraint `c`,
tracked against a violation set `V_X`. -/
structure CanonicalTreeFlipCoupling (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (𝒟₁ 𝒟₂ V_X : Finset C) (c : C) : Prop where
  /-- Accepted $2$-trees agree on all constraints other than `c`. -/
  accepted_erase_eq :
    (canonicalTree Φ 𝒞 c₀ 𝒟₁).erase c = (canonicalTree Φ 𝒞 c₀ 𝒟₂).erase c
  /-- Membership of `c` in the accepted $2$-tree flips between the two runs. -/
  accepted_flip :
    c ∈ canonicalTree Φ 𝒞 c₀ 𝒟₁ ↔ c ∉ canonicalTree Φ 𝒞 c₀ 𝒟₂
  /-- Examined constraints inside `V_X` coincide between the two runs. -/
  visited_inter_eq :
    (canonicalTree Φ 𝒞 c₀ 𝒟₁ ∪ canonicalRejected Φ 𝒞 c₀ 𝒟₁) ∩ V_X =
      (canonicalTree Φ 𝒞 c₀ 𝒟₂ ∪ canonicalRejected Φ 𝒞 c₀ 𝒟₂) ∩ V_X
  /-- Chronological traces filtered to `V_X` coincide between the two runs. -/
  trace_filter_eq :
    (canonicalTrace Φ 𝒞 c₀ 𝒟₁).filter (fun x => decide (x ∈ V_X)) =
      (canonicalTrace Φ 𝒞 c₀ 𝒟₂).filter (fun x => decide (x ∈ V_X))

omit [LinearOrder C] in
private lemma union_insert_inter_eq {S₁ S₂ V_X : Finset C} (a : C)
    (h : S₁ ∩ V_X = S₂ ∩ V_X) : insert a S₁ ∩ V_X = insert a S₂ ∩ V_X := by
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim Or.inl (fun hm => Or.inr (hx.mp ⟨hm, h2⟩).1), h2⟩,
         fun ⟨h1, h2⟩ => ⟨h1.elim Or.inl (fun hm => Or.inr (hx.mpr ⟨hm, h2⟩).1), h2⟩⟩

omit [LinearOrder C] in
private lemma union_insert_notMem_inter_eq {S V_X : Finset C} {a : C} (ha : a ∉ V_X) :
    insert a S ∩ V_X = S ∩ V_X := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => ha (heq ▸ h2)), h2⟩,
         fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩

/-- Loop-level output relation for coupled flip runs. -/
private structure LoopFlipCoupling (V_X : Finset C) (c : C)
    (s₁ s₂ : CanonicalTreeState C) : Prop where
  accepted_erase_eq : s₁.accepted.erase c = s₂.accepted.erase c
  accepted_flip : c ∈ s₁.accepted ↔ c ∉ s₂.accepted
  visited_inter_eq : (s₁.accepted ∪ s₁.rejected) ∩ V_X = (s₂.accepted ∪ s₂.rejected) ∩ V_X
  revTrace_filter_eq :
    s₁.revTrace.filter (fun x => decide (x ∈ V_X)) =
      s₂.revTrace.filter (fun x => decide (x ∈ V_X))

/-- Post-flip coupling invariant on two partially executed loop states after `c` has been
processed with opposite accept/reject decisions. -/
private structure PostFlipInv (Φ : CSPFormula V Q C) (𝒞 V_X : Finset C) (c : C)
    (A₁ R₁ A₂ R₂ : Finset C) (rev₁ rev₂ : List C) : Prop where
  c_mem₁ : c ∈ A₁ ∪ R₁
  c_mem₂ : c ∈ A₂ ∪ R₂
  accepted_erase_eq : A₁.erase c = A₂.erase c
  accepted_flip : c ∈ A₁ ↔ c ∉ A₂
  visited_inter_eq : (A₁ ∪ R₁) ∩ V_X = (A₂ ∪ R₂) ∩ V_X
  revTrace_filter_eq :
    rev₁.filter (fun x => decide (x ∈ V_X)) = rev₂.filter (fun x => decide (x ∈ V_X))
  far : ∀ y ∈ V_X, y ∉ A₁ ∪ R₁ → ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y

omit [LinearOrder C] in
private lemma PostFlipInv.cand_iff {Φ : CSPFormula V Q C} {𝒞 V_X : Finset C} {c : C}
    {A₁ R₁ A₂ R₂ : Finset C} {rev₁ rev₂ : List C}
    (h : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂)
    {y : C} (hyV : y ∈ V_X) (hy1 : y ∉ A₁ ∪ R₁) :
    y ∈ distTwoCandidates Φ 𝒞 A₁ R₁ ↔ y ∈ distTwoCandidates Φ 𝒞 A₂ R₂ := by
  have hy2 : y ∉ A₂ ∪ R₂ := fun hmem =>
    hy1 (Finset.mem_inter.mp (h.visited_inter_eq ▸ Finset.mem_inter.mpr ⟨hmem, hyV⟩)).1
  have hyne : y ≠ c := fun heq => hy1 (heq ▸ h.c_mem₁)
  have hfar_y : ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y := h.far y hyV hy1
  have hnot_adj_c : ¬(Φ.depGraph 𝒞).Adj y c := fun hadj => hfar_y ⟨hyne.symm, Or.inl hadj.symm⟩
  have hnot_sq_c : ¬(sqGraph (Φ.depGraph 𝒞)).Adj y c := fun hsq => hfar_y hsq.symm
  rw [mem_distTwoCandidates_iff, mem_distTwoCandidates_iff]
  have hnot1 : y ∉ A₁ ∧ y ∉ R₁ := Finset.notMem_union.mp hy1
  have hnot2 : y ∉ A₂ ∧ y ∉ R₂ := Finset.notMem_union.mp hy2
  have hA_mem : ∀ u, u ≠ c → (u ∈ A₁ ↔ u ∈ A₂) := fun u hu => by
    have := Finset.ext_iff.mp h.accepted_erase_eq u
    simpa [Finset.mem_erase, hu] using this
  constructor
  · rintro ⟨hyC, _, _, hno1, ⟨u, huA1, hsq⟩⟩
    refine ⟨hyC, hnot2.2, hnot2.1, fun v hvA2 => ?_, ?_⟩
    · by_cases hvc : v = c
      · exact hvc ▸ hnot_adj_c
      · exact hno1 v ((hA_mem v hvc).mpr hvA2)
    · by_cases huc : u = c
      · exact absurd (huc ▸ hsq) hnot_sq_c
      · exact ⟨u, (hA_mem u huc).mp huA1, hsq⟩
  · rintro ⟨hyC, _, _, hno2, ⟨u, huA2, hsq⟩⟩
    refine ⟨hyC, hnot1.2, hnot1.1, fun v hvA1 => ?_, ?_⟩
    · by_cases hvc : v = c
      · exact hvc ▸ hnot_adj_c
      · exact hno2 v ((hA_mem v hvc).mp hvA1)
    · by_cases huc : u = c
      · exact absurd (huc ▸ hsq) hnot_sq_c
      · exact ⟨u, (hA_mem u huc).mpr huA2, hsq⟩

omit [LinearOrder C] in
private lemma PostFlipInv.step_both_accept {Φ : CSPFormula V Q C} {𝒞 V_X : Finset C} {c a : C}
    {A₁ R₁ A₂ R₂ : Finset C} {rev₁ rev₂ : List C}
    (h : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂) (haV : a ∈ V_X) (hane : a ≠ c) :
    PostFlipInv Φ 𝒞 V_X c (insert a A₁) R₁ (insert a A₂) R₂ (a :: rev₁) (a :: rev₂) where
  c_mem₁ := Finset.union_subset_union_left (Finset.subset_insert _ _) h.c_mem₁
  c_mem₂ := Finset.union_subset_union_left (Finset.subset_insert _ _) h.c_mem₂
  accepted_erase_eq := by
    rw [Finset.erase_insert_of_ne hane, Finset.erase_insert_of_ne hane, h.accepted_erase_eq]
  accepted_flip := by simp [Finset.mem_insert, hane.symm, h.accepted_flip]
  visited_inter_eq := by
    rw [Finset.insert_union, Finset.insert_union]
    exact union_insert_inter_eq a h.visited_inter_eq
  revTrace_filter_eq := by simp [haV, h.revTrace_filter_eq]
  far y hyV hy := h.far y hyV fun hm =>
    hy (Finset.union_subset_union_left (Finset.subset_insert _ _) hm)

omit [LinearOrder C] in
private lemma PostFlipInv.step_both_reject {Φ : CSPFormula V Q C} {𝒞 V_X : Finset C} {c a : C}
    {A₁ R₁ A₂ R₂ : Finset C} {rev₁ rev₂ : List C}
    (h : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂) (haV : a ∈ V_X) :
    PostFlipInv Φ 𝒞 V_X c A₁ (insert a R₁) A₂ (insert a R₂) (a :: rev₁) (a :: rev₂) where
  c_mem₁ := Finset.union_subset_union_right (Finset.subset_insert _ _) h.c_mem₁
  c_mem₂ := Finset.union_subset_union_right (Finset.subset_insert _ _) h.c_mem₂
  accepted_erase_eq := h.accepted_erase_eq
  accepted_flip := h.accepted_flip
  visited_inter_eq := by
    rw [Finset.union_insert, Finset.union_insert]
    exact union_insert_inter_eq a h.visited_inter_eq
  revTrace_filter_eq := by simp [haV, h.revTrace_filter_eq]
  far y hyV hy := h.far y hyV fun hm =>
    hy (Finset.union_subset_union_right (Finset.subset_insert _ _) hm)

omit [LinearOrder C] in
private lemma PostFlipInv.step_left_reject {Φ : CSPFormula V Q C} {𝒞 V_X : Finset C} {c a : C}
    {A₁ R₁ A₂ R₂ : Finset C} {rev₁ rev₂ : List C}
    (h : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂) (haV : a ∉ V_X) :
    PostFlipInv Φ 𝒞 V_X c A₁ (insert a R₁) A₂ R₂ (a :: rev₁) rev₂ where
  c_mem₁ := Finset.union_subset_union_right (Finset.subset_insert _ _) h.c_mem₁
  c_mem₂ := h.c_mem₂
  accepted_erase_eq := h.accepted_erase_eq
  accepted_flip := h.accepted_flip
  visited_inter_eq := by
    rw [Finset.union_insert, union_insert_notMem_inter_eq haV]
    exact h.visited_inter_eq
  revTrace_filter_eq := by simp [haV, h.revTrace_filter_eq]
  far y hyV hy := h.far y hyV fun hm =>
    hy (Finset.union_subset_union_right (Finset.subset_insert _ _) hm)

omit [LinearOrder C] in
private lemma PostFlipInv.step_right_reject {Φ : CSPFormula V Q C} {𝒞 V_X : Finset C} {c a : C}
    {A₁ R₁ A₂ R₂ : Finset C} {rev₁ rev₂ : List C}
    (h : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂) (haV : a ∉ V_X) :
    PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ (insert a R₂) rev₁ (a :: rev₂) where
  c_mem₁ := h.c_mem₁
  c_mem₂ := Finset.union_subset_union_right (Finset.subset_insert _ _) h.c_mem₂
  accepted_erase_eq := h.accepted_erase_eq
  accepted_flip := h.accepted_flip
  visited_inter_eq := by
    rw [Finset.union_insert, union_insert_notMem_inter_eq haV]
    exact h.visited_inter_eq
  revTrace_filter_eq := by simp [haV, h.revTrace_filter_eq]
  far := h.far

omit [LinearOrder C] in
private lemma PostFlipInv.cand_right_mem_left {Φ : CSPFormula V Q C} {𝒞 V_X : Finset C} {c : C}
    {A₁ R₁ A₂ R₂ : Finset C} {rev₁ rev₂ : List C}
    (h : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂)
    {y : C} (hy_cand : y ∈ distTwoCandidates Φ 𝒞 A₂ R₂) (hyV : y ∈ V_X) :
    y ∈ distTwoCandidates Φ 𝒞 A₁ R₁ := by
  rcases (mem_distTwoCandidates_iff Φ 𝒞 A₂ R₂ y).mp hy_cand with ⟨_, hyR, hyT, _, _⟩
  have hy_not1 : y ∉ A₁ ∪ R₁ := fun hm =>
    Finset.notMem_union.mpr ⟨hyT, hyR⟩
      (Finset.mem_inter.mp (h.visited_inter_eq ▸ Finset.mem_inter.mpr ⟨hm, hyV⟩)).1
  exact (h.cand_iff hyV hy_not1).mpr hy_cand

/-- **Post-flip coupling lemma**: once the flipped constraint `c` has been processed in both runs
and every remaining `y ∈ V_X` outside `A₁ ∪ R₁` has `dist_{G(𝒞)}(c, y) > 2`, the two runs accept
the same remaining constraints and record the exact same subsequence of `V_X`-elements. -/
private lemma canonicalTreeLoop_post_flip_coupling
    (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ V_X : Finset C) (c : C)
    (hD1 : 𝒟₁ ⊆ V_X) (hD2 : 𝒟₂ ⊆ V_X) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂))
    (A₁ R₁ A₂ R₂ : Finset C) (rev₁ rev₂ : List C)
    (hinv : PostFlipInv Φ 𝒞 V_X c A₁ R₁ A₂ R₂ rev₁ rev₂) :
    LoopFlipCoupling V_X c
      (canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ R₁ rev₁) (canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ R₂ rev₂) := by
  by_cases h1 : (distTwoCandidates Φ 𝒞 A₁ R₁).Nonempty
  · set a₁ := (distTwoCandidates Φ 𝒞 A₁ R₁).min' h1 with ha₁_def
    have ha₁_cand : a₁ ∈ distTwoCandidates Φ 𝒞 A₁ R₁ := Finset.min'_mem _ h1
    rcases (mem_distTwoCandidates_iff Φ 𝒞 A₁ R₁ a₁).mp ha₁_cand with ⟨ha₁C, ha₁R, ha₁T, _, _⟩
    by_cases ha₁V : a₁ ∈ V_X
    · have ha₁_not1 : a₁ ∉ A₁ ∪ R₁ := Finset.notMem_union.mpr ⟨ha₁T, ha₁R⟩
      have ha₁_cand2 : a₁ ∈ distTwoCandidates Φ 𝒞 A₂ R₂ := (hinv.cand_iff ha₁V ha₁_not1).mp ha₁_cand
      have h2 : (distTwoCandidates Φ 𝒞 A₂ R₂).Nonempty := ⟨a₁, ha₁_cand2⟩
      set a₂ := (distTwoCandidates Φ 𝒞 A₂ R₂).min' h2 with ha₂_def
      have ha₂_cand : a₂ ∈ distTwoCandidates Φ 𝒞 A₂ R₂ := Finset.min'_mem _ h2
      rcases (mem_distTwoCandidates_iff Φ 𝒞 A₂ R₂ a₂).mp ha₂_cand with ⟨ha₂C, ha₂R, ha₂T, _, _⟩
      by_cases ha₂V : a₂ ∈ V_X
      · have heq_a : a₁ = a₂ := le_antisymm
          (Finset.min'_le _ a₂ (hinv.cand_right_mem_left ha₂_cand ha₂V))
          (Finset.min'_le _ a₁ ha₁_cand2)
        have ha_ne_c : a₁ ≠ c := fun h => ha₁_not1 (h ▸ hinv.c_mem₁)
        by_cases haD1 : a₁ ∈ 𝒟₁
        · have haD2 : a₂ ∈ 𝒟₂ := heq_a ▸ (hagree a₁ ha_ne_c).mp haD1
          rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟₁ A₁ R₁ rev₁ h1 haD1,
            canonicalTreeLoop_step_mem Φ 𝒞 𝒟₂ A₂ R₂ rev₂ h2 haD2,
            ← ha₁_def, ← ha₂_def, ← heq_a]
          exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
            (insert a₁ A₁) R₁ (insert a₁ A₂) R₂ (a₁ :: rev₁) (a₁ :: rev₂)
            (hinv.step_both_accept ha₁V ha_ne_c)
        · have haD2 : a₂ ∉ 𝒟₂ := heq_a ▸ fun h => haD1 ((hagree a₁ ha_ne_c).mpr h)
          rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₁ A₁ R₁ rev₁ h1 haD1,
            canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ A₂ R₂ rev₂ h2 haD2,
            ← ha₁_def, ← ha₂_def, ← heq_a]
          exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
            A₁ (insert a₁ R₁) A₂ (insert a₁ R₂) (a₁ :: rev₁) (a₁ :: rev₂)
            (hinv.step_both_reject ha₁V)
      · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ A₂ R₂ rev₂ h2 (fun h => ha₂V (hD2 h))]
        exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
          A₁ R₁ A₂ (insert a₂ R₂) rev₁ (a₂ :: rev₂) (hinv.step_right_reject ha₂V)
    · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₁ A₁ R₁ rev₁ h1 (fun h => ha₁V (hD1 h))]
      exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
        A₁ (insert a₁ R₁) A₂ R₂ (a₁ :: rev₁) rev₂ (hinv.step_left_reject ha₁V)
  · by_cases h2 : (distTwoCandidates Φ 𝒞 A₂ R₂).Nonempty
    · set a₂ := (distTwoCandidates Φ 𝒞 A₂ R₂).min' h2
      have ha₂_cand : a₂ ∈ distTwoCandidates Φ 𝒞 A₂ R₂ := Finset.min'_mem _ h2
      rcases (mem_distTwoCandidates_iff Φ 𝒞 A₂ R₂ a₂).mp ha₂_cand with ⟨ha₂C, ha₂R, ha₂T, _, _⟩
      by_cases ha₂V : a₂ ∈ V_X
      · exact absurd ⟨a₂, hinv.cand_right_mem_left ha₂_cand ha₂V⟩ h1
      · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ A₂ R₂ rev₂ h2 (fun h => ha₂V (hD2 h))]
        exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
          A₁ R₁ A₂ (insert a₂ R₂) rev₁ (a₂ :: rev₂) (hinv.step_right_reject ha₂V)
    · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₁ A₁ R₁ rev₁ h1,
        canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₂ A₂ R₂ rev₂ h2]
      exact ⟨hinv.accepted_erase_eq, hinv.accepted_flip,
        hinv.visited_inter_eq, hinv.revTrace_filter_eq⟩
termination_by (𝒞 \ (A₁ ∪ R₁)).card + (𝒞 \ (A₂ ∪ R₂)).card
decreasing_by
  · exact Nat.add_lt_add (card_sdiff_insert_union_lt ha₁C ha₁R ha₁T)
      (by have h := card_sdiff_insert_union_lt ha₂C ha₂R ha₂T; rwa [← heq_a] at h)
  · exact Nat.add_lt_add (card_sdiff_union_insert_lt ha₁C ha₁R ha₁T)
      (by have h := card_sdiff_union_insert_lt ha₂C ha₂R ha₂T; rwa [← heq_a] at h)
  · exact Nat.add_lt_add_left (card_sdiff_union_insert_lt ha₂C ha₂R ha₂T) _
  · exact Nat.add_lt_add_right (card_sdiff_union_insert_lt ha₁C ha₁R ha₁T) _
  · exact Nat.add_lt_add_left (card_sdiff_union_insert_lt ha₂C ha₂R ha₂T) _

/-- Every constraint newly visited after state `(A, R, rev)` appears in a suffix appended to
`rev.reverse` in the final chronological trace. -/
private lemma canonicalTreeLoop_trace_prefix (Φ : CSPFormula V Q C) (𝒞 𝒟 A R : Finset C)
    (rev : List C) :
    ∃ suf : List C,
      (canonicalTreeLoop Φ 𝒞 𝒟 A R rev).revTrace.reverse = rev.reverse ++ suf ∧
      ∀ x, x ∈ (canonicalTreeLoop Φ 𝒞 𝒟 A R rev).accepted ∪
        (canonicalTreeLoop Φ 𝒞 𝒟 A R rev).rejected → x ∉ A ∪ R → x ∈ suf := by
  by_cases hne : (distTwoCandidates Φ 𝒞 A R).Nonempty
  · set b := (distTwoCandidates Φ 𝒞 A R).min' hne
    rcases (mem_distTwoCandidates_iff Φ 𝒞 A R b).mp (Finset.min'_mem _ hne) with
      ⟨hbC, hbR, hbT, _, _⟩
    by_cases hbD : b ∈ 𝒟
    · rw [canonicalTreeLoop_step_mem Φ 𝒞 𝒟 A R rev hne hbD]
      obtain ⟨suf, hrev_suf, hmem_suf⟩ :=
        canonicalTreeLoop_trace_prefix Φ 𝒞 𝒟 (insert b A) R (b :: rev)
      refine ⟨b :: suf, ?_, fun x hx hnot => ?_⟩
      · rw [hrev_suf, List.reverse_cons, List.append_assoc]; rfl
      · by_cases hxb : x = b
        · exact hxb ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem b (hmem_suf x hx fun hm => hnot ?_)
          rw [Finset.insert_union, Finset.mem_insert] at hm
          exact hm.resolve_left hxb
    · rw [canonicalTreeLoop_step_notMem Φ 𝒞 𝒟 A R rev hne hbD]
      obtain ⟨suf, hrev_suf, hmem_suf⟩ :=
        canonicalTreeLoop_trace_prefix Φ 𝒞 𝒟 A (insert b R) (b :: rev)
      refine ⟨b :: suf, ?_, fun x hx hnot => ?_⟩
      · rw [hrev_suf, List.reverse_cons, List.append_assoc]; rfl
      · by_cases hxb : x = b
        · exact hxb ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem b (hmem_suf x hx fun hm => hnot ?_)
          rw [Finset.union_insert, Finset.mem_insert] at hm
          exact hm.resolve_left hxb
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟 A R rev hne]
    exact ⟨[], by simp, fun _ hx hnot => absurd hx hnot⟩
termination_by (𝒞 \ (A ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hbC hbR hbT
  · exact card_sdiff_union_insert_lt hbC hbR hbT

/-- Handoff at the flip step `a = c` from `canonicalTreeLoop_pre_flip_coupling` to
`canonicalTreeLoop_post_flip_coupling`. -/
private lemma pre_flip_handoff (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ V_X : Finset C) (c : C)
    (hD1 : 𝒟₁ ⊆ V_X) (hD2 : 𝒟₂ ⊆ V_X)
    (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂)) (hc_flipD : c ∈ 𝒟₁ ↔ c ∉ 𝒟₂)
    (A R : Finset C) (rev : List C) (h1 : (distTwoCandidates Φ 𝒞 A R).Nonempty)
    (heq : (distTwoCandidates Φ 𝒞 A R).min' h1 = c)
    (hfar_trace : ∀ y ∈ V_X,
      (∃ L₁ L₂ : List C,
        (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).revTrace.reverse = L₁ ++ c :: L₂ ∧ y ∈ L₂) →
      ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y)
    (hVX_in_final :
      V_X ⊆ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).accepted ∪
        (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).rejected) :
    LoopFlipCoupling V_X c
      (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev) (canonicalTreeLoop Φ 𝒞 𝒟₂ A R rev) := by
  have hc_cand : c ∈ distTwoCandidates Φ 𝒞 A R := heq ▸ Finset.min'_mem _ h1
  rcases (mem_distTwoCandidates_iff Φ 𝒞 A R c).mp hc_cand with ⟨_, _, hcT, _, _⟩
  by_cases hcD1 : c ∈ 𝒟₁
  · have hcD2 : c ∉ 𝒟₂ := hc_flipD.mp hcD1
    have hstep1 := canonicalTreeLoop_step_mem Φ 𝒞 𝒟₁ A R rev h1 (heq.symm ▸ hcD1)
    have hstep2 := canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ A R rev h1 (heq.symm ▸ hcD2)
    rw [heq] at hstep1 hstep2
    obtain ⟨suf, hrev_suf, hmem_suf⟩ :=
      canonicalTreeLoop_trace_prefix Φ 𝒞 𝒟₁ (insert c A) R (c :: rev)
    have hfar_post : ∀ y ∈ V_X, y ∉ insert c A ∪ R → ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y := by
      intro y hyV hynot
      have hyfin := hVX_in_final hyV
      rw [hstep1] at hyfin
      refine hfar_trace y hyV ⟨rev.reverse, suf, ?_, hmem_suf y hyfin hynot⟩
      rw [hstep1, hrev_suf, List.reverse_cons, List.append_assoc]; rfl
    rw [hstep1, hstep2]
    exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
      (insert c A) R A (insert c R) (c :: rev) (c :: rev)
      ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        by rw [Finset.erase_insert hcT, Finset.erase_eq_of_notMem hcT],
        by simp [hcT], by rw [Finset.insert_union, Finset.union_insert], rfl, hfar_post⟩
  · have hcD2 : c ∈ 𝒟₂ := not_not.mp fun h => hcD1 (hc_flipD.mpr h)
    have hstep1 := canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₁ A R rev h1 (heq.symm ▸ hcD1)
    have hstep2 := canonicalTreeLoop_step_mem Φ 𝒞 𝒟₂ A R rev h1 (heq.symm ▸ hcD2)
    rw [heq] at hstep1 hstep2
    obtain ⟨suf, hrev_suf, hmem_suf⟩ :=
      canonicalTreeLoop_trace_prefix Φ 𝒞 𝒟₁ A (insert c R) (c :: rev)
    have hfar_post : ∀ y ∈ V_X, y ∉ A ∪ insert c R → ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y := by
      intro y hyV hynot
      have hyfin := hVX_in_final hyV
      rw [hstep1] at hyfin
      refine hfar_trace y hyV ⟨rev.reverse, suf, ?_, hmem_suf y hyfin hynot⟩
      rw [hstep1, hrev_suf, List.reverse_cons, List.append_assoc]; rfl
    rw [hstep1, hstep2]
    exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
      A (insert c R) (insert c A) R (c :: rev) (c :: rev)
      ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        by rw [Finset.erase_insert hcT, Finset.erase_eq_of_notMem hcT],
        by simp [hcT], by rw [Finset.union_insert, Finset.insert_union], rfl, hfar_post⟩

/-- **Pre-flip coupling lemma**: runs on `𝒟₁` and `𝒟₂` stay identical until `c` is selected,
then hand off to `canonicalTreeLoop_post_flip_coupling`. -/
private lemma canonicalTreeLoop_pre_flip_coupling
    (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ V_X : Finset C) (c : C)
    (hD1 : 𝒟₁ ⊆ V_X) (hD2 : 𝒟₂ ⊆ V_X)
    (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂))
    (hc_flipD : c ∈ 𝒟₁ ↔ c ∉ 𝒟₂)
    (A R : Finset C) (rev : List C) (hc_not : c ∉ A ∪ R)
    (hfar_trace : ∀ y ∈ V_X,
      (∃ L₁ L₂ : List C,
        (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).revTrace.reverse = L₁ ++ c :: L₂ ∧ y ∈ L₂) →
      ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y)
    (hc_in_final :
      c ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).accepted ∪
        (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).rejected)
    (hVX_in_final :
      V_X ⊆ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).accepted ∪
        (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).rejected) :
    LoopFlipCoupling V_X c
      (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev) (canonicalTreeLoop Φ 𝒞 𝒟₂ A R rev) := by
  by_cases h1 : (distTwoCandidates Φ 𝒞 A R).Nonempty
  · set a := (distTwoCandidates Φ 𝒞 A R).min' h1
    rcases (mem_distTwoCandidates_iff Φ 𝒞 A R a).mp (Finset.min'_mem _ h1) with
      ⟨haC, haR, haT, _, _⟩
    by_cases hac : a = c
    · exact pre_flip_handoff Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree hc_flipD A R rev h1 hac
        hfar_trace hVX_in_final
    · by_cases haD1 : a ∈ 𝒟₁
      · have haD2 : a ∈ 𝒟₂ := (hagree a hac).mp haD1
        have hstep1 := canonicalTreeLoop_step_mem Φ 𝒞 𝒟₁ A R rev h1 haD1
        have hstep2 := canonicalTreeLoop_step_mem Φ 𝒞 𝒟₂ A R rev h1 haD2
        rw [hstep1, hstep2]
        exact canonicalTreeLoop_pre_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree hc_flipD
          (insert a A) R (a :: rev)
          (by
            simp only [Finset.mem_union, Finset.mem_insert, not_or] at hc_not ⊢
            exact ⟨⟨Ne.symm hac, hc_not.1⟩, hc_not.2⟩)
          (fun y hyV hex => hfar_trace y hyV (hstep1.symm ▸ hex))
          (hstep1 ▸ hc_in_final) (hstep1 ▸ hVX_in_final)
      · have haD2 : a ∉ 𝒟₂ := fun h => haD1 ((hagree a hac).mpr h)
        have hstep1 := canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₁ A R rev h1 haD1
        have hstep2 := canonicalTreeLoop_step_notMem Φ 𝒞 𝒟₂ A R rev h1 haD2
        rw [hstep1, hstep2]
        exact canonicalTreeLoop_pre_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree hc_flipD
          A (insert a R) (a :: rev)
          (by
            simp only [Finset.mem_union, Finset.mem_insert, not_or] at hc_not ⊢
            exact ⟨hc_not.1, Ne.symm hac, hc_not.2⟩)
          (fun y hyV hex => hfar_trace y hyV (hstep1.symm ▸ hex))
          (hstep1 ▸ hc_in_final) (hstep1 ▸ hVX_in_final)
  · rw [canonicalTreeLoop_of_not_nonempty Φ 𝒞 𝒟₁ A R rev h1] at hc_in_final
    exact absurd hc_in_final hc_not
termination_by (𝒞 \ (A ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt haC haR haT
  · exact card_sdiff_union_insert_lt haC haR haT

/-- **Single-constraint flip coupling for Algorithm 1**: if `𝒟₁, 𝒟₂ ⊆ V_X` differ only at a
nonroot constraint `c ≠ c₀` that is examined during the run on `𝒟₁`, every element of `V_X` is
examined in the run on `𝒟₁`, and every `y ∈ V_X` appearing strictly after `c` in
`canonicalTrace Φ 𝒞 c₀ 𝒟₁` has distance `> 2` from `c` in `G(𝒞)`, then the two runs agree
everywhere outside `c` in the accepted tree, flip `c`, examine the same subset of `V_X`, and
produce the identical `V_X`-filtered chronological trace. -/
theorem canonicalTreeState_flip_coupling (Φ : CSPFormula V Q C) {𝒞 𝒟₁ 𝒟₂ V_X : Finset C}
    {c₀ c : C} (hc_ne : c ≠ c₀)
    (hD1 : 𝒟₁ ⊆ V_X) (hD2 : 𝒟₂ ⊆ V_X)
    (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂))
    (hc_flipD : c ∈ 𝒟₁ ↔ c ∉ 𝒟₂)
    (hfar_trace : ∀ y ∈ V_X,
      (∃ L₁ L₂ : List C, canonicalTrace Φ 𝒞 c₀ 𝒟₁ = L₁ ++ c :: L₂ ∧ y ∈ L₂) →
      ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y)
    (hc_in_final : c ∈ canonicalTree Φ 𝒞 c₀ 𝒟₁ ∪ canonicalRejected Φ 𝒞 c₀ 𝒟₁)
    (hVX_in_final : V_X ⊆ canonicalTree Φ 𝒞 c₀ 𝒟₁ ∪ canonicalRejected Φ 𝒞 c₀ 𝒟₁) :
    CanonicalTreeFlipCoupling Φ 𝒞 c₀ 𝒟₁ 𝒟₂ V_X c := by
  have hcoup := canonicalTreeLoop_pre_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree hc_flipD
    {c₀} ∅ [c₀] (by simp [hc_ne]) hfar_trace hc_in_final hVX_in_final
  refine ⟨hcoup.accepted_erase_eq, hcoup.accepted_flip, hcoup.visited_inter_eq, ?_⟩
  unfold canonicalTrace
  rw [List.filter_reverse, List.filter_reverse]
  exact congrArg List.reverse hcoup.revTrace_filter_eq

end CanonicalTwoTree

end Papers.arxiv_2608_08616
