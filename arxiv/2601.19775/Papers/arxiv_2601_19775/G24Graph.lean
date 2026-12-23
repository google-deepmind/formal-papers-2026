module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source paper attribution (adapted work):
   Adapted from: Beth Bjorkman, Sean English, Johnathan Koch, "Cost-Benefit Analysis for PMU
   Placement in Power Grids", arXiv:2601.19775v1, https://arxiv.org/abs/2601.19775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: finite counterexample
   construction and formal refutation of the Section 4 conjecture in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The 24-Vertex Counterexample Graph `g24Graph` (`arXiv:2601.19775v1`, Section 4)

Constructs the explicit 24-vertex connected simple graph `g24Graph : SimpleGraph (Fin 24)` of
minimum degree `4` (`Hub + AG(2, 3) + 2 parallel-class guards`) and certifies its observability
invariants under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `g24Graph_connected : g24Graph.Connected`
- `g24Graph_four_le_degree : ∀ v : Fin 24, 4 ≤ g24Graph.degree v`
- `g24Graph_powerDomMaxObs_one : g24Graph.powerDomMaxObs 1 = 15`
- `g24Graph_powerDomMaxObs_two : g24Graph.powerDomMaxObs 2 = 18`
- `g24Graph_powerDomMaxObs_three : g24Graph.powerDomMaxObs 3 = 24`
- `g24Graph_powerDomNumber : g24Graph.powerDomNumber = 3`
- `g24Graph_marginalObs_two : marginalObs g24Graph 2 = 3`

See `Papers.arxiv_2601_19775.Section4Refutation` for the proof that `g24Graph.minFortNumber = 6`
and the resulting refutations of `SimpleGraph.LargeMinFortMarginalObsConjecture` and the
unconditional Section 4 `β`-best threshold.
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

section G24Helpers

variable {V : Type*}

private lemma g24_disjoint_zeroForcingStep_of_isFort {G : SimpleGraph V} {B F : Set V}
    (hF : G.IsFort F) (hdisj : Disjoint B F) :
    Disjoint (G.zeroForcingStep B) F := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro v hv hvF
  rw [G.mem_zeroForcingStep] at hv
  rcases hv with hvB | ⟨u, huB, _, huv, huniq⟩
  · exact hdisj hvB hvF
  · have huF : u ∉ F := hdisj huB
    obtain ⟨z, hzF, hzv, huz⟩ := hF.exists_ne_adj huF hvF huv
    have hzB : z ∉ B := fun hzB ↦ hdisj hzB hzF
    exact hzv (huniq z huz hzB)

private lemma g24_disjoint_powerDomClosure_of_isFort {G : SimpleGraph V} {S F : Set V}
    (hF : G.IsFort F) (hdisj : Disjoint (G.setClosedNeighborSet S) F) :
    Disjoint (G.powerDomClosure S) F := by
  rw [G.powerDomClosure_eq_iUnion, Set.disjoint_iUnion_left]
  intro n
  induction n with
  | zero =>
    rw [G.powerDomStep_zero]
    exact hdisj
  | succ k ih =>
    rw [G.powerDomStep_succ]
    exact g24_disjoint_zeroForcingStep_of_isFort hF ih

private lemma g24_ncard_powerDomClosure_add_le_of_isFort [Fintype V] {G : SimpleGraph V}
    {S F : Set V} (hF : G.IsFort F) (hdisj : Disjoint (G.setClosedNeighborSet S) F) :
    (G.powerDomClosure S).ncard + F.ncard ≤ Fintype.card V := by
  have hcl := g24_disjoint_powerDomClosure_of_isFort hF hdisj
  have hunion : (G.powerDomClosure S ∪ F).ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ (G.powerDomClosure S ∪ F)) (Set.toFinite Set.univ)
  rwa [Set.ncard_union_eq hcl (Set.toFinite _) (Set.toFinite _)] at hunion

private lemma g24_le_powerDomMaxObs_of_card_eq [Finite V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} (hcard : S.card = k) :
    (G.powerDomClosure (S : Set V)).ncard ≤ G.powerDomMaxObs k := by
  subst hcard
  exact G.ncard_powerDomClosure_le_powerDomMaxObs S

private lemma g24_powerDomMaxObs_le_of_forall {G : SimpleGraph V} {k M : ℕ}
    (hM : ∀ S : Finset V, S.card = k → (G.powerDomClosure (S : Set V)).ncard ≤ M) :
    G.powerDomMaxObs k ≤ M := by
  rw [G.powerDomMaxObs_def]
  by_cases hne : {m : ℕ | ∃ S : Finset V, S.card = k ∧
      (G.powerDomClosure (S : Set V)).ncard = m}.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨S, hcard, rfl⟩
    exact hM S hcard
  · classical
    rw [Set.not_nonempty_iff_eq_empty.mp hne,
      Nat.sSup_def (s := (∅ : Set ℕ)) ⟨0, fun _ h ↦ False.elim h⟩]
    exact (Nat.find_min' _ (m := 0) (fun _ h ↦ False.elim h)).trans (Nat.zero_le M)

private lemma g24_le_powerDomNumber_of_forall {G : SimpleGraph V} {k : ℕ}
    (h : ∀ S : Set V, G.IsPowerDominatingSet S → k ≤ S.ncard) :
    k ≤ G.powerDomNumber := by
  rw [G.powerDomNumber_def]
  by_cases hne : {m : ℕ | ∃ S : Set V, G.IsPowerDominatingSet S ∧ S.ncard = m}.Nonempty
  · exact le_csInf hne (fun _ ⟨S, hS, hm⟩ ↦ hm ▸ h S hS)
  · exfalso
    exact hne ⟨(Set.univ : Set V).ncard, Set.univ, G.isPowerDominatingSet_univ, rfl⟩

end G24Helpers

/-! ### 1. Definition of `g24Graph`, Adjacency Lists, Connectivity, and Degrees -/

/-- 24-bit adjacency mask for each vertex of `g24Graph`:
- `0`: hub `s` adjacent to the 12 lines `1..12` and 2 guards `22, 23` (degree 14).
- `1..12`: the 12 lines of `AG(2, 3)` (`1..3` in parallel class 0, `4..6` in class 1,
  `7..9` in class 2, `10..12` in class 3).
- `13..21`: the 9 points of `AG(2, 3)` (degree 4 each).
- `22, 23`: parallel-class guards `t₀` (adjacent to `0, 1, 2, 3`) and `t₁` (adjacent to `0, 4, 5,
  6`). -/
@[expose] def g24AdjMask (v : Fin 24) : ℕ :=
  match v.val with
  | 0  => 12591102
  | 1  => 4251649
  | 2  => 4653057
  | 3  => 7864321
  | 4  => 8986625
  | 5  => 9584641
  | 6  => 10780673
  | 7  => 2236417
  | 8  => 802817
  | 9  => 1146881
  | 10 => 1318913
  | 11 => 2179073
  | 12 => 688129
  | 13 => 1170
  | 14 => 2338
  | 15 => 4674
  | 16 => 2580
  | 17 => 4260
  | 18 => 1348
  | 19 => 4376
  | 20 => 1576
  | 21 => 2248
  | 22 => 15
  | 23 => 113
  | _  => 0

/-- Explicit sorted adjacency list for each vertex of `g24Graph`. -/
@[expose] def g24AdjList (v : Fin 24) : List (Fin 24) :=
  match v.val with
  | 0  => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23]
  | 1  => [0, 13, 14, 15, 22]
  | 2  => [0, 16, 17, 18, 22]
  | 3  => [0, 19, 20, 21, 22]
  | 4  => [0, 13, 16, 19, 23]
  | 5  => [0, 14, 17, 20, 23]
  | 6  => [0, 15, 18, 21, 23]
  | 7  => [0, 13, 17, 21]
  | 8  => [0, 14, 18, 19]
  | 9  => [0, 15, 16, 20]
  | 10 => [0, 13, 18, 20]
  | 11 => [0, 14, 16, 21]
  | 12 => [0, 15, 17, 19]
  | 13 => [1, 4, 7, 10]
  | 14 => [1, 5, 8, 11]
  | 15 => [1, 6, 9, 12]
  | 16 => [2, 4, 9, 11]
  | 17 => [2, 5, 7, 12]
  | 18 => [2, 6, 8, 10]
  | 19 => [3, 4, 8, 12]
  | 20 => [3, 5, 9, 10]
  | 21 => [3, 6, 7, 11]
  | 22 => [0, 1, 2, 3]
  | 23 => [0, 4, 5, 6]
  | _  => []

/-- 24-bit closed neighborhood mask `N[v]` for each vertex `v` of `g24Graph`. -/
@[expose] def g24ClosedMask (v : Fin 24) : ℕ :=
  g24AdjMask v ||| (1 <<< v.val)

/-- The 24-vertex connected counterexample graph `g24Graph` (`Hub + AG(2, 3) + 2 guards`). -/
@[expose] def g24Graph : SimpleGraph (Fin 24) where
  Adj u v := (g24AdjMask u).testBit v.val = true
  symm := ⟨by
    have h : ∀ u v : Fin 24, (g24AdjMask u).testBit v.val = true →
        (g24AdjMask v).testBit u.val = true := by decide
    exact fun u v ↦ h u v⟩
  loopless := ⟨by
    have h : ∀ u : Fin 24, (g24AdjMask u).testBit u.val ≠ true := by decide
    exact fun u ↦ h u⟩

instance : DecidableRel g24Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((g24AdjMask u).testBit v.val = true))

/-- Adjacency in `g24Graph` agrees with membership in `g24AdjList`. -/
theorem g24Graph_adj_iff_mem_adjList (u v : Fin 24) : g24Graph.Adj u v ↔ v ∈ g24AdjList u := by
  decide +revert

/-- Every `g24AdjList u` is duplicate-free. -/
theorem g24AdjList_nodup (u : Fin 24) : (g24AdjList u).Nodup := by
  decide +revert

private def viaZero (v : Fin 24) : Fin 24 :=
  if v.val < 13 then 0
  else if v.val < 16 then 1
  else if v.val < 19 then 2
  else if v.val < 22 then 3
  else 0

private lemma g24Graph_reachable_zero (v : Fin 24) : g24Graph.Reachable 0 v := by
  by_cases h0 : v = 0
  · subst h0
    exact SimpleGraph.Reachable.refl 0
  · by_cases hadj : g24Graph.Adj 0 v
    · exact hadj.reachable
    · have h1 : ∀ w : Fin 24, w ≠ 0 → ¬ g24Graph.Adj 0 w → g24Graph.Adj 0 (viaZero w) := by decide
      have h2 : ∀ w : Fin 24, w ≠ 0 → ¬ g24Graph.Adj 0 w → g24Graph.Adj (viaZero w) w := by decide
      exact (h1 v h0 hadj).reachable.trans (h2 v h0 hadj).reachable

/-- `g24Graph` is connected (every vertex lies at distance at most `2` from the hub `0`). -/
theorem g24Graph_connected : g24Graph.Connected :=
  ⟨fun u v ↦ (g24Graph_reachable_zero u).symm.trans (g24Graph_reachable_zero v)⟩

/-- The degree of each vertex `v` in `g24Graph` equals `(g24AdjList v).length`. -/
theorem g24Graph_degree_eq (v : Fin 24) : g24Graph.degree v = (g24AdjList v).length := by
  have hnf : g24Graph.neighborFinset v = (g24AdjList v).toFinset := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, g24Graph_adj_iff_mem_adjList]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
    List.toFinset_card_of_nodup (g24AdjList_nodup v)]

/-- Every vertex of `g24Graph` has degree at least `4`. -/
theorem g24Graph_four_le_degree (v : Fin 24) : 4 ≤ g24Graph.degree v := by
  rw [g24Graph_degree_eq]
  have h : ∀ w : Fin 24, 4 ≤ (g24AdjList w).length := by decide
  exact h v

/-- Vertex `7` attains the minimum degree `4` in `g24Graph`. -/
theorem g24Graph_degree_seven : g24Graph.degree 7 = 4 := by
  rw [g24Graph_degree_eq]
  decide

/-! ### 2. Bitmask Fort Representation and Proof-Carrying Soundness -/

/-- Vertex subset of `Fin 24` decoded from a 24-bit natural number mask `M`. -/
@[expose] def g24MaskToSet (M : ℕ) : Set (Fin 24) :=
  {v : Fin 24 | M.testBit v.val = true}

/-- Number of neighbors of `x` in `g24Graph` whose bit is set in `M`. -/
@[expose] def g24NbrCount (x : Fin 24) (M : ℕ) : ℕ :=
  (g24AdjList x).countP (fun y ↦ M.testBit y.val)

/-- Number of vertices of `Fin 24` whose bit is set in `M`. -/
@[expose] def g24MaskCard (M : ℕ) : ℕ :=
  (List.finRange 24).countP (fun v ↦ M.testBit v.val)

/-- Computable kernel verifier certifying that bitmask `M` represents a fort of `g24Graph`. -/
@[expose] def g24IsFortMask (M : ℕ) : Bool :=
  (List.finRange 24).any (fun v ↦ M.testBit v.val) &&
    (List.finRange 24).all (fun x ↦ M.testBit x.val || g24NbrCount x M != 1)

private lemma exists_ne_mem_of_nodup_two_le {α : Type*} {l : List α}
    (hnd : l.Nodup) (hlen : 2 ≤ l.length) {y : α} :
    ∃ z ∈ l, z ≠ y := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    have hab : a ≠ b := by
      rw [List.nodup_cons] at hnd
      intro h
      exact hnd.1 (h ▸ List.mem_cons_self)
    by_cases hya : y = a
    · exact ⟨b, List.mem_cons_of_mem a List.mem_cons_self, hya ▸ hab.symm⟩
    · exact ⟨a, List.mem_cons_self, fun h ↦ hya h.symm⟩

/-- Soundness of `g24IsFortMask`: every accepted bitmask decodes to a genuine fort
of `g24Graph`. -/
theorem g24Graph_isFort_maskToSet {M : ℕ} (h : g24IsFortMask M = true) :
    IsFort g24Graph (g24MaskToSet M) := by
  simp only [g24IsFortMask, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨v, _, hv⟩, hall⟩
  rw [g24Graph.isFort_iff]
  refine ⟨⟨v, hv⟩, fun x hx y hy hxy ↦ ?_⟩
  have hxf : M.testBit x.val = false := by
    cases hb : M.testBit x.val
    · rfl
    · exact (hx hb).elim
  have hne1 : g24NbrCount x M ≠ 1 := by
    have hx' := hall x (List.mem_finRange x)
    rw [hxf] at hx'
    exact hx'.resolve_left Bool.false_ne_true
  set l := (g24AdjList x).filter (fun z ↦ M.testBit z.val)
  have hyl : y ∈ l := List.mem_filter.mpr ⟨(g24Graph_adj_iff_mem_adjList x y).mp hxy, hy⟩
  have hpos : 0 < l.length := List.length_pos_of_mem hyl
  have hlen_eq : l.length = g24NbrCount x M := by
    rw [g24NbrCount, List.countP_eq_length_filter]
  have h2 : 2 ≤ l.length := by omega
  have hnd : l.Nodup := (g24AdjList_nodup x).filter _
  obtain ⟨z, hzl, hzy⟩ := exists_ne_mem_of_nodup_two_le hnd h2 (y := y)
  have hzmem := List.mem_filter.mp hzl
  exact ⟨z, hzmem.2, hzy, (g24Graph_adj_iff_mem_adjList x z).mpr hzmem.1⟩

/-- The cardinality of `g24MaskToSet M` equals `g24MaskCard M`. -/
theorem g24Graph_ncard_maskToSet (M : ℕ) : (g24MaskToSet M).ncard = g24MaskCard M := by
  set l := (List.finRange 24).filter (fun v ↦ M.testBit v.val)
  have hset : g24MaskToSet M = (l.toFinset : Set (Fin 24)) := by
    ext v
    simp [g24MaskToSet, l]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_finRange 24).filter _),
    g24MaskCard, List.countP_eq_length_filter]

private lemma testBit_closedMask_of_eq_or_adj {v u : Fin 24} (h : u = v ∨ g24Graph.Adj v u) :
    (g24ClosedMask v).testBit u.val = true := by
  rcases h with rfl | hadj
  · have hself : ∀ w : Fin 24, (g24ClosedMask w).testBit w.val = true := by decide
    exact hself u
  · have hstep : ∀ a b : Fin 24,
        g24Graph.Adj a b → (g24ClosedMask a).testBit b.val = true := by
      decide
    exact hstep v u hadj

private lemma disjoint_closedNbr_maskToSet {S : Finset (Fin 24)} {M : ℕ}
    (h : ∀ v ∈ S, M &&& g24ClosedMask v = 0) :
    Disjoint (setClosedNeighborSet g24Graph (S : Set (Fin 24))) (g24MaskToSet M) := by
  rw [Set.disjoint_left]
  intro u hu huM
  have hclosed : ∃ v ∈ S, (g24ClosedMask v).testBit u.val = true := by
    rw [g24Graph.mem_setClosedNeighborSet] at hu
    rcases hu with huS | ⟨v, hvS, hvu⟩
    · exact ⟨u, huS, testBit_closedMask_of_eq_or_adj (Or.inl rfl)⟩
    · exact ⟨v, hvS, testBit_closedMask_of_eq_or_adj (Or.inr hvu)⟩
  rcases hclosed with ⟨v, hvS, hvbit⟩
  have hzero : (M &&& g24ClosedMask v).testBit u.val = false := by simp [h v hvS]
  rw [Nat.testBit_and, huM, hvbit] at hzero
  simp at hzero

/-! ### 3. Maximum Observance for `k = 1, 2, 3` and Power Domination Number `γ_P(g24Graph) = 3` -/

/-- Seven forts of size `≥ 9` covering all 24 single-vertex closed neighborhoods of `g24Graph`. -/
def g24Cover1Forts : List ℕ :=
  [15456256, 2119146, 16083968, 145206, 2168540, 4186112, 14533376]

private lemma cover1Forts_valid :
    ∀ M ∈ g24Cover1Forts, g24IsFortMask M = true ∧ 9 ≤ g24MaskCard M := by
  decide

private lemma cover1Forts_covers :
    ∀ v : Fin 24, ∃ M ∈ g24Cover1Forts, M &&& g24ClosedMask v = 0 := by
  decide

/-- Every single-PMU placement in `g24Graph` observes at most `15` vertices. -/
theorem g24Graph_ncard_powerDomClosure_singleton_le (v : Fin 24) :
    (powerDomClosure g24Graph ({v} : Set (Fin 24))).ncard ≤ 15 := by
  obtain ⟨M, hM, hdisj⟩ := cover1Forts_covers v
  have ⟨hfort, hcard⟩ := cover1Forts_valid M hM
  have hbound := g24_ncard_powerDomClosure_add_le_of_isFort (G := g24Graph)
    (S := (({v} : Finset (Fin 24)) : Set (Fin 24)))
    (g24Graph_isFort_maskToSet hfort)
    (disjoint_closedNbr_maskToSet fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact hdisj)
  simp only [Finset.coe_singleton, g24Graph_ncard_maskToSet, Fintype.card_fin] at hbound
  omega

/-- Upper bound `powerDomMaxObs g24Graph 1 ≤ 15`. -/
theorem g24Graph_powerDomMaxObs_one_le : powerDomMaxObs g24Graph 1 ≤ 15 := by
  refine g24_powerDomMaxObs_le_of_forall fun S hcard ↦ ?_
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  simpa using g24Graph_ncard_powerDomClosure_singleton_le v

/-- Closed neighborhood of the hub `{0}` contains 15 vertices (`{0..12, 22, 23}`). -/
private def hubClosedFinset : Finset (Fin 24) :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23}

/-- Placing a single PMU at the hub `0` observes exactly `15` vertices of `g24Graph`. -/
theorem g24Graph_ncard_powerDomClosure_zero :
    (powerDomClosure g24Graph ({0} : Set (Fin 24))).ncard = 15 := by
  apply le_antisymm (g24Graph_ncard_powerDomClosure_singleton_le 0)
  have hsub : (hubClosedFinset : Set (Fin 24)) ⊆ setClosedNeighborSet g24Graph ({0} : Set (Fin 24))
    := by
    intro v hv
    rw [g24Graph.mem_setClosedNeighborSet]
    have hcheck : ∀ w ∈ hubClosedFinset, w = 0 ∨ g24Graph.Adj 0 w := by decide
    rcases hcheck v hv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl, hadj⟩
  have hcard : (hubClosedFinset : Set (Fin 24)).ncard = 15 := by
    rw [Set.ncard_coe_finset]
    decide
  rw [← hcard]
  exact Set.ncard_le_ncard
    (hsub.trans (SimpleGraph.setClosedNeighborSet_subset_powerDomClosure g24Graph _))
    (Set.toFinite _)

/-- Exact single-PMU maximum observance: `maxObs(g24Graph; 1) = 15`. -/
theorem g24Graph_powerDomMaxObs_one : powerDomMaxObs g24Graph 1 = 15 := by
  apply le_antisymm g24Graph_powerDomMaxObs_one_le
  have hle := g24_le_powerDomMaxObs_of_card_eq (G := g24Graph) (S := ({0} : Finset (Fin 24))) (k :=
    1)
    (Finset.card_singleton 0)
  simpa [g24Graph_ncard_powerDomClosure_zero] using hle

/-- 41 forts of size `≥ 6` covering all 276 two-vertex closed neighborhoods of `g24Graph`. -/
def g24Cover2Forts : List ℕ :=
  [6534, 5840, 3850, 3588096, 1794048, 7008, 3504, 13803554, 13221906, 5772, 14909508,
   15802392, 14966850, 13508628, 13975588, 14450760, 2990080, 15351848, 3727360, 516096,
   12583934, 12590206, 6608, 6794, 6832, 6924, 5894, 5514, 3468, 5600, 3718, 3808,
   5936, 3920, 4128768, 1949696, 3383296, 3039232, 3497984, 2007040, 2867200]

private lemma cover2Forts_valid :
    ∀ M ∈ g24Cover2Forts, g24IsFortMask M = true ∧ 6 ≤ g24MaskCard M := by
  decide

private lemma cover2Forts_covers :
    ∀ u v : Fin 24, u ≠ v →
      ∃ M ∈ g24Cover2Forts, M &&& g24ClosedMask u = 0 ∧ M &&& g24ClosedMask v = 0 := by
  decide

/-- Upper bound `powerDomMaxObs g24Graph 2 ≤ 18`. -/
theorem g24Graph_powerDomMaxObs_two_le : powerDomMaxObs g24Graph 2 ≤ 18 := by
  refine g24_powerDomMaxObs_le_of_forall fun S hcard ↦ ?_
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨M, hM, hdu, hdv⟩ := cover2Forts_covers u v huv
  have ⟨hfort, hcardM⟩ := cover2Forts_valid M hM
  have hbound := g24_ncard_powerDomClosure_add_le_of_isFort (G := g24Graph)
    (S := (({u, v} : Finset (Fin 24)) : Set (Fin 24)))
    (g24Graph_isFort_maskToSet hfort)
    (disjoint_closedNbr_maskToSet fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact hdu
      · rw [Finset.mem_singleton.mp hwv]
        exact hdv)
  simp only [g24Graph_ncard_maskToSet, Fintype.card_fin] at hbound
  omega

private def pair01ClosedFinset : Finset (Fin 24) :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23}

/-- Exact two-PMU maximum observance: `maxObs(g24Graph; 2) = 18`. -/
theorem g24Graph_powerDomMaxObs_two : powerDomMaxObs g24Graph 2 = 18 := by
  apply le_antisymm g24Graph_powerDomMaxObs_two_le
  have hsub : (pair01ClosedFinset : Set (Fin 24)) ⊆
      setClosedNeighborSet g24Graph (({0, 1} : Finset (Fin 24)) : Set (Fin 24)) := by
    intro v hv
    rw [g24Graph.mem_setClosedNeighborSet]
    have hcheck : ∀ w ∈ pair01ClosedFinset,
        w = 0 ∨ w = 1 ∨ g24Graph.Adj 0 w ∨ g24Graph.Adj 1 w := by decide
    rcases hcheck v hv with rfl | rfl | h0 | h1
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, h0⟩
    · exact Or.inr ⟨1, by simp, h1⟩
  have hcard : (pair01ClosedFinset : Set (Fin 24)).ncard = 18 := by
    rw [Set.ncard_coe_finset]
    decide
  have hle : 18 ≤ (powerDomClosure g24Graph (({0, 1} : Finset (Fin 24)) : Set (Fin 24))).ncard := by
    rw [← hcard]
    exact Set.ncard_le_ncard
      (hsub.trans (SimpleGraph.setClosedNeighborSet_subset_powerDomClosure g24Graph _))
      (Set.toFinite _)
  exact hle.trans (g24_le_powerDomMaxObs_of_card_eq (G := g24Graph) (S :=
    ({0, 1} : Finset (Fin 24)))
    (k := 2) (by decide))

/-- The 3-vertex set `{0, 1, 2}` is a power dominating set of `g24Graph` (reaches `Set.univ` in 1
zero-forcing step: `4 → 19`, `5 → 20`, `6 → 21`). -/
theorem g24Graph_isPowerDominatingSet_012 :
    IsPowerDominatingSet g24Graph (({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24)) := by
  set S : Set (Fin 24) := (({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24))
  set B := setClosedNeighborSet g24Graph S
  have hmemB : ∀ v : Fin 24, v ≠ 19 → v ≠ 20 → v ≠ 21 → v ∈ B := by
    intro v h19 h20 h21
    have hc : ∀ w : Fin 24, w ≠ 19 → w ≠ 20 → w ≠ 21 →
        w = 0 ∨ w = 1 ∨ w = 2 ∨ g24Graph.Adj 0 w ∨ g24Graph.Adj 1 w ∨ g24Graph.Adj 2 w := by decide
    rw [g24Graph.mem_setClosedNeighborSet]
    rcases hc v h19 h20 h21 with rfl | rfl | rfl | h0 | h1 | h2
    · exact Or.inl (by simp [S])
    · exact Or.inl (by simp [S])
    · exact Or.inl (by simp [S])
    · exact Or.inr ⟨0, by simp [S], h0⟩
    · exact Or.inr ⟨1, by simp [S], h1⟩
    · exact Or.inr ⟨2, by simp [S], h2⟩
  have hstep1 : Set.univ ⊆ powerDomStep g24Graph S 1 := by
    intro v _
    rw [g24Graph.powerDomStep_def, Function.iterate_one, g24Graph.mem_zeroForcingStep]
    by_cases hv : v ∈ B
    · exact Or.inl hv
    · refine Or.inr ?_
      have hv_cases : v = 19 ∨ v = 20 ∨ v = 21 := by
        by_contra h
        exact hv (hmemB v (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
          (fun h3 ↦ h (Or.inr (Or.inr h3))))
      rcases hv_cases with rfl | rfl | rfl
      · refine ⟨4, hmemB 4 (by decide) (by decide) (by decide), hv, by decide, fun w h4w hwB ↦ ?_⟩
        have hw : w = 19 ∨ w = 20 ∨ w = 21 := by
          by_contra h
          exact hwB (hmemB w (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
            (fun h3 ↦ h (Or.inr (Or.inr h3))))
        have hcheck : ∀ x : Fin 24, g24Graph.Adj 4 x → (x = 19 ∨ x = 20 ∨ x = 21) → x = 19 := by
          decide
        exact hcheck w h4w hw
      · refine ⟨5, hmemB 5 (by decide) (by decide) (by decide), hv, by decide, fun w h5w hwB ↦ ?_⟩
        have hw : w = 19 ∨ w = 20 ∨ w = 21 := by
          by_contra h
          exact hwB (hmemB w (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
            (fun h3 ↦ h (Or.inr (Or.inr h3))))
        have hcheck : ∀ x : Fin 24, g24Graph.Adj 5 x → (x = 19 ∨ x = 20 ∨ x = 21) → x = 20 := by
          decide
        exact hcheck w h5w hw
      · refine ⟨6, hmemB 6 (by decide) (by decide) (by decide), hv, by decide, fun w h6w hwB ↦ ?_⟩
        have hw : w = 19 ∨ w = 20 ∨ w = 21 := by
          by_contra h
          exact hwB (hmemB w (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
            (fun h3 ↦ h (Or.inr (Or.inr h3))))
        have hcheck : ∀ x : Fin 24, g24Graph.Adj 6 x → (x = 19 ∨ x = 20 ∨ x = 21) → x = 21 := by
          decide
        exact hcheck w h6w hw
  rw [g24Graph.isPowerDominatingSet_iff]
  exact Set.eq_univ_of_univ_subset
    (hstep1.trans (SimpleGraph.powerDomStep_subset_powerDomClosure g24Graph S 1))

/-- The power domination number of `g24Graph` is exactly `3`. -/
theorem g24Graph_powerDomNumber : powerDomNumber g24Graph = 3 := by
  apply le_antisymm
  · have hle :=
      SimpleGraph.powerDomNumber_le_of_isPowerDominatingSet g24Graph_isPowerDominatingSet_012
    have hcard : ((({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24))).ncard = 3 := by
      rw [Set.ncard_coe_finset]
      decide
    rwa [hcard] at hle
  · refine g24_le_powerDomNumber_of_forall fun S hS ↦ ?_
    set T := (Set.toFinite S).toFinset
    have hST : (T : Set (Fin 24)) = S := Set.Finite.coe_toFinset (Set.toFinite S)
    have hcard_eq : S.ncard = T.card := by
      rw [← hST, Set.ncard_coe_finset]
    rw [hcard_eq]
    by_contra hlt
    have hle2 : T.card ≤ 2 := by omega
    have hobs24 : (powerDomClosure g24Graph (T : Set (Fin 24))).ncard = 24 := by
      rw [hST, hS, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    interval_cases hk : T.card
    · have hT0 : T = ∅ := Finset.card_eq_zero.mp hk
      have hdisj : Disjoint (setClosedNeighborSet g24Graph (T : Set (Fin 24)))
        (g24MaskToSet 4186112) := by
        simp [hT0, setClosedNeighborSet]
      have hfort : g24IsFortMask 4186112 = true := by decide
      have hbd := g24_ncard_powerDomClosure_add_le_of_isFort (g24Graph_isFort_maskToSet hfort) hdisj
      have hmc : g24MaskCard 4186112 = 9 := by decide
      rw [hobs24, g24Graph_ncard_maskToSet, hmc, Fintype.card_fin] at hbd
      omega
    · have hle1 := g24_le_powerDomMaxObs_of_card_eq (G := g24Graph) hk
      rw [hobs24, g24Graph_powerDomMaxObs_one] at hle1
      omega
    · have hle2' := g24_le_powerDomMaxObs_of_card_eq (G := g24Graph) hk
      rw [hobs24, g24Graph_powerDomMaxObs_two] at hle2'
      omega

/-- Exact three-PMU maximum observance: `maxObs(g24Graph; 3) = 24`. -/
theorem g24Graph_powerDomMaxObs_three : powerDomMaxObs g24Graph 3 = 24 := by
  apply le_antisymm
  · refine g24_powerDomMaxObs_le_of_forall fun S _ ↦ ?_
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ (powerDomClosure g24Graph (S : Set (Fin 24))))
        (Set.toFinite Set.univ)
  · have hle := g24_le_powerDomMaxObs_of_card_eq (G := g24Graph) (S :=
    ({0, 1, 2} : Finset (Fin 24)))
      (k := 3) (by decide)
    rw [(g24Graph.isPowerDominatingSet_iff _).mp g24Graph_isPowerDominatingSet_012,
      Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle
    exact hle

/-- **Key Marginal Observance Drop**:
`MObs(g24Graph; 2) = maxObs(g24Graph; 2) - maxObs(g24Graph; 1) = 18 - 15 = 3 < 4`. -/
theorem g24Graph_marginalObs_two : marginalObs g24Graph 2 = 3 := by
  rw [marginalObs_apply, g24Graph_powerDomMaxObs_two, g24Graph_powerDomMaxObs_one]


end Papers.arxiv_2601_19775
