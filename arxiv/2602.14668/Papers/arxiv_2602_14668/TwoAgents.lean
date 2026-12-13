/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.FPTAS
public import Papers.arxiv_2602_14668.PTASAlg
public import PaperLib.Optimization.GameTheory.FairDivision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal Poly-Time BoBW for Two Additive Agents (Section 4, Appendix C)

Formalizes:
- Algorithm 5 (`localSearch`) and Lemma C.2 (`lemma_localSearch_spec` / `lem:locals-efx`) via
  the named specification structure `LocalSearchSpec`, with an explicit `≤ |M|` iteration bound.
- Algorithm 4 (`twoAgentBoBW`) with explicit `≤ 2|M| + 1` loop fuel and its lottery conversion
  `twoAgentBoBWLottery` / companion pair `twoAgentBoBWEfxPair`:
  - Lemma C.1 (`lem:min_value-lemma`) & Theorem C.1 (`theorem_alg4_bobw` / `thm:alg3-ef-efx`)
  - Proposition 4.1 (`proposition_main_two_agents` / `the:main-2agents`)
  - Theorem 1.2 (`theorem_two_agents_main` / `cor:main`) stated directly on FPTAS-initialized
    `twoAgentBoBW` with explicit polynomial DP table size bounds
  - Refined `PTAS_ALG` strengthening (`theorem_two_agents_ptas_refined`) stated directly on
    `ptasBestPartition`-initialized `twoAgentBoBW` with explicit search-family size bounds.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

/-! ### Algorithm 5: `LocalSearch(A, B, v)` and Lemma C.2 (`lem:locals-efx`) -/

section LocalSearchAlg

variable {α : Type*}

/-- Orient a pair of bundles `(A, B)` so that `v A ≤ v B`. -/
noncomputable def orientPair (v : Set α → ℝ) (A B : Set α) : Set α × Set α :=
  open scoped Classical in
  if v A ≤ v B then (A, B) else (B, A)

lemma orientPair_le (v : Set α → ℝ) (A B : Set α) :
    v (orientPair v A B).1 ≤ v (orientPair v A B).2 := by
  unfold orientPair; split_ifs with h; exacts [h, le_of_not_ge h]

lemma orientPair_min (v : Set α → ℝ) (A B : Set α) :
    v (orientPair v A B).1 = min (v A) (v B) := by
  unfold orientPair; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

lemma orientPair_eq_of_le (v : Set α → ℝ) {A B : Set α} (h : v A ≤ v B) :
    orientPair v A B = (A, B) := by
  unfold orientPair; simp [h]

lemma orientPair_alloc {M : Set α} (v : Set α → ℝ) {A B : Set α}
    (hAB : GameTheory.IsAllocationOn M (pairAlloc A B)) :
    GameTheory.IsAllocationOn M (pairAlloc (orientPair v A B).1 (orientPair v A B).2) := by
  obtain ⟨hU, hD⟩ := isAllocationOn_pairAlloc_iff.mp hAB
  rw [isAllocationOn_pairAlloc_iff]; unfold orientPair; split_ifs
  · exact ⟨hU, hD⟩
  · exact ⟨by rw [Set.union_comm]; exact hU, hD.symm⟩

/-- State of `LocalSearch`: current oriented bundles `(A, B)` (`v A ≤ v B`), set of moved items
`moved`, and flag recording whether a swap has occurred (with value of first swapped item). -/
structure LocalSearchState (α : Type*) where
  /-- Current lower-valued bundle (`v A ≤ v B`). -/
  A : Set α
  /-- Current higher-valued bundle (`v A ≤ v B`). -/
  B : Set α
  /-- Items moved so far during `LocalSearch`. -/
  moved : Set α
  /-- Value of the first swapped item, or `none` if no swap has occurred yet. -/
  swapped : Option ℝ

/-- Candidate items in `B` strictly closing the gap: `{g ∈ B | v A + v {g} < v B}`. -/
def lsCandidates (v : Set α → ℝ) (A B : Set α) : Set α :=
  {g ∈ B | v A + v {g} < v B}

/-- One iteration of `LocalSearch` (`alg:local-search`): pick `g ∈ B` maximizing `v {g}` subject
to `v A + v {g} < v B`, move `g` from `B` to `A`, and swap if `v A' > v B'`. -/
noncomputable def localSearchStep {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (st : LocalSearchState α) : LocalSearchState α :=
  open scoped Classical in
  let cands : Finset α :=
    (hM.subset (Set.inter_subset_left : M ∩ lsCandidates v st.A st.B ⊆ M)).toFinset
  if hne : cands.Nonempty then
    let g := Classical.choose (Finset.exists_max_image cands (fun x ↦ v {x}) hne)
    let A' := insert g st.A
    let B' := st.B \ {g}
    if v A' ≤ v B' then
      { A := A', B := B', moved := insert g st.moved, swapped := st.swapped }
    else
      { A := B', B := A', moved := insert g st.moved,
        swapped := st.swapped.or (some (v {g})) }
  else
    st

/-- Run `localSearchStep` for `k` steps starting from `(orientPair v A B, ∅, none)`. -/
noncomputable def localSearchLoop {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (A B : Set α) : ℕ → LocalSearchState α
  | 0 =>
      let p := orientPair v A B
      { A := p.1, B := p.2, moved := ∅, swapped := none }
  | k + 1 => localSearchStep hM v (localSearchLoop hM v A B k)

/-- Algorithm 5 (`LocalSearch(A, B, v)`): runs for `|M|` iterations (sufficient for convergence). -/
noncomputable def localSearch {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (A B : Set α) : Set α × Set α :=
  let st := localSearchLoop hM v A B hM.toFinset.card
  (st.A, st.B)

lemma localSearchLoop_zero {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (A B : Set α) :
    (localSearchLoop hM v A B 0).A = (orientPair v A B).1 ∧
    (localSearchLoop hM v A B 0).B = (orientPair v A B).2 := by
  exact ⟨rfl, rfl⟩

lemma localSearchLoop_succ {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (A B : Set α) (k : ℕ) :
    localSearchLoop hM v A B (k + 1) = localSearchStep hM v (localSearchLoop hM v A B k) := by
  rfl

lemma localSearch_eq {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (A B : Set α) :
    localSearch hM v A B =
      ((localSearchLoop hM v A B hM.toFinset.card).A,
       (localSearchLoop hM v A B hM.toFinset.card).B) := by
  rfl

lemma localSearchStep_unique_max {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (st : LocalSearchState α) {g : α} (hgM : g ∈ M) (hgB : g ∈ st.B)
    (hglt : v st.A + v {g} < v st.B)
    (huniq : ∀ x ∈ M, x ∈ st.B → v st.A + v {x} < v st.B → x ≠ g → v {x} < v {g}) :
    let A' := insert g st.A
    let B' := st.B \ {g}
    ((localSearchStep hM v st).A, (localSearchStep hM v st).B) =
      if v A' ≤ v B' then (A', B') else (B', A') := by
  have hstep : localSearchStep hM v st =
      let A' := insert g st.A; let B' := st.B \ {g}
      open scoped Classical in
      if v A' ≤ v B' then
        { A := A', B := B', moved := insert g st.moved, swapped := st.swapped }
      else
        { A := B', B := A', moved := insert g st.moved,
          swapped := st.swapped.or (some (v {g})) } := by
    unfold localSearchStep; dsimp only; split
    · rename_i hne'
      have hg_mem : g ∈ (hM.subset (Set.inter_subset_left :
          M ∩ lsCandidates v st.A st.B ⊆ M)).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨hgM, hgB, hglt⟩
      have hch_eq : Classical.choose (Finset.exists_max_image _ (fun x ↦ v {x}) hne') = g := by
        obtain ⟨hc_mem', hc_max⟩ :=
          Classical.choose_spec (Finset.exists_max_image _ (fun x ↦ v {x}) hne')
        set c := Classical.choose (Finset.exists_max_image _ (fun x ↦ v {x}) hne')
        by_contra hne_g
        obtain ⟨hcM, hcB, hclt⟩ := (Set.Finite.mem_toFinset _).mp hc_mem'
        linarith [huniq c hcM hcB hclt hne_g, hc_max g hg_mem]
      rw [hch_eq]
    · rename_i hnot
      exact (hnot ⟨g, (Set.Finite.mem_toFinset _).mpr ⟨hgM, hgB, hglt⟩⟩).elim
  rw [hstep]; dsimp only; split_ifs <;> rfl

lemma localSearchStep_fixed {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (st : LocalSearchState α) (hempty : ∀ x ∈ M, x ∈ st.B → ¬ v st.A + v {x} < v st.B) :
    localSearchStep hM v st = st := by
  unfold localSearchStep; dsimp only; split
  · rename_i hne'
    rcases hne' with ⟨x, hx⟩
    obtain ⟨hxM, hxB, hxlt⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact (hempty x hxM hxB hxlt).elim
  · rfl

/-- Named post-condition structure for `LocalSearch` (Lemma C.2, `lem:locals-efx`). -/
structure LocalSearchSpec (M : Set α) (v : Set α → ℝ) (A0 B0 : Set α)
    (p : Set α × Set α) : Prop where
  alloc : GameTheory.IsAllocationOn M (pairAlloc p.1 p.2)
  le : v p.1 ≤ v p.2
  min_ge : min (v A0) (v B0) ≤ v p.1
  gap_le : |v p.2 - v p.1| ≤ |v B0 - v A0|
  efx : ∀ i, IsEFXSatisfied v (pairAlloc p.1 p.2) i
  progress :
    ((p.1 = (orientPair v A0 B0).1 ∧ p.2 = (orientPair v A0 B0).2) ∨
      ((orientPair v A0 B0).1 ⊆ p.1 ∧
        ∃ g ∈ (orientPair v A0 B0).2, p.2 ⊆ (orientPair v A0 B0).2 \ {g})) ∨
    (∃ g ∈ M, v p.2 - v p.1 < v {g} ∧
      v {g} < v (orientPair v A0 B0).2 - v (orientPair v A0 B0).1)

private structure LSInvariant {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (A0 B0 : Set α) (st : LocalSearchState α) : Prop where
  alloc : GameTheory.IsAllocationOn M (pairAlloc st.A st.B)
  le : v st.A ≤ v st.B
  min_ge : min (v A0) (v B0) ≤ v st.A
  moved_sub : st.moved ⊆ M
  moved_B : ∀ x ∈ st.moved, x ∈ st.B → v st.B - v st.A ≤ v {x}
  moved_A : ∀ x ∈ st.moved, x ∈ st.A → ∀ y ∈ st.B, v {y} < v st.B - v st.A → v {y} ≤ v {x}
  no_swap_sub : st.swapped = none →
    (orientPair v A0 B0).1 ⊆ st.A ∧ st.B ⊆ (orientPair v A0 B0).2 ∧
    (st.moved.Nonempty → ∃ g ∈ (orientPair v A0 B0).2, st.B ⊆ (orientPair v A0 B0).2 \ {g})
  swap_gap : ∀ s, st.swapped = some s →
    (∃ g ∈ M, v {g} = s) ∧
    s < v (orientPair v A0 B0).2 - v (orientPair v A0 B0).1 ∧ v st.B - v st.A < s

private lemma lsInvariant_init {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    {A0 B0 : Set α} (hAB : GameTheory.IsAllocationOn M (pairAlloc A0 B0)) :
    LSInvariant hM v A0 B0 (localSearchLoop hM v A0 B0 0) where
  alloc := orientPair_alloc v hAB
  le := orientPair_le v A0 B0
  min_ge := by simp [localSearchLoop, orientPair_min]
  moved_sub := Set.empty_subset M
  moved_B := fun _ hx _ ↦ hx.elim
  moved_A := fun _ hx _ _ _ _ ↦ hx.elim
  no_swap_sub := fun _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl, fun h ↦ by simp [localSearchLoop] at h⟩
  swap_gap := fun _ h ↦ by simp [localSearchLoop] at h

private lemma pairAlloc_move_item {M A B : Set α}
    (hAB : GameTheory.IsAllocationOn M (pairAlloc A B))
    {g : α} (hgB : g ∈ B) :
    GameTheory.IsAllocationOn M (pairAlloc (insert g A) (B \ {g})) := by
  obtain ⟨hU, hD⟩ := isAllocationOn_pairAlloc_iff.mp hAB
  rw [isAllocationOn_pairAlloc_iff]
  refine ⟨?_, Set.disjoint_left.mpr fun x hx1 hx2 ↦ (Set.mem_insert_iff.mp hx1).elim
    (fun h ↦ hx2.2 h) (fun hxA ↦ Set.disjoint_left.mp hD hxA hx2.1)⟩
  rw [← hU]; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  by_cases hxg : x = g
  · subst hxg; simp [hgB]
  · simp [hxg]

private lemma lsInvariant_noswap {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    {A0 B0 : Set α} {st : LocalSearchState α} (hinv : LSInvariant hM v A0 B0 st)
    {g : α} (hgM : g ∈ M) (hgB : g ∈ st.B) (hg_notMoved : g ∉ st.moved)
    (hgnn : 0 ≤ v {g}) (hA'val : v (insert g st.A) = v {g} + v st.A)
    (hB'val : v (st.B \ {g}) = v st.B - v {g})
    (hg_max : ∀ y ∈ M, y ∈ st.B → v st.A + v {y} < v st.B → v {y} ≤ v {g})
    (hnoswap : v (insert g st.A) ≤ v (st.B \ {g})) :
    LSInvariant hM v A0 B0
      { A := insert g st.A, B := st.B \ {g},
        moved := insert g st.moved, swapped := st.swapped } := by
  refine ⟨pairAlloc_move_item hinv.alloc hgB, hnoswap, by linarith [hinv.min_ge],
    Set.insert_subset hgM hinv.moved_sub, ?_, ?_, ?_, ?_⟩
  · intro x hx hxB'
    rcases Set.mem_insert_iff.mp hx with rfl | hxm
    · exact (hxB'.2 rfl).elim
    · linarith [hinv.moved_B x hxm hxB'.1]
  · intro x hx hxA' y hyB' hylt
    have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
    rcases Set.mem_insert_iff.mp hx with rfl | hxm
    · exact hg_max y (hBsub hyB'.1) hyB'.1 (by linarith)
    · have hxA : x ∈ st.A :=
        (Set.mem_insert_iff.mp hxA').elim (fun h ↦ (hg_notMoved (h ▸ hxm)).elim) id
      exact hinv.moved_A x hxm hxA y hyB'.1 (by linarith)
  · intro hnone
    obtain ⟨hA0, hB0, _⟩ := hinv.no_swap_sub hnone
    exact ⟨hA0.trans (Set.subset_insert g st.A), Set.sdiff_subset.trans hB0,
      fun _ ↦ ⟨g, hB0 hgB, Set.sdiff_subset_sdiff_left hB0⟩⟩
  · intro s hs
    obtain ⟨hmem, hs1, hs2⟩ := hinv.swap_gap s hs
    exact ⟨hmem, hs1, by linarith⟩

private lemma lsInvariant_swap {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) {A0 B0 : Set α}
    (hAB0 : GameTheory.IsAllocationOn M (pairAlloc A0 B0))
    {st : LocalSearchState α} (hinv : LSInvariant hM v A0 B0 st)
    {g : α} (hgM : g ∈ M) (hgB : g ∈ st.B) (hg_notMoved : g ∉ st.moved)
    (hg_lt : v st.A + v {g} < v st.B)
    (hA'val : v (insert g st.A) = v {g} + v st.A) (hB'val : v (st.B \ {g}) = v st.B - v {g})
    (hswap : v (st.B \ {g}) < v (insert g st.A)) :
    LSInvariant hM v A0 B0
      { A := st.B \ {g}, B := insert g st.A, moved := insert g st.moved,
        swapped := st.swapped.or (some (v {g})) } := by
  have halloc_swap : GameTheory.IsAllocationOn M (pairAlloc (st.B \ {g}) (insert g st.A)) := by
    obtain ⟨hU', hD'⟩ := isAllocationOn_pairAlloc_iff.mp (pairAlloc_move_item hinv.alloc hgB)
    exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hU', hD'.symm⟩
  have hdelta_lt_g : v (insert g st.A) - v (st.B \ {g}) < v {g} := by linarith
  refine ⟨halloc_swap, le_of_lt hswap, by linarith [hinv.min_ge],
    Set.insert_subset hgM hinv.moved_sub, ?_, ?_, ?_, ?_⟩
  · intro x hx hxB'
    rcases Set.mem_insert_iff.mp hx with rfl | hxm
    · exact le_of_lt hdelta_lt_g
    · have hxA : x ∈ st.A :=
        (Set.mem_insert_iff.mp hxB').elim (fun h ↦ (hg_notMoved (h ▸ hxm)).elim) id
      linarith [hinv.moved_A x hxm hxA g hgB (by linarith)]
  · intro x hx hxA' _ _ hylt
    rcases Set.mem_insert_iff.mp hx with rfl | hxm
    · exact (hxA'.2 rfl).elim
    · linarith [hinv.moved_B x hxm hxA'.1]
  · intro hnone; cases hsw : st.swapped <;> simp [hsw, Option.or] at hnone
  · intro s hs
    cases hsw : st.swapped with
    | none =>
      simp only [hsw, Option.or, Option.some.injEq] at hs; subst hs
      have hsum_st : v st.A + v st.B = v M := by
        simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn hinv.alloc hM).symm
      have hsum_0 : v (orientPair v A0 B0).1 + v (orientPair v A0 B0).2 = v M := by
        simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn (orientPair_alloc v hAB0) hM).symm
      have hmin := hinv.min_ge; rw [← orientPair_min] at hmin
      exact ⟨⟨g, hgM, rfl⟩, by linarith, hdelta_lt_g⟩
    | some s0 =>
      simp only [hsw, Option.or, Option.some.injEq] at hs; subst hs
      obtain ⟨hmem, hs1, hs2⟩ := hinv.swap_gap s0 hsw
      exact ⟨hmem, hs1, by linarith⟩

private lemma lsInvariant_step {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A0 B0 : Set α} (hAB0 : GameTheory.IsAllocationOn M (pairAlloc A0 B0))
    {st : LocalSearchState α} (hinv : LSInvariant hM v A0 B0 st) :
    ∃ hinv' : LSInvariant hM v A0 B0 (localSearchStep hM v st),
      ((lsCandidates v st.A st.B).Nonempty →
        (hM.subset hinv.moved_sub).toFinset.card <
          (hM.subset hinv'.moved_sub).toFinset.card) ∧
      (¬ (lsCandidates v st.A st.B).Nonempty → localSearchStep hM v st = st) := by
  classical
  set cands : Finset α :=
    (hM.subset (Set.inter_subset_left : M ∩ lsCandidates v st.A st.B ⊆ M)).toFinset
  by_cases hne : cands.Nonempty
  · set g := Classical.choose (Finset.exists_max_image cands (fun x ↦ v {x}) hne)
    obtain ⟨hg_mem, hg_max⟩ :=
      Classical.choose_spec (Finset.exists_max_image cands (fun x ↦ v {x}) hne)
    obtain ⟨hgM, hgB, hg_lt⟩ := (Set.Finite.mem_toFinset _).mp hg_mem
    obtain ⟨_, hD⟩ := isAllocationOn_pairAlloc_iff.mp hinv.alloc
    have hg_notMoved : g ∉ st.moved := fun h ↦ by linarith [hinv.moved_B g h hgB]
    have hAsub : st.A ⊆ M := by simpa using hinv.alloc.subset 0
    have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
    have hA'val : v (insert g st.A) = v {g} + v st.A :=
      hv.insert_of_notMem hAsub (hM.subset hAsub) hgM (fun h ↦ Set.disjoint_left.mp hD h hgB)
    have hB'val : v (st.B \ {g}) = v st.B - v {g} := hv.sdiff_singleton hBsub (hM.subset hBsub) hgB
    have hcard_lt : (hM.subset hinv.moved_sub).toFinset.card <
        (hM.subset (Set.insert_subset hgM hinv.moved_sub)).toFinset.card := by
      have hset : (hM.subset (Set.insert_subset hgM hinv.moved_sub)).toFinset =
          insert g (hM.subset hinv.moved_sub).toFinset := by
        ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Set.mem_insert_iff]; rfl
      rw [hset, Finset.card_insert_of_notMem (by simp [hg_notMoved])]; omega
    have hstep_eq : localSearchStep hM v st =
        if v (insert g st.A) ≤ v (st.B \ {g}) then
          { A := insert g st.A, B := st.B \ {g}, moved := insert g st.moved, swapped := st.swapped }
        else
          { A := st.B \ {g}, B := insert g st.A, moved := insert g st.moved,
            swapped := st.swapped.or (some (v {g})) } := by
      unfold localSearchStep; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hne_cands : (lsCandidates v st.A st.B).Nonempty := ⟨g, hgB, hg_lt⟩
    split_ifs at hstep_eq with hnoswap
    · refine ⟨hstep_eq ▸ lsInvariant_noswap hM hinv hgM hgB hg_notMoved
          (GameTheory.isNonnegOn_iff.mp hnn g hgM) hA'val hB'val
          (fun y hyM hyB hylt ↦ hg_max y ((Set.Finite.mem_toFinset _).mpr ⟨hyM, hyB, hylt⟩))
          hnoswap,
        fun _ ↦ by simpa [hstep_eq] using hcard_lt, fun h ↦ (h hne_cands).elim⟩
    · refine ⟨hstep_eq ▸ lsInvariant_swap hM hv hAB0 hinv hgM hgB hg_notMoved hg_lt hA'val hB'val
          (lt_of_not_ge hnoswap),
        fun _ ↦ by simpa [hstep_eq] using hcard_lt, fun h ↦ (h hne_cands).elim⟩
  · have hstep_eq : localSearchStep hM v st = st := by
      unfold localSearchStep; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hne)]
    have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
    have hnocands : ¬ (lsCandidates v st.A st.B).Nonempty := fun ⟨g, hg⟩ ↦
      hne ⟨g, (Set.Finite.mem_toFinset _).mpr ⟨hBsub hg.1, hg⟩⟩
    exact ⟨by rwa [hstep_eq], fun h ↦ (hnocands h).elim, fun _ ↦ hstep_eq⟩

private lemma lsInvariant_loop {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A0 B0 : Set α} (hAB0 : GameTheory.IsAllocationOn M (pairAlloc A0 B0)) :
    ∀ k, ∃ hinv : LSInvariant hM v A0 B0 (localSearchLoop hM v A0 B0 k),
      (¬ (lsCandidates v (localSearchLoop hM v A0 B0 k).A
          (localSearchLoop hM v A0 B0 k).B).Nonempty) ∨
        k ≤ (hM.subset hinv.moved_sub).toFinset.card
  | 0 => ⟨lsInvariant_init hM v hAB0, Or.inr (Nat.zero_le _)⟩
  | k + 1 => by
    obtain ⟨hinv, hprog⟩ := lsInvariant_loop hM hv hnn hAB0 k
    obtain ⟨hinv', hinc, hfix⟩ := lsInvariant_step hM hv hnn hAB0 hinv
    refine ⟨hinv', ?_⟩
    rcases hprog with hdone | hge
    · left; rw [localSearchLoop_succ, hfix hdone]; exact hdone
    · by_cases hcand : (lsCandidates v (localSearchLoop hM v A0 B0 k).A
          (localSearchLoop hM v A0 B0 k).B).Nonempty
      · right; exact Nat.succ_le_of_lt (lt_of_le_of_lt hge (hinc hcand))
      · left; rw [localSearchLoop_succ, hfix hcand]; exact hcand

private lemma ls_moved_empty_eq_init {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (A0 B0 : Set α) :
    ∀ k, (localSearchLoop hM v A0 B0 k).moved = ∅ →
      (localSearchLoop hM v A0 B0 k).A = (orientPair v A0 B0).1 ∧
      (localSearchLoop hM v A0 B0 k).B = (orientPair v A0 B0).2
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hm' => by
    have hstep_eq : localSearchStep hM v (localSearchLoop hM v A0 B0 k) =
        localSearchLoop hM v A0 B0 k := by
      rw [localSearchLoop] at hm'; unfold localSearchStep at hm' ⊢; dsimp only at hm' ⊢
      split_ifs at hm' ⊢
      · exact (Set.nonempty_iff_ne_empty.mp ⟨_, Set.mem_insert _ _⟩ hm').elim
      · exact (Set.nonempty_iff_ne_empty.mp ⟨_, Set.mem_insert _ _⟩ hm').elim
      · rfl
    have hmk : (localSearchLoop hM v A0 B0 k).moved = ∅ := by
      rw [localSearchLoop, hstep_eq] at hm'; exact hm'
    simpa [localSearchLoop, hstep_eq] using ls_moved_empty_eq_init hM v A0 B0 k hmk

/-- Lemma C.2 (`lem:locals-efx`): `LocalSearch` terminates in `≤ |M|` iterations and satisfies
`LocalSearchSpec M v A0 B0 (localSearch hM v A0 B0)`. -/
theorem lemma_localSearch_spec {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A0 B0 : Set α} (hAB0 : GameTheory.IsAllocationOn M (pairAlloc A0 B0)) :
    LocalSearchSpec M v A0 B0 (localSearch hM v A0 B0) := by
  obtain ⟨hinv, hterm⟩ := lsInvariant_loop hM hv hnn hAB0 hM.toFinset.card
  rw [localSearch_eq]
  set st := localSearchLoop hM v A0 B0 hM.toFinset.card
  have hnocands : ¬ (lsCandidates v st.A st.B).Nonempty := by
    rcases hterm with hdone | hge
    · exact hdone
    · have hset_eq : (hM.subset hinv.moved_sub).toFinset = hM.toFinset :=
        Finset.eq_of_subset_of_card_le
          (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr
            (hinv.moved_sub ((Set.Finite.mem_toFinset _).mp hx))) hge
      rintro ⟨g, hgB, hglt⟩
      have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
      have hgM : g ∈ M := hBsub hgB
      have hgMoved : g ∈ st.moved :=
        (Set.Finite.mem_toFinset _).mp (hset_eq ▸ (Set.Finite.mem_toFinset hM).mpr hgM)
      linarith [hinv.moved_B g hgMoved hgB]
  have hsum_st : v st.A + v st.B = v M := by
    simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn hinv.alloc hM).symm
  have hsum_0 : v A0 + v B0 = v M := by
    simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn hAB0 hM).symm
  refine ⟨hinv.alloc, hinv.le, hinv.min_ge, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hinv.le)]
    rcases le_total (v A0) (v B0) with h01 | h10
    · rw [abs_of_nonneg (sub_nonneg.mpr h01)]
      have := hinv.min_ge; rw [min_eq_left h01] at this; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h10)]
      have := hinv.min_ge; rw [min_eq_right h10] at this; linarith
  · intro i; rw [isEFXSatisfied_iff]; intro k hki; rw [efxDominates_iff]; intro g hg
    fin_cases i <;> fin_cases k
    · exact (hki rfl).elim
    · simp only [Fin.zero_eta, Fin.mk_one, pairAlloc_zero, pairAlloc_one] at hg ⊢
      have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
      rw [hv.sdiff_singleton hBsub (hM.subset hBsub) hg]
      by_contra hlt; push Not at hlt; exact hnocands ⟨g, hg, by linarith⟩
    · simp only [Fin.zero_eta, Fin.mk_one, pairAlloc_zero, pairAlloc_one] at hg ⊢
      have hAsub : st.A ⊆ M := by simpa using hinv.alloc.subset 0
      exact (hv.mono_of_isNonnegOn hnn Set.sdiff_subset hAsub (hM.subset hAsub)).trans hinv.le
    · exact (hki rfl).elim
  · cases hsw : st.swapped with
    | none =>
      left; obtain ⟨hAsub, _, hne_move⟩ := hinv.no_swap_sub hsw
      by_cases hmov : st.moved.Nonempty
      · exact Or.inr ⟨hAsub, hne_move hmov⟩
      · left; exact ls_moved_empty_eq_init hM v A0 B0 hM.toFinset.card
          (Set.not_nonempty_iff_eq_empty.mp hmov)
    | some s =>
      right; obtain ⟨⟨g, hgM, hgv⟩, hs1, hs2⟩ := hinv.swap_gap s hsw
      exact ⟨g, hgM, hgv.symm ▸ hs2, hgv.symm ▸ hs1⟩

end LocalSearchAlg

/-! ### Algorithm 4 (`alg:two-agents-efx`), Proposition 4.1, and Theorem 1.2 -/

section TwoAgentAlgorithm

variable {α : Type*}

/-- Early-return condition of Algorithm 4 (Lines 3 & 7): for some agent `i`, either `A^i` splits
equally for `i`, or the other agent `1 - i` weakly prefers `A^i_1` to `A^i_2`. -/
def earlyCond (v : Fin 2 → Set α → ℝ) (A : Fin 2 → Set α × Set α) (i : Fin 2) : Prop :=
  v i (A i).1 = v i (A i).2 ∨ v (1 - i) (A i).2 ≤ v (1 - i) (A i).1

/-- Build the 2-agent allocation from a bipartition `(P1, P2)` where agent `picker` chooses her
preferred bundle and `1 - picker` receives the remaining bundle. -/
noncomputable def cutChooseAlloc (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    Fin 2 → Set α :=
  open scoped Classical in
  let fav := if v picker P.2 ≤ v picker P.1 then P.1 else P.2
  let rem := if v picker P.2 ≤ v picker P.1 then P.2 else P.1
  fun j ↦ if j = picker then fav else rem

lemma cutChooseAlloc_alloc {M : Set α} (v : Fin 2 → Set α → ℝ) (picker : Fin 2)
    {P : Set α × Set α} (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2)) :
    GameTheory.IsAllocationOn M (cutChooseAlloc v picker P) := by
  classical
  let e : Fin 2 ≃ Fin 2 :=
    if v picker P.2 ≤ v picker P.1 then
      if picker = 0 then Equiv.refl _ else Equiv.swap 0 1
    else
      if picker = 0 then Equiv.swap 0 1 else Equiv.refl _
  have hcomp : cutChooseAlloc v picker P = pairAlloc P.1 P.2 ∘ e := by
    funext j
    fin_cases picker
    · by_cases h : v 0 P.2 ≤ v 0 P.1 <;> fin_cases j <;> simp [cutChooseAlloc, e, h]
    · by_cases h : v 1 P.2 ≤ v 1 P.1 <;> fin_cases j <;> simp [cutChooseAlloc, e, h]
  rw [hcomp]; exact isAllocationOn_comp_equiv hP e

lemma cutChooseAlloc_picker_val (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    v picker (cutChooseAlloc v picker P picker) = max (v picker P.1) (v picker P.2) := by
  unfold cutChooseAlloc; simp only [↓reduceIte]; split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

lemma cutChooseAlloc_other_val (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    v (1 - picker) (cutChooseAlloc v picker P (1 - picker)) =
      if v picker P.2 ≤ v picker P.1 then v (1 - picker) P.2 else v (1 - picker) P.1 := by
  have hne : (1 - picker) ≠ picker := by fin_cases picker <;> decide
  unfold cutChooseAlloc; simp only [hne, ↓reduceIte]; split_ifs <;> rfl

lemma cutChooseAlloc_cases (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    (cutChooseAlloc v picker P (1 - picker) = P.1 ∧ cutChooseAlloc v picker P picker = P.2) ∨
    (cutChooseAlloc v picker P (1 - picker) = P.2 ∧ cutChooseAlloc v picker P picker = P.1) := by
  have hne : (1 - picker) ≠ picker := by fin_cases picker <;> decide
  unfold cutChooseAlloc; simp only [hne, ↓reduceIte]; split_ifs
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

lemma cutChooseAlloc_efx {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (picker : Fin 2) {P : Set α × Set α}
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2))
    (hother_efx : ∀ k, IsEFXSatisfied (v (1 - picker)) (pairAlloc P.1 P.2) k) :
    IsEFX v (cutChooseAlloc v picker P) := by
  rw [isEFX_iff]; intro i
  by_cases hi : i = picker
  · subst hi
    refine top_isEFXSatisfied hM (hv i) (hnn i) (cutChooseAlloc_alloc v i hP) fun k ↦ ?_
    rw [cutChooseAlloc_picker_val v i P]
    by_cases hk : k = i
    · subst hk; rw [cutChooseAlloc_picker_val v k P]
    · have hk_eq : k = 1 - i := by fin_cases i <;> fin_cases k <;> simp_all
      subst hk_eq
      rcases cutChooseAlloc_cases v i P with ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [h1]; exact le_max_left _ _
      · rw [h2]; exact le_max_right _ _
  · have hi_eq : i = 1 - picker := by fin_cases picker <;> fin_cases i <;> simp_all
    subst hi_eq; rw [isEFXSatisfied_iff]; intro k hk
    have hk_eq : k = picker := by fin_cases picker <;> fin_cases k <;> simp_all
    subst hk_eq
    have hne : (1 - k) ≠ k := by fin_cases k <;> decide
    unfold cutChooseAlloc; simp only [hne, ↓reduceIte]; split_ifs
    · simpa using (isEFXSatisfied_iff.mp (hother_efx 1)) 0 (by decide)
    · simpa using (isEFXSatisfied_iff.mp (hother_efx 0)) 1 (by decide)

/-- Output structure of Algorithm 4 (`alg:two-agents-efx`): either a single envy-free EFX
allocation (`single`), or two bipartitions `(A0, A1)` for a uniform 50/50 lottery. -/
inductive TwoAgentOutcome (α : Type*) where
  | single (cutter : Fin 2) (P : Set α × Set α)
  | pair (A0 A1 : Set α × Set α)

/-- Validity predicate for a `TwoAgentOutcome`. -/
def TwoAgentOutcome.Valid (M : Set α) : TwoAgentOutcome α → Prop
  | .single _ P => GameTheory.IsAllocationOn M (pairAlloc P.1 P.2)
  | .pair A0 A1 => GameTheory.IsAllocationOn M (pairAlloc A0.1 A0.2) ∧
      GameTheory.IsAllocationOn M (pairAlloc A1.1 A1.2)

/-- Convert a valid `TwoAgentOutcome` into its induced `RandomizedAllocation` (support 1 or 2). -/
noncomputable def TwoAgentOutcome.toLottery {M : Set α} (v : Fin 2 → Set α → ℝ)
    (out : TwoAgentOutcome α) (hvalid : out.Valid M) : RandomizedAllocation M 2 :=
  match out with
  | .single cutter P =>
      uniformLottery (k := 1) (fun _ ↦ cutChooseAlloc v (1 - cutter) P)
        (fun _ ↦ cutChooseAlloc_alloc v (1 - cutter) hvalid)
  | .pair A0 A1 =>
      uniformLottery (k := 2)
        (fun t ↦ if t = 0 then cutChooseAlloc v 1 A0 else cutChooseAlloc v 0 A1)
        (fun t ↦ by fin_cases t; exacts [cutChooseAlloc_alloc v 1 hvalid.1,
          cutChooseAlloc_alloc v 0 hvalid.2])

/-- Recursive `while` loop of Algorithm 4 (`alg:two-agents-efx`) with fuel `2 * |M| + 1`. -/
noncomputable def twoAgentWhile {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ) :
    ℕ → (Set α × Set α) → (Set α × Set α) → TwoAgentOutcome α
  | 0, A0, A1 => .pair A0 A1
  | fuel + 1, A0, A1 =>
      open scoped Classical in
      if v 1 A1.1 < v 1 A0.1 then
        let A1' := localSearch hM (v 1) A0.1 A0.2
        if earlyCond v (fun i ↦ if i = 0 then A0 else A1') 0 then .single 0 A0
        else if earlyCond v (fun i ↦ if i = 0 then A0 else A1') 1 then .single 1 A1'
        else if ∀ k, IsEFXSatisfied (v 0) (pairAlloc A1'.1 A1'.2) k then
          if v 0 A0.1 < v 0 A1'.1 then .pair A1' A1' else .pair A0 A1'
        else twoAgentWhile hM v fuel A0 A1'
      else if v 0 A0.1 < v 0 A1.1 then
        let A0' := localSearch hM (v 0) A1.1 A1.2
        if earlyCond v (fun i ↦ if i = 0 then A0' else A1) 0 then .single 0 A0'
        else if earlyCond v (fun i ↦ if i = 0 then A0' else A1) 1 then .single 1 A1
        else if ∀ k, IsEFXSatisfied (v 1) (pairAlloc A0'.1 A0'.2) k then
          if v 1 A1.1 < v 1 A0'.1 then .pair A0' A0' else .pair A0' A1
        else twoAgentWhile hM v fuel A0' A1
      else .pair A0 A1

/-- Algorithm 4 (`alg:two-agents-efx`): takes initial bipartitions `X0, X1` of `M`, runs
`LocalSearch` to seed `(A0, A1)`, checks early return, and runs `twoAgentWhile` for at most
`2 * |M| + 1` iterations. -/
noncomputable def twoAgentBoBW {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ)
    (X0 X1 : Set α × Set α) : TwoAgentOutcome α :=
  open scoped Classical in
  let A0 := localSearch hM (v 0) X0.1 X0.2
  let A1 := localSearch hM (v 1) X1.1 X1.2
  if earlyCond v (fun i ↦ if i = 0 then A0 else A1) 0 then .single 0 A0
  else if earlyCond v (fun i ↦ if i = 0 then A0 else A1) 1 then .single 1 A1
  else twoAgentWhile hM v (2 * hM.toFinset.card + 1) A0 A1

/-- Explicit companion-pair extractor from `twoAgentBoBW` (used in Stage 3 of the 3-agent
polynomial-time algorithm): always returns two EFX bipartitions `(A0, A1)`. -/
noncomputable def twoAgentBoBWEfxPair {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ)
    (X0 X1 : Set α × Set α) : (Set α × Set α) × (Set α × Set α) :=
  open scoped Classical in
  match twoAgentBoBW hM v X0 X1 with
  | .pair A0 A1 => (A0, A1)
  | .single 0 P =>
      let A1 := if min (v 1 P.1) (v 1 P.2) ≤ min (v 1 X1.1) (v 1 X1.2)
        then localSearch hM (v 1) X1.1 X1.2 else localSearch hM (v 1) P.1 P.2
      (P, A1)
  | .single 1 P =>
      let A0 := if min (v 0 P.1) (v 0 P.2) ≤ min (v 0 X0.1) (v 0 X0.2)
        then localSearch hM (v 0) X0.1 X0.2 else localSearch hM (v 0) P.1 P.2
      (A0, P)

private noncomputable def gapPotential {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ)
    (A0 A1 : Set α × Set α) : ℕ :=
  open scoped Classical in
  (hM.toFinset.filter (fun g ↦ v 0 {g} < v 0 A0.2 - v 0 A0.1)).card +
  (hM.toFinset.filter (fun g ↦ v 1 {g} < v 1 A1.2 - v 1 A1.1)).card

private lemma gapPotential_le {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ)
    (A0 A1 : Set α × Set α) : gapPotential hM v A0 A1 ≤ 2 * hM.toFinset.card := by
  classical
  unfold gapPotential
  have h1 := Finset.card_filter_le hM.toFinset (fun g ↦ v 0 {g} < v 0 A0.2 - v 0 A0.1)
  have h2 := Finset.card_filter_le hM.toFinset (fun g ↦ v 1 {g} < v 1 A1.2 - v 1 A1.1)
  omega

private def OutcomeSpec {M : Set α} (v : Fin 2 → Set α → ℝ) (θ0 θ1 : ℝ)
    (out : TwoAgentOutcome α) : Prop :=
  match out with
  | .single cutter P =>
      GameTheory.IsAllocationOn M (pairAlloc P.1 P.2) ∧
      (∀ k, IsEFXSatisfied (v cutter) (pairAlloc P.1 P.2) k) ∧
      v cutter P.1 ≤ v cutter P.2 ∧
      (if cutter = 0 then θ0 else θ1) ≤ v cutter P.1 ∧
      earlyCond v (fun _ ↦ P) cutter ∧
      θ0 ≤ v 0 (cutChooseAlloc v (1 - cutter) P 0) ∧
      θ1 ≤ v 1 (cutChooseAlloc v (1 - cutter) P 1)
  | .pair A0 A1 =>
      GameTheory.IsAllocationOn M (pairAlloc A0.1 A0.2) ∧
      GameTheory.IsAllocationOn M (pairAlloc A1.1 A1.2) ∧
      (∀ k, IsEFXSatisfied (v 0) (pairAlloc A0.1 A0.2) k) ∧
      (∀ k, IsEFXSatisfied (v 1) (pairAlloc A1.1 A1.2) k) ∧
      v 0 A0.1 ≤ v 0 A0.2 ∧ v 1 A1.1 ≤ v 1 A1.2 ∧
      θ0 ≤ v 0 A0.1 ∧ θ1 ≤ v 1 A1.1 ∧
      v 0 A1.1 ≤ v 0 A0.1 ∧ v 1 A0.1 ≤ v 1 A1.1

private lemma picker_ge_half {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (picker : Fin 2) {P : Set α × Set α}
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2)) :
    v picker M / 2 ≤ v picker (cutChooseAlloc v picker P picker) := by
  have hs : v picker P.1 + v picker P.2 = v picker M := by
    simpa [Fin.sum_univ_two] using ((hv picker).sum_of_isAllocationOn hP hM).symm
  rw [cutChooseAlloc_picker_val v picker P]
  rcases le_total (v picker P.1) (v picker P.2) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma cutter_ge_half_of_early {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (cutter : Fin 2) {P : Set α × Set α}
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2))
    (hle : v cutter P.1 ≤ v cutter P.2)
    (hearly : v cutter P.1 = v cutter P.2 ∨ v (1 - cutter) P.2 ≤ v (1 - cutter) P.1) :
    v cutter M / 2 ≤ v cutter (cutChooseAlloc v (1 - cutter) P cutter) := by
  have hs : v cutter P.1 + v cutter P.2 = v cutter M := by
    simpa [Fin.sum_univ_two] using ((hv cutter).sum_of_isAllocationOn hP hM).symm
  have h1 : 1 - (1 - cutter) = cutter := by fin_cases cutter <;> decide
  have hcval := cutChooseAlloc_other_val v (1 - cutter) P
  rw [h1] at hcval; rw [hcval]
  split_ifs with hpref
  · linarith
  · rcases hearly with heq | hle'
    · linarith
    · exact (hpref hle').elim

private lemma single_early_spec {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) {cutter : Fin 2} {P : Set α × Set α}
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2))
    (hefx : ∀ k, IsEFXSatisfied (v cutter) (pairAlloc P.1 P.2) k)
    (hle : v cutter P.1 ≤ v cutter P.2)
    (hearly : v cutter P.1 = v cutter P.2 ∨ v (1 - cutter) P.2 ≤ v (1 - cutter) P.1)
    {θ0 θ1 : ℝ} (hθ0 : θ0 ≤ v 0 M / 2) (hθ1 : θ1 ≤ v 1 M / 2)
    (hθc : (if cutter = 0 then θ0 else θ1) ≤ v cutter P.1) :
    OutcomeSpec (M := M) v θ0 θ1 (.single cutter P) := by
  have hp := picker_ge_half hM hv (1 - cutter) hP
  have hc := cutter_ge_half_of_early hM hv cutter hP hle hearly
  refine ⟨hP, hefx, hle, hθc, hearly, ?_, ?_⟩
  · fin_cases cutter; exacts [hθ0.trans hc, hθ0.trans (by simpa using hp)]
  · fin_cases cutter; exacts [hθ1.trans (by simpa using hp), hθ1.trans hc]

/-- Shared lemma proving `LocalSearch` performed a swap when `A'` is not EFX for the other agent
and `v_other A'.1 < v_other A'.2`. -/
private lemma ls_must_swap {M : Set α} (hM : M.Finite) {u w : Set α → ℝ}
    (hu : GameTheory.IsAdditiveOn M u) (hnnu : GameTheory.IsNonnegOn M u)
    {P : Set α × Set α} (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2))
    (hefx_u : ∀ k, IsEFXSatisfied u (pairAlloc P.1 P.2) k)
    (hw_le : w P.1 ≤ w P.2)
    {P' : Set α × Set α} (hspec : LocalSearchSpec M w P.1 P.2 P')
    (hnot_efx : ¬ ∀ k, IsEFXSatisfied u (pairAlloc P'.1 P'.2) k)
    (hu_lt : u P'.1 < u P'.2) :
    ∃ g ∈ M, w P'.2 - w P'.1 < w {g} ∧ w {g} < w P.2 - w P.1 := by
  have horient := orientPair_eq_of_le w hw_le
  rcases hspec.progress with (⟨hEq1, hEq2⟩ | ⟨hAsub, g, hgB, hBsub⟩) | hsw
  · rw [horient] at hEq1 hEq2
    exact (hnot_efx fun k ↦ by rw [hEq1, hEq2]; exact hefx_u k).elim
  · rw [horient] at hAsub hgB hBsub
    have hP'0 : P'.1 ⊆ M := by simpa using hspec.alloc.subset 0
    have hP1 : P.2 ⊆ M := by simpa using hP.subset 1
    have hle1 : u P.1 ≤ u P'.1 := hu.mono_of_isNonnegOn hnnu hAsub hP'0 (hM.subset hP'0)
    have hle2 : u P'.2 ≤ u (P.2 \ {g}) :=
      hu.mono_of_isNonnegOn hnnu hBsub (Set.sdiff_subset.trans hP1)
        (hM.subset (Set.sdiff_subset.trans hP1))
    have hefx_g := (efxDominates_iff.mp ((isEFXSatisfied_iff.mp (hefx_u 0)) 1 (by decide))) g
      (by simpa using hgB)
    simp only [pairAlloc_zero, pairAlloc_one] at hefx_g
    linarith
  · rwa [horient] at hsw

private lemma filter_gap_card_lt {M : Set α} (hM : M.Finite) (w : Set α → ℝ)
    {d1 d2 : ℝ} (hd : d1 < d2) {g : α} (hgM : g ∈ M) (hg1 : d1 < w {g}) (hg2 : w {g} < d2) :
    open scoped Classical in
    (hM.toFinset.filter (fun x ↦ w {x} < d1)).card <
      (hM.toFinset.filter (fun x ↦ w {x} < d2)).card := by
  classical
  have hsub : hM.toFinset.filter (fun x ↦ w {x} < d1) ⊆
      hM.toFinset.filter (fun x ↦ w {x} < d2) := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hd⟩
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨g, ?_, ?_⟩)
  · exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hM).mpr hgM, hg2⟩
  · simp only [Finset.mem_filter, not_and, not_lt]; intro _; exact le_of_lt hg1

private lemma twoAgentWhile_spec {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {θ0 θ1 : ℝ} (hθ0 : θ0 ≤ v 0 M / 2) (hθ1 : θ1 ≤ v 1 M / 2) :
    ∀ (fuel : ℕ) (A0 A1 : Set α × Set α),
      gapPotential hM v A0 A1 < fuel →
      GameTheory.IsAllocationOn M (pairAlloc A0.1 A0.2) →
      GameTheory.IsAllocationOn M (pairAlloc A1.1 A1.2) →
      (∀ k, IsEFXSatisfied (v 0) (pairAlloc A0.1 A0.2) k) →
      (∀ k, IsEFXSatisfied (v 1) (pairAlloc A1.1 A1.2) k) →
      v 0 A0.1 < v 0 A0.2 → v 1 A0.1 < v 1 A0.2 →
      v 1 A1.1 < v 1 A1.2 → v 0 A1.1 < v 0 A1.2 →
      θ0 ≤ v 0 A0.1 → θ1 ≤ v 1 A1.1 →
      OutcomeSpec (M := M) v θ0 θ1 (twoAgentWhile hM v fuel A0 A1)
  | 0, _, _, hlt, _, _, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, A0, A1, hpot, hA0, hA1, hefx0, hefx1, h00, h10, h11, h01, hθ0_le, hθ1_le => by
    unfold twoAgentWhile; dsimp only
    split_ifs with hcond0 hearly0 hearly1 hbothEFX hupd0 hcond1 hearly0' hearly1' hbothEFX' hupd1
    · exact single_early_spec hM hv hA0 hefx0 (le_of_lt h00) hearly0 hθ0 hθ1 (by simpa using hθ0_le)
    · have hsp := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      have h1_ge : v 1 A0.1 ≤ v 1 (localSearch hM (v 1) A0.1 A0.2).1 := by
        simpa [min_eq_left (le_of_lt h10)] using hsp.min_ge
      exact single_early_spec hM hv hsp.alloc hsp.efx hsp.le hearly1 hθ0 hθ1
        (by simpa using hθ1_le.trans ((le_of_lt hcond0).trans h1_ge))
    · have hsp := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      simp only [earlyCond, not_or, not_le] at hearly1
      have h1_ge : v 1 A0.1 ≤ v 1 (localSearch hM (v 1) A0.1 A0.2).1 := by
        simpa [min_eq_left (le_of_lt h10)] using hsp.min_ge
      exact ⟨hsp.alloc, hsp.alloc, hbothEFX, hsp.efx, le_of_lt hearly1.2, hsp.le,
        hθ0_le.trans (le_of_lt hupd0), hθ1_le.trans ((le_of_lt hcond0).trans h1_ge), le_rfl, le_rfl⟩
    · push Not at hupd0
      have hsp := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      have h1_ge : v 1 A0.1 ≤ v 1 (localSearch hM (v 1) A0.1 A0.2).1 := by
        simpa [min_eq_left (le_of_lt h10)] using hsp.min_ge
      exact ⟨hA0, hsp.alloc, hefx0, hsp.efx, le_of_lt h00, hsp.le,
        hθ0_le, hθ1_le.trans ((le_of_lt hcond0).trans h1_ge), hupd0, h1_ge⟩
    · set A1' := localSearch hM (v 1) A0.1 A0.2
      have hsp := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      simp only [earlyCond, not_or, not_le] at hearly1
      have h1_ge : v 1 A0.1 ≤ v 1 A1'.1 := by simpa [min_eq_left (le_of_lt h10)] using hsp.min_ge
      obtain ⟨g, hgM, hg1, hg2⟩ :=
        ls_must_swap hM (hv 0) (hnn 0) hA0 hefx0 (le_of_lt h10) hsp hbothEFX hearly1.2
      have hsumA0 : v 1 A0.1 + v 1 A0.2 = v 1 M := by
        simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA0 hM).symm
      have hsumA1 : v 1 A1.1 + v 1 A1.2 = v 1 M := by
        simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA1 hM).symm
      have hsumA1' : v 1 A1'.1 + v 1 A1'.2 = v 1 M := by
        simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hsp.alloc hM).symm
      have hclt := filter_gap_card_lt hM (v 1)
        (d1 := v 1 A1'.2 - v 1 A1'.1) (d2 := v 1 A1.2 - v 1 A1.1)
        (by linarith) hgM hg1 (by linarith)
      have hpot_lt : gapPotential hM v A0 A1' < gapPotential hM v A0 A1 := by
        unfold gapPotential; omega
      exact twoAgentWhile_spec hM hv hnn hθ0 hθ1 fuel A0 A1' (by omega) hA0 hsp.alloc hefx0 hsp.efx
        h00 h10 (lt_of_le_of_ne hsp.le hearly1.1) hearly1.2 hθ0_le
        (hθ1_le.trans ((le_of_lt hcond0).trans h1_ge))
    · have hsp := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      have h0_ge : v 0 A1.1 ≤ v 0 (localSearch hM (v 0) A1.1 A1.2).1 := by
        simpa [min_eq_left (le_of_lt h01)] using hsp.min_ge
      exact single_early_spec hM hv hsp.alloc hsp.efx hsp.le hearly0' hθ0 hθ1
        (by simpa using hθ0_le.trans ((le_of_lt hcond1).trans h0_ge))
    · exact single_early_spec hM hv hA1 hefx1 (le_of_lt h11) hearly1' hθ0 hθ1
        (by simpa using hθ1_le)
    · have hsp := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      simp only [earlyCond, not_or, not_le] at hearly0'
      have h0_ge : v 0 A1.1 ≤ v 0 (localSearch hM (v 0) A1.1 A1.2).1 := by
        simpa [min_eq_left (le_of_lt h01)] using hsp.min_ge
      exact ⟨hsp.alloc, hsp.alloc, hsp.efx, hbothEFX', hsp.le, le_of_lt hearly0'.2,
        hθ0_le.trans ((le_of_lt hcond1).trans h0_ge), hθ1_le.trans (le_of_lt hupd1), le_rfl, le_rfl⟩
    · push Not at hupd1
      have hsp := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      have h0_ge : v 0 A1.1 ≤ v 0 (localSearch hM (v 0) A1.1 A1.2).1 := by
        simpa [min_eq_left (le_of_lt h01)] using hsp.min_ge
      exact ⟨hsp.alloc, hA1, hsp.efx, hefx1, hsp.le, le_of_lt h11,
        hθ0_le.trans ((le_of_lt hcond1).trans h0_ge), hθ1_le, h0_ge, hupd1⟩
    · set A0' := localSearch hM (v 0) A1.1 A1.2
      have hsp := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      simp only [earlyCond, not_or, not_le] at hearly0'
      have h0_ge : v 0 A1.1 ≤ v 0 A0'.1 := by simpa [min_eq_left (le_of_lt h01)] using hsp.min_ge
      obtain ⟨g, hgM, hg1, hg2⟩ :=
        ls_must_swap hM (hv 1) (hnn 1) hA1 hefx1 (le_of_lt h01) hsp hbothEFX' hearly0'.2
      have hsumA0 : v 0 A0.1 + v 0 A0.2 = v 0 M := by
        simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA0 hM).symm
      have hsumA1 : v 0 A1.1 + v 0 A1.2 = v 0 M := by
        simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA1 hM).symm
      have hsumA0' : v 0 A0'.1 + v 0 A0'.2 = v 0 M := by
        simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hsp.alloc hM).symm
      have hclt := filter_gap_card_lt hM (v 0)
        (d1 := v 0 A0'.2 - v 0 A0'.1) (d2 := v 0 A0.2 - v 0 A0.1)
        (by linarith) hgM hg1 (by linarith)
      have hpot_lt : gapPotential hM v A0' A1 < gapPotential hM v A0 A1 := by
        unfold gapPotential; omega
      exact twoAgentWhile_spec hM hv hnn hθ0 hθ1 fuel A0' A1 (by omega) hsp.alloc hA1 hsp.efx hefx1
        (lt_of_le_of_ne hsp.le hearly0'.1) hearly0'.2 h11 h01
        (hθ0_le.trans ((le_of_lt hcond1).trans h0_ge)) hθ1_le
    · push Not at hcond0 hcond1
      exact ⟨hA0, hA1, hefx0, hefx1, le_of_lt h00, le_of_lt h11, hθ0_le, hθ1_le, hcond1, hcond0⟩

private lemma twoAgentBoBW_outcomeSpec {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    OutcomeSpec (M := M) v (min (v 0 X0.1) (v 0 X0.2)) (min (v 1 X1.1) (v 1 X1.2))
      (twoAgentBoBW hM v X0 X1) := by
  have hsumX0 : v 0 X0.1 + v 0 X0.2 = v 0 M := by
    simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hX0 hM).symm
  have hsumX1 : v 1 X1.1 + v 1 X1.2 = v 1 M := by
    simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hX1 hM).symm
  have hθ0 : min (v 0 X0.1) (v 0 X0.2) ≤ v 0 M / 2 := by
    rcases le_total (v 0 X0.1) (v 0 X0.2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hθ1 : min (v 1 X1.1) (v 1 X1.2) ≤ v 1 M / 2 := by
    rcases le_total (v 1 X1.1) (v 1 X1.2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hsp0 := lemma_localSearch_spec hM (hv 0) (hnn 0) hX0
  have hsp1 := lemma_localSearch_spec hM (hv 1) (hnn 1) hX1
  unfold twoAgentBoBW; dsimp only; split_ifs with he0 he1
  · exact single_early_spec hM hv hsp0.alloc hsp0.efx hsp0.le he0 hθ0 hθ1
      (by simpa using hsp0.min_ge)
  · exact single_early_spec hM hv hsp1.alloc hsp1.efx hsp1.le he1 hθ0 hθ1
      (by simpa using hsp1.min_ge)
  · simp only [earlyCond, not_or, not_le] at he0 he1
    exact twoAgentWhile_spec hM hv hnn hθ0 hθ1 (2 * hM.toFinset.card + 1) _ _
      (Nat.lt_succ_of_le (gapPotential_le hM v _ _)) hsp0.alloc hsp1.alloc hsp0.efx hsp1.efx
      (lt_of_le_of_ne hsp0.le he0.1) he0.2 (lt_of_le_of_ne hsp1.le he1.1) he1.2
      hsp0.min_ge hsp1.min_ge

/-- Validity of `twoAgentBoBW hM v X0 X1`, enabling direct conversion via `.toLottery`. -/
theorem twoAgentBoBW_valid {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    (twoAgentBoBW hM v X0 X1).Valid M := by
  have hout := twoAgentBoBW_outcomeSpec hM hv hnn hX0 hX1
  cases hres : twoAgentBoBW hM v X0 X1 with
  | single cutter P => rw [hres] at hout; exact hout.1
  | pair A0 A1 => rw [hres] at hout; exact ⟨hout.1, hout.2.1⟩

/-- Explicit lottery produced by Algorithm 4 (`twoAgentBoBW`). -/
noncomputable def twoAgentBoBWLottery {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) : RandomizedAllocation M 2 :=
  (twoAgentBoBW hM v X0 X1).toLottery v (twoAgentBoBW_valid hM hv hnn hX0 hX1)

private lemma twoAgentBoBW_single_lottery_spec {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {θ0 θ1 : ℝ} {cutter : Fin 2} {P : Set α × Set α}
    (hout : OutcomeSpec (M := M) v θ0 θ1 (.single cutter P)) :
    let μ := (TwoAgentOutcome.single cutter P).toLottery v hout.1
    μ.supportSize ≤ 2 ∧ IsExAnteEF μ v ∧ IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧ (∀ t, θ0 ≤ v 0 (μ.alloc t 0) ∧ θ1 ≤ v 1 (μ.alloc t 1)) := by
  obtain ⟨hP, hefxP, hleP, _, hearlyP, hv0P, hv1P⟩ := hout
  let Z := cutChooseAlloc v (1 - cutter) P
  have hZ_alloc : GameTheory.IsAllocationOn M Z := cutChooseAlloc_alloc v (1 - cutter) hP
  have hZ_sum : ∀ i, v i (Z 0) + v i (Z 1) = v i M := fun i ↦ by
    simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hZ_alloc hM).symm
  have hp := picker_ge_half hM hv (1 - cutter) hP
  have hc := cutter_ge_half_of_early hM hv cutter hP hleP hearlyP
  have hZ0_ge : v 0 M / 2 ≤ v 0 (Z 0) := by
    fin_cases cutter; exacts [hc, by simpa [Z] using hp]
  have hZ1_ge : v 1 M / 2 ≤ v 1 (Z 1) := by
    fin_cases cutter; exacts [by simpa [Z] using hp, hc]
  have h1 : 1 - (1 - cutter) = cutter := by fin_cases cutter <;> decide
  have hZ_efx : IsEFX v Z :=
    cutChooseAlloc_efx hM hv hnn (1 - cutter) hP (by simpa [h1] using hefxP)
  have hef : IsExAnteEF ((TwoAgentOutcome.single cutter P).toLottery v hP) v := by
    rw [isExAnteEF_iff]; intro i j
    simp only [TwoAgentOutcome.toLottery, uniformLottery_expectedVal, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, div_one]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [hZ_sum 0, hZ_sum 1]
  refine ⟨by simp [TwoAgentOutcome.toLottery], hef,
    isExAnteEF_imp_isExAnteProp hM hv hef, ?_, ?_⟩
  · dsimp only [TwoAgentOutcome.toLottery]
    rw [uniformLottery_forall_alloc]; intro _; exact hZ_efx
  · dsimp only [TwoAgentOutcome.toLottery]
    rw [uniformLottery_forall_alloc (P := fun A ↦ θ0 ≤ v 0 (A 0) ∧ θ1 ≤ v 1 (A 1))]
    intro _; exact ⟨hv0P, hv1P⟩

private lemma twoAgentBoBW_pair_lottery_spec {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {θ0 θ1 : ℝ} (hθ0 : θ0 ≤ v 0 M / 2) (hθ1 : θ1 ≤ v 1 M / 2) {A0 A1 : Set α × Set α}
    (hout : OutcomeSpec (M := M) v θ0 θ1 (.pair A0 A1)) :
    let μ := (TwoAgentOutcome.pair A0 A1).toLottery v ⟨hout.1, hout.2.1⟩
    μ.supportSize ≤ 2 ∧ IsExAnteEF μ v ∧ IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧ (∀ t, θ0 ≤ v 0 (μ.alloc t 0) ∧ θ1 ≤ v 1 (μ.alloc t 1)) := by
  obtain ⟨hA0, hA1, hefx0, hefx1, hle0, hle1, hθ0_le, hθ1_le, h01_le, h10_le⟩ := hout
  let Z0 := cutChooseAlloc v 1 A0; let Z1 := cutChooseAlloc v 0 A1
  have hZ0_sum : ∀ i, v i (Z0 0) + v i (Z0 1) = v i M := fun i ↦ by
    simpa [Fin.sum_univ_two] using
      ((hv i).sum_of_isAllocationOn (cutChooseAlloc_alloc v 1 hA0) hM).symm
  have hZ1_sum : ∀ i, v i (Z1 0) + v i (Z1 1) = v i M := fun i ↦ by
    simpa [Fin.sum_univ_two] using
      ((hv i).sum_of_isAllocationOn (cutChooseAlloc_alloc v 0 hA1) hM).symm
  have hA0_sum : v 1 A0.1 + v 1 A0.2 = v 1 M := by
    simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA0 hM).symm
  have hA1_sum : v 0 A1.1 + v 0 A1.2 = v 0 M := by
    simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA1 hM).symm
  have hZ0_0 : v 0 A0.1 ≤ v 0 (Z0 0) := by
    have ho := cutChooseAlloc_other_val v 1 A0; simp only [show (1 : Fin 2) - 1 = 0 by decide] at ho
    dsimp only [Z0]; rw [ho]; split_ifs; exacts [hle0, le_rfl]
  have hZ1_1 : v 1 A1.1 ≤ v 1 (Z1 1) := by
    have ho := cutChooseAlloc_other_val v 0 A1; simp only [show (1 : Fin 2) - 0 = 1 by decide] at ho
    dsimp only [Z1]; rw [ho]; split_ifs; exacts [hle1, le_rfl]
  have hZ1_0_ge : v 0 A1.2 ≤ v 0 (Z1 0) := by
    dsimp only [Z1]; rw [cutChooseAlloc_picker_val v 0 A1]; exact le_max_right _ _
  have hZ0_1_ge : v 1 A0.2 ≤ v 1 (Z0 1) := by
    dsimp only [Z0]; rw [cutChooseAlloc_picker_val v 1 A0]; exact le_max_right _ _
  have hef : IsExAnteEF ((TwoAgentOutcome.pair A0 A1).toLottery v ⟨hA0, hA1⟩) v := by
    rw [isExAnteEF_iff]; intro i j
    simp only [TwoAgentOutcome.toLottery, uniformLottery_expectedVal, Fin.sum_univ_two,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [hZ0_sum 0, hZ1_sum 0, hZ0_sum 1, hZ1_sum 1]
  refine ⟨by simp [TwoAgentOutcome.toLottery], hef, isExAnteEF_imp_isExAnteProp hM hv hef, ?_, ?_⟩
  · dsimp only [TwoAgentOutcome.toLottery]; rw [uniformLottery_forall_alloc]; intro t; fin_cases t
    · exact cutChooseAlloc_efx hM hv hnn 1 hA0 (by simpa using hefx0)
    · exact cutChooseAlloc_efx hM hv hnn 0 hA1 (by simpa using hefx1)
  · dsimp only [TwoAgentOutcome.toLottery]
    rw [uniformLottery_forall_alloc (P := fun A ↦ θ0 ≤ v 0 (A 0) ∧ θ1 ≤ v 1 (A 1))]
    intro t; fin_cases t
    · exact ⟨hθ0_le.trans hZ0_0, hθ1.trans (picker_ge_half hM hv 1 hA0)⟩
    · exact ⟨hθ0.trans (picker_ge_half hM hv 0 hA1), hθ1_le.trans hZ1_1⟩

private lemma twoAgentBoBW_outcome_lottery_spec {M : Set α} (hM : M.Finite)
    {v : Fin 2 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {θ0 θ1 : ℝ}
    (hθ0 : θ0 ≤ v 0 M / 2) (hθ1 : θ1 ≤ v 1 M / 2)
    (out : TwoAgentOutcome α) (hout : OutcomeSpec (M := M) v θ0 θ1 out) (hv' : out.Valid M) :
    let μ := out.toLottery v hv'
    μ.supportSize ≤ 2 ∧ IsExAnteEF μ v ∧ IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧ (∀ t, θ0 ≤ v 0 (μ.alloc t 0) ∧ θ1 ≤ v 1 (μ.alloc t 1)) := by
  cases out with
  | single cutter P => exact twoAgentBoBW_single_lottery_spec hM hv hnn hout
  | pair A0 A1 => exact twoAgentBoBW_pair_lottery_spec hM hv hnn hθ0 hθ1 hout

/-- Theorem C.1 (`thm:alg3-ef-efx`) and Lemma C.1 (`lem:min_value-lemma`):
Algorithm 4's explicit lottery `twoAgentBoBWLottery` (using loop fuel `2 * |M| + 1`) has support
size `≤ 2`, is ex-ante EF (hence ex-ante proportional), ex-post EFX, and guarantees each agent `i`
at least `min(v_i X_i.1, v_i X_i.2)` ex-post in every realized allocation. -/
theorem theorem_alg4_bobw {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    let μ := twoAgentBoBWLottery hM hv hnn hX0 hX1
    μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t, min (v 0 X0.1) (v 0 X0.2) ≤ v 0 (μ.alloc t 0) ∧
            min (v 1 X1.1) (v 1 X1.2) ≤ v 1 (μ.alloc t 1)) := by
  have hout := twoAgentBoBW_outcomeSpec hM hv hnn hX0 hX1
  have hsumX0 : v 0 X0.1 + v 0 X0.2 = v 0 M := by
    simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hX0 hM).symm
  have hsumX1 : v 1 X1.1 + v 1 X1.2 = v 1 M := by
    simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hX1 hM).symm
  have hθ0 : min (v 0 X0.1) (v 0 X0.2) ≤ v 0 M / 2 := by
    rcases le_total (v 0 X0.1) (v 0 X0.2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hθ1 : min (v 1 X1.1) (v 1 X1.2) ≤ v 1 M / 2 := by
    rcases le_total (v 1 X1.1) (v 1 X1.2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact twoAgentBoBW_outcome_lottery_spec hM hv hnn hθ0 hθ1
    (twoAgentBoBW hM v X0 X1) hout (twoAgentBoBW_valid hM hv hnn hX0 hX1)

private lemma single_companion_spec {M : Set α} (hM : M.Finite) {u : Set α → ℝ}
    (hu : GameTheory.IsAdditiveOn M u) (hnnu : GameTheory.IsNonnegOn M u)
    {X P : Set α × Set α}
    (hX : GameTheory.IsAllocationOn M (pairAlloc X.1 X.2))
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2)) :
    let Q := if min (u P.1) (u P.2) ≤ min (u X.1) (u X.2)
      then localSearch hM u X.1 X.2 else localSearch hM u P.1 P.2
    GameTheory.IsAllocationOn M (pairAlloc Q.1 Q.2) ∧
      (∀ k, IsEFXSatisfied u (pairAlloc Q.1 Q.2) k) ∧
      min (u X.1) (u X.2) ≤ min (u Q.1) (u Q.2) ∧
      min (u P.1) (u P.2) ≤ min (u Q.1) (u Q.2) := by
  classical
  dsimp only; split_ifs with h
  · have hsp := lemma_localSearch_spec hM hu hnnu hX
    exact ⟨hsp.alloc, hsp.efx, by rw [min_eq_left hsp.le]; exact hsp.min_ge,
      by rw [min_eq_left hsp.le]; exact h.trans hsp.min_ge⟩
  · have hsp := lemma_localSearch_spec hM hu hnnu hP
    exact ⟨hsp.alloc, hsp.efx, by rw [min_eq_left hsp.le]; exact (le_of_not_ge h).trans hsp.min_ge,
      by rw [min_eq_left hsp.le]; exact hsp.min_ge⟩

/-- Explicit pair-form specification of `twoAgentBoBWEfxPair` (used in Stage 3 of the 3-agent
polynomial-time BoBW algorithm in `ThreeAgentsPoly.lean`). -/
theorem twoAgentBoBW_efx_pair {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    let res := twoAgentBoBWEfxPair hM v X0 X1
    let A0 := res.1
    let A1 := res.2
    GameTheory.IsAllocationOn M (pairAlloc A0.1 A0.2) ∧
      GameTheory.IsAllocationOn M (pairAlloc A1.1 A1.2) ∧
      (∀ k, IsEFXSatisfied (v 0) (pairAlloc A0.1 A0.2) k) ∧
      (∀ k, IsEFXSatisfied (v 1) (pairAlloc A1.1 A1.2) k) ∧
      min (v 0 X0.1) (v 0 X0.2) ≤ min (v 0 A0.1) (v 0 A0.2) ∧
      min (v 1 X1.1) (v 1 X1.2) ≤ min (v 1 A1.1) (v 1 A1.2) ∧
      let Z0 := cutChooseAlloc v 1 A0
      let Z1 := cutChooseAlloc v 0 A1
      IsEFX v Z0 ∧ IsEFX v Z1 ∧
      v 0 M ≤ v 0 (Z0 0) + v 0 (Z1 0) ∧
      v 1 M ≤ v 1 (Z0 1) + v 1 (Z1 1) := by
  have hout := twoAgentBoBW_outcomeSpec hM hv hnn hX0 hX1
  have hother_ge : ∀ (picker : Fin 2) (P : Set α × Set α),
      min (v (1 - picker) P.1) (v (1 - picker) P.2) ≤
        v (1 - picker) (cutChooseAlloc v picker P (1 - picker)) := fun picker P ↦ by
    rw [cutChooseAlloc_other_val v picker P]; split_ifs; exacts [min_le_right _ _, min_le_left _ _]
  dsimp only [twoAgentBoBWEfxPair]
  cases hres : twoAgentBoBW hM v X0 X1 with
  | single cutter P =>
    rw [hres] at hout
    obtain ⟨hP, hefxP, hleP, hθcP, hearlyP, _, _⟩ := hout
    have hP_sum : ∀ i, v i P.1 + v i P.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hP hM).symm
    fin_cases cutter
    · simp only [Fin.zero_eta] at hleP hθcP hearlyP hP hefxP ⊢
      let A1 := if min (v 1 P.1) (v 1 P.2) ≤ min (v 1 X1.1) (v 1 X1.2)
        then localSearch hM (v 1) X1.1 X1.2 else localSearch hM (v 1) P.1 P.2
      obtain ⟨hA1, hA1_efx, hA1_θ, hA1_P⟩ := single_companion_spec hM (hv 1) (hnn 1) hX1 hP
      refine ⟨hP, hA1, hefxP, hA1_efx, by rw [min_eq_left hleP]; simpa using hθcP, hA1_θ,
        cutChooseAlloc_efx hM hv hnn 1 hP (by simpa using hefxP),
        cutChooseAlloc_efx hM hv hnn 0 hA1 (by simpa using hA1_efx), ?_, ?_⟩
      · have hc := cutter_ge_half_of_early hM hv 0 hP hleP hearlyP
        simp only [show (1 : Fin 2) - 0 = 1 by decide] at hc
        linarith [hc, picker_ge_half hM hv 0 hA1]
      · have h1 := cutChooseAlloc_picker_val v 1 P
        have h2 := hother_ge 0 A1; simp only [show (1 : Fin 2) - 0 = 1 by decide] at h2
        linarith [max_add_min (v 1 P.1) (v 1 P.2), hP_sum 1]
    · simp only [Fin.mk_one] at hleP hθcP hearlyP hP hefxP ⊢
      let A0 := if min (v 0 P.1) (v 0 P.2) ≤ min (v 0 X0.1) (v 0 X0.2)
        then localSearch hM (v 0) X0.1 X0.2 else localSearch hM (v 0) P.1 P.2
      obtain ⟨hA0, hA0_efx, hA0_θ, hA0_P⟩ := single_companion_spec hM (hv 0) (hnn 0) hX0 hP
      refine ⟨hA0, hP, hA0_efx, hefxP, hA0_θ, by rw [min_eq_left hleP]; simpa using hθcP,
        cutChooseAlloc_efx hM hv hnn 1 hA0 (by simpa using hA0_efx),
        cutChooseAlloc_efx hM hv hnn 0 hP (by simpa using hefxP), ?_, ?_⟩
      · have h1 := cutChooseAlloc_picker_val v 0 P
        have h2 := hother_ge 1 A0; simp only [show (1 : Fin 2) - 1 = 0 by decide] at h2
        linarith [max_add_min (v 0 P.1) (v 0 P.2), hP_sum 0]
      · have hc := cutter_ge_half_of_early hM hv 1 hP hleP hearlyP
        simp only [show (1 : Fin 2) - 1 = 0 by decide] at hc
        linarith [hc, picker_ge_half hM hv 1 hA0]
  | pair A0 A1 =>
    rw [hres] at hout
    obtain ⟨hA0, hA1, hefx0, hefx1, hle0, hle1, hθ0_le, hθ1_le, h01_le, h10_le⟩ := hout
    have hA0_sum : v 1 A0.1 + v 1 A0.2 = v 1 M := by
      simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA0 hM).symm
    have hA1_sum : v 0 A1.1 + v 0 A1.2 = v 0 M := by
      simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA1 hM).symm
    refine ⟨hA0, hA1, hefx0, hefx1, by rwa [min_eq_left hle0], by rwa [min_eq_left hle1],
      cutChooseAlloc_efx hM hv hnn 1 hA0 (by simpa using hefx0),
      cutChooseAlloc_efx hM hv hnn 0 hA1 (by simpa using hefx1), ?_, ?_⟩
    · have h0 := hother_ge 1 A0
      simp only [show (1 : Fin 2) - 1 = 0 by decide, min_eq_left hle0] at h0
      have h1 : v 0 A1.2 ≤ v 0 (cutChooseAlloc v 0 A1 0) := by
        rw [cutChooseAlloc_picker_val v 0 A1]; exact le_max_right _ _
      linarith
    · have h1 := hother_ge 0 A1
      simp only [show (1 : Fin 2) - 0 = 1 by decide, min_eq_left hle1] at h1
      have h0 : v 1 A0.2 ≤ v 1 (cutChooseAlloc v 1 A0 1) := by
        rw [cutChooseAlloc_picker_val v 1 A0]; exact le_max_right _ _
      linarith

/-- Proposition 4.1 (`the:main-2agents`):
Given two initial bipartitions `A 0` and `A 1` of `M`, the explicit Algorithm 4 lottery
`twoAgentBoBWLottery` (loop fuel `2 * |M| + 1`, support `≤ 2`) is ex-ante EF (hence ex-ante
proportional), ex-post EFX, and guarantees every agent `i` at least
`min (v i (A i 0)) (v i (A i 1))` in every realized allocation. -/
theorem proposition_main_two_agents {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {A : Fin 2 → Fin 2 → Set α} (hA : ∀ i, GameTheory.IsAllocationOn M (A i)) :
    have hX0 : GameTheory.IsAllocationOn M (pairAlloc (A 0 0) (A 0 1)) := by
      have hp : pairAlloc (A 0 0) (A 0 1) = A 0 := by funext j; fin_cases j <;> simp
      rw [hp]; exact hA 0
    have hX1 : GameTheory.IsAllocationOn M (pairAlloc (A 1 0) (A 1 1)) := by
      have hp : pairAlloc (A 1 0) (A 1 1) = A 1 := by funext j; fin_cases j <;> simp
      rw [hp]; exact hA 1
    let μ := twoAgentBoBWLottery hM hv hnn (X0 := (A 0 0, A 0 1)) (X1 := (A 1 0, A 1 1)) hX0 hX1
    μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t i, min (v i (A i 0)) (v i (A i 1)) ≤ v i (μ.alloc t i)) := by
  intro hX0 hX1
  obtain ⟨hsup, hef, hprop, hefx, hmin⟩ :=
    theorem_alg4_bobw hM hv hnn (X0 := (A 0 0, A 0 1)) (X1 := (A 1 0, A 1 1)) hX0 hX1
  refine ⟨hsup, hef, hprop, hefx, fun t i ↦ ?_⟩
  fin_cases i
  · exact (hmin t).1
  · exact (hmin t).2

/-- Initial 2-partitions computed by the 2-agent goods MMS FPTAS for `theorem_two_agents_main`. -/
noncomputable def twoAgentsFPTASInit {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ) (ε : ℝ)
    (i : Fin 2) : Set α × Set α :=
  (fptasMMS2 hM (v i) ε 0, fptasMMS2 hM (v i) ε 1)

/-- Explicit polynomial-time lottery for Theorem 1.2 (`cor:main`): runs `fptasMMS2` for each agent
and feeds the resulting partitions into Algorithm 4 (`twoAgentBoBW`). -/
noncomputable def twoAgentsFPTASLottery {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε : ℝ} (hε : 0 < ε) : RandomizedAllocation M 2 :=
  let X0 := twoAgentsFPTASInit hM v ε 0
  let X1 := twoAgentsFPTASInit hM v ε 1
  have hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2) := by
    have hp : pairAlloc X0.1 X0.2 = fptasMMS2 hM (v 0) ε := by
      funext j; fin_cases j <;> simp [X0, twoAgentsFPTASInit]
    rw [hp]; exact (fptasMMS2_spec hM (hv 0) (hnn 0) hε).1
  have hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2) := by
    have hp : pairAlloc X1.1 X1.2 = fptasMMS2 hM (v 1) ε := by
      funext j; fin_cases j <;> simp [X1, twoAgentsFPTASInit]
    rw [hp]; exact (fptasMMS2_spec hM (hv 1) (hnn 1) hε).1
  twoAgentBoBWLottery hM hv hnn hX0 hX1

/-- Theorem 1.2 (`cor:main`):
The explicit FPTAS-initialized Algorithm 4 lottery `twoAgentsFPTASLottery` (with DP table sizes
`≤ ⌈4|M|/ε⌉ + 2` and `twoAgentBoBW` fuel `2|M| + 1`) has support `≤ 2`, is ex-ante EF, ex-post EFX,
and ex-post `(1 - ε)`-MMS. -/
theorem theorem_two_agents_main {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε : ℝ} (hε : 0 < ε) :
    let μ := twoAgentsFPTASLottery hM hv hnn hε
    μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (1 - ε)) ∧
      (∀ i, (fptasMMS2Table hM (v i) ε).length ≤
        Nat.ceil (4 * (hM.toFinset.card : ℝ) / ε) + 2) := by
  obtain ⟨_, h0approx, h0tab⟩ := fptasMMS2_spec hM (hv 0) (hnn 0) hε
  obtain ⟨_, h1approx, h1tab⟩ := fptasMMS2_spec hM (hv 1) (hnn 1) hε
  dsimp only [twoAgentsFPTASLottery]
  obtain ⟨hsup, hef, hprop, hefx, hmin⟩ := theorem_alg4_bobw hM hv hnn _ _
  refine ⟨hsup, hef, hprop, hefx, fun t ↦ ?_, fun i ↦ by fin_cases i; exacts [h0tab, h1tab]⟩
  rw [isAlphaMMS_iff]; intro i; fin_cases i
  · exact (le_min (h0approx 0) (h0approx 1)).trans (hmin t).1
  · exact (le_min (h1approx 0) (h1approx 1)).trans (hmin t).2

/-- Initial 2-partitions computed by `PTAS_ALG` (`ptasBestPartition`) for
`theorem_two_agents_ptas_refined`. -/
noncomputable def twoAgentsPTASInit {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ) (ε : ℝ)
    (i : Fin 2) : Set α × Set α :=
  let k := Nat.ceil (3 / (2 * ε))
  (ptasBestPartition hM (v i) k 0, ptasBestPartition hM (v i) k 1)

/-- Explicit `PTAS_ALG`-initialized Algorithm 4 lottery for `theorem_two_agents_ptas_refined`. -/
noncomputable def twoAgentsPTASLottery {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε : ℝ} (hε : 0 < ε) : RandomizedAllocation M 2 :=
  let X0 := twoAgentsPTASInit hM v ε 0
  let X1 := twoAgentsPTASInit hM v ε 1
  have hA : ∀ i : Fin 2, GameTheory.IsAllocationOn M
      (pairAlloc (twoAgentsPTASInit hM v ε i).1 (twoAgentsPTASInit hM v ε i).2) := fun i ↦ by
    have hmem := (theorem_min_ptas hM (hv i) (hnn i) hε).1
    have hset : {x | x ∈ sortedItems hM (v i)} = M := Set.ext (mem_sortedItems_iff hM (v i))
    have halloc : GameTheory.IsAllocationOn M
        (ptasBestPartition hM (v i) (Nat.ceil (3 / (2 * ε)))) := by
      simpa [hset] using mem_ptasFamily_isAllocationOn hmem
    have hp : pairAlloc (twoAgentsPTASInit hM v ε i).1 (twoAgentsPTASInit hM v ε i).2 =
        ptasBestPartition hM (v i) (Nat.ceil (3 / (2 * ε))) := by
      funext j; fin_cases j <;> simp [twoAgentsPTASInit]
    rwa [hp]
  twoAgentBoBWLottery hM hv hnn (hA 0) (hA 1)

/-- Strengthening of Theorem 1.2 using `PTAS_ALG` (Theorem C.2, `lem:min-ptas`):
the explicit `PTAS_ALG`-initialized Algorithm 4 lottery `twoAgentsPTASLottery` (with search family
size `≤ 2^k * (|M| + 1)` and `twoAgentBoBW` fuel `2|M| + 1`) achieves ex-ante EF, ex-post EFX, and
ex-post `min(MMS_i, (1 - ε) * PROP_i)` simultaneously. -/
theorem theorem_two_agents_ptas_refined {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε : ℝ} (hε : 0 < ε) :
    let k := Nat.ceil (3 / (2 * ε))
    let μ := twoAgentsPTASLottery hM hv hnn hε
    μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t i, min (mmsVal M 2 (v i)) ((1 - ε) * propShare M 2 (v i)) ≤ v i (μ.alloc t i)) ∧
      (∀ i, (ptasFamilyList M (sortedItems hM (v i)) k).length ≤
        2 ^ k * (hM.toFinset.card + 1)) := by
  have hptas : ∀ i : Fin 2,
      min (mmsVal M 2 (v i)) ((1 - ε) * propShare M 2 (v i)) ≤
        min (v i (twoAgentsPTASInit hM v ε i).1) (v i (twoAgentsPTASInit hM v ε i).2) ∧
      (ptasFamilyList M (sortedItems hM (v i)) (Nat.ceil (3 / (2 * ε)))).length ≤
        2 ^ (Nat.ceil (3 / (2 * ε))) * (hM.toFinset.card + 1) := fun i ↦ by
    obtain ⟨_, hA_le, hε_le, _, hlen⟩ := theorem_min_ptas hM (hv i) (hnn i) hε
    refine ⟨?_, hlen⟩
    have hcomm : propShare M 2 (v i) * (1 - ε) = (1 - ε) * propShare M 2 (v i) := mul_comm _ _
    rw [← hcomm]
    exact (hε_le.trans hA_le).trans
      (le_min (GameTheory.bundleMin_le _ (v i) 0) (GameTheory.bundleMin_le _ (v i) 1))
  dsimp only [twoAgentsPTASLottery]
  obtain ⟨hsup, hef, hprop, hefx, hmin⟩ := theorem_alg4_bobw hM hv hnn _ _
  refine ⟨hsup, hef, hprop, hefx, fun t i ↦ ?_, fun i ↦ (hptas i).2⟩
  fin_cases i
  · exact (hptas 0).1.trans (hmin t).1
  · exact (hptas 1).1.trans (hmin t).2

end TwoAgentAlgorithm

end Papers.arxiv_2602_14668
