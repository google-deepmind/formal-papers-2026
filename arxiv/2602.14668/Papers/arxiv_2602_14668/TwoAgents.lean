/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.FPTAS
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
- Algorithm 5 (`localSearch`) and Lemma C.2 (`lemma_localSearch_spec` / `lem:locals-efx`),
  with an explicit `≤ |M|` iteration bound via the moved-items invariant.
- Algorithm 4 (`twoAgentBoBW`) with an explicit `≤ 2|M| + 1` while-loop iteration bound:
  Lemma C.1 (`lem:min_value-lemma`), Theorem C.1 (`theorem_alg4_bobw` / `thm:alg3-ef-efx`),
  Proposition 4.1 (`proposition_main_two_agents` / `the:main-2agents`),
  Theorem 1.2 (`theorem_two_agents_main` / `cor:main`, combined with our explicit FPTAS), and
  the refined `PTAS_ALG` strengthening (`theorem_two_agents_ptas_refined`).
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
  unfold orientPair
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

lemma orientPair_min (v : Set α → ℝ) (A B : Set α) :
    v (orientPair v A B).1 = min (v A) (v B) := by
  unfold orientPair
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

lemma orientPair_eq_of_le (v : Set α → ℝ) {A B : Set α} (h : v A ≤ v B) :
    orientPair v A B = (A, B) := by
  unfold orientPair; simp [h]

lemma orientPair_alloc {M : Set α} (v : Set α → ℝ) {A B : Set α}
    (hAB : GameTheory.IsAllocationOn M (pairAlloc A B)) :
    GameTheory.IsAllocationOn M (pairAlloc (orientPair v A B).1 (orientPair v A B).2) := by
  obtain ⟨hU, hD⟩ := isAllocationOn_pairAlloc_iff.mp hAB
  rw [isAllocationOn_pairAlloc_iff]
  unfold orientPair
  split_ifs
  · exact ⟨hU, hD⟩
  · exact ⟨by rw [Set.union_comm]; exact hU, hD.symm⟩

/-- State of `LocalSearch`: current oriented bundles `(A, B)` (`v A ≤ v B`), set of moved items
`moved`, and flag recording whether a swap has occurred (with value of first swapped item). -/
structure LocalSearchState (α : Type*) where
  /-- Smaller bundle `A` (`v A ≤ v B`). -/
  A : Set α
  /-- Larger bundle `B`. -/
  B : Set α
  /-- Items moved so far (at most `|M|`, since each item moves at most once). -/
  moved : Set α
  /-- Value of the first swapped item, if at least one swap occurred. -/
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
    unfold localSearchStep
    dsimp only
    split
    · rename_i hne'
      have hg_mem : g ∈ (hM.subset (Set.inter_subset_left :
          M ∩ lsCandidates v st.A st.B ⊆ M)).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨hgM, hgB, hglt⟩
      have hch_eq : Classical.choose (Finset.exists_max_image _ (fun x ↦ v {x}) hne') = g := by
        have hspec := Classical.choose_spec (Finset.exists_max_image _ (fun x ↦ v {x}) hne')
        set c := Classical.choose (Finset.exists_max_image _ (fun x ↦ v {x}) hne')
        by_contra hne_g
        have hc_mem : c ∈ M ∩ lsCandidates v st.A st.B := (Set.Finite.mem_toFinset _).mp hspec.1
        have hlt := huniq c hc_mem.1 hc_mem.2.1 hc_mem.2.2 hne_g
        linarith [hspec.2 g hg_mem]
      rw [hch_eq]
    · rename_i hnot
      exact (hnot ⟨g, (Set.Finite.mem_toFinset _).mpr ⟨hgM, hgB, hglt⟩⟩).elim
  rw [hstep]
  dsimp only
  split_ifs <;> rfl

lemma localSearchStep_fixed {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (st : LocalSearchState α) (hempty : ∀ x ∈ M, x ∈ st.B → ¬ v st.A + v {x} < v st.B) :
    localSearchStep hM v st = st := by
  unfold localSearchStep
  dsimp only
  split
  · rename_i hne'
    rcases hne' with ⟨x, hx⟩
    have hxm : x ∈ M ∩ lsCandidates v st.A st.B := (Set.Finite.mem_toFinset _).mp hx
    exact (hempty x hxm.1 hxm.2.1 hxm.2.2).elim
  · rfl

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
    have hg_spec := Classical.choose_spec (Finset.exists_max_image cands (fun x ↦ v {x}) hne)
    have hg_mem : g ∈ cands := hg_spec.1
    have hg_max : ∀ y ∈ cands, v {y} ≤ v {g} := hg_spec.2
    have hg_inter : g ∈ M ∩ lsCandidates v st.A st.B := (Set.Finite.mem_toFinset _).mp hg_mem
    have hgM : g ∈ M := hg_inter.1
    have hgB : g ∈ st.B := hg_inter.2.1
    have hg_lt : v st.A + v {g} < v st.B := hg_inter.2.2
    obtain ⟨hU, hD⟩ := isAllocationOn_pairAlloc_iff.mp hinv.alloc
    have hg_notA : g ∉ st.A := fun h ↦ Set.disjoint_left.mp hD h hgB
    have hg_notMoved : g ∉ st.moved := fun h ↦ by
      have := hinv.moved_B g h hgB
      linarith
    have hAsub : st.A ⊆ M := by simpa using hinv.alloc.subset 0
    have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
    have hA'val : v (insert g st.A) = v {g} + v st.A :=
      hv.insert_of_notMem hAsub (hM.subset hAsub) hgM hg_notA
    have hB'val : v (st.B \ {g}) = v st.B - v {g} :=
      hv.sdiff_singleton hBsub (hM.subset hBsub) hgB
    have halloc' : GameTheory.IsAllocationOn M (pairAlloc (insert g st.A) (st.B \ {g})) := by
      rw [isAllocationOn_pairAlloc_iff]
      refine ⟨?_, ?_⟩
      · rw [← hU]; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        by_cases hxg : x = g
        · subst hxg; simp [hgB]
        · simp [hxg]
      · rw [Set.disjoint_left]; intro x hx1 hx2
        rcases Set.mem_insert_iff.mp hx1 with rfl | hxA
        · exact hx2.2 rfl
        · exact Set.disjoint_left.mp hD hxA hx2.1
    have hcard_lt : (hM.subset hinv.moved_sub).toFinset.card <
        (hM.subset (Set.insert_subset hgM hinv.moved_sub)).toFinset.card := by
      have hset : (hM.subset (Set.insert_subset hgM hinv.moved_sub)).toFinset =
          insert g (hM.subset hinv.moved_sub).toFinset := by
        ext x; simp
      rw [hset, Finset.card_insert_of_notMem (by simp [hg_notMoved])]
      omega
    have hgnn : 0 ≤ v {g} := GameTheory.isNonnegOn_iff.mp hnn g hgM
    have hstep_eq : localSearchStep hM v st =
        if v (insert g st.A) ≤ v (st.B \ {g}) then
          { A := insert g st.A, B := st.B \ {g}, moved := insert g st.moved, swapped := st.swapped }
        else
          { A := st.B \ {g}, B := insert g st.A, moved := insert g st.moved,
            swapped := st.swapped.or (some (v {g})) } := by
      unfold localSearchStep
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hne_cands : (lsCandidates v st.A st.B).Nonempty := ⟨g, hg_inter.2⟩
    split_ifs at hstep_eq with hnoswap
    · have hinv' : LSInvariant hM v A0 B0 (localSearchStep hM v st) := by
        rw [hstep_eq]
        refine ⟨halloc', hnoswap, by linarith [hinv.min_ge], Set.insert_subset hgM hinv.moved_sub,
          ?_, ?_, ?_, ?_⟩
        · intro x hx hxB'
          rcases Set.mem_insert_iff.mp hx with rfl | hxm
          · exact (hxB'.2 rfl).elim
          · have := hinv.moved_B x hxm hxB'.1
            linarith
        · intro x hx hxA' y hyB' hylt
          have hyc : y ∈ cands := by
            rw [Set.Finite.mem_toFinset]
            exact ⟨hBsub hyB'.1, hyB'.1, by linarith⟩
          rcases Set.mem_insert_iff.mp hx with rfl | hxm
          · exact hg_max y hyc
          · have hxA : x ∈ st.A := by
              rcases Set.mem_insert_iff.mp hxA' with rfl | h
              · exact (hg_notMoved hxm).elim
              · exact h
            exact hinv.moved_A x hxm hxA y hyB'.1 (by linarith)
        · intro hnone
          obtain ⟨hA0, hB0, _⟩ := hinv.no_swap_sub hnone
          refine ⟨hA0.trans (Set.subset_insert g st.A), Set.sdiff_subset.trans hB0, ?_⟩
          intro _
          exact ⟨g, hB0 hgB, Set.sdiff_subset_sdiff_left hB0⟩
        · intro s hs
          obtain ⟨hmem, hs1, hs2⟩ := hinv.swap_gap s hs
          exact ⟨hmem, hs1, by linarith⟩
      exact ⟨hinv', fun _ ↦ by simpa [hstep_eq] using hcard_lt, fun h ↦ (h hne_cands).elim⟩
    · push Not at hnoswap
      have halloc_swap : GameTheory.IsAllocationOn M (pairAlloc (st.B \ {g}) (insert g st.A)) := by
        obtain ⟨hU', hD'⟩ := isAllocationOn_pairAlloc_iff.mp halloc'
        exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hU', hD'.symm⟩
      have hdelta_lt_g : v (insert g st.A) - v (st.B \ {g}) < v {g} := by linarith
      have hinv' : LSInvariant hM v A0 B0 (localSearchStep hM v st) := by
        rw [hstep_eq]
        refine ⟨halloc_swap, le_of_lt hnoswap, by linarith [hinv.min_ge],
          Set.insert_subset hgM hinv.moved_sub, ?_, ?_, ?_, ?_⟩
        · intro x hx hxB'
          rcases Set.mem_insert_iff.mp hx with rfl | hxm
          · exact le_of_lt hdelta_lt_g
          · have hxA : x ∈ st.A := by
              rcases Set.mem_insert_iff.mp hxB' with rfl | h
              · exact (hg_notMoved hxm).elim
              · exact h
            have hle_x := hinv.moved_A x hxm hxA g hgB (by linarith)
            linarith
        · intro x hx hxA' y _ hylt
          rcases Set.mem_insert_iff.mp hx with rfl | hxm
          · exact (hxA'.2 rfl).elim
          · have hge := hinv.moved_B x hxm hxA'.1
            linarith
        · intro hnone
          cases hsw : st.swapped <;> simp [hsw, Option.or] at hnone
        · intro s hs
          cases hsw : st.swapped with
          | none =>
            simp only [hsw, Option.or, Option.some.injEq] at hs
            subst hs
            have hsum_st : v st.A + v st.B = v M := by
              simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn hinv.alloc hM).symm
            have hsum_0 : v (orientPair v A0 B0).1 + v (orientPair v A0 B0).2 = v M := by
              simpa [Fin.sum_univ_two] using
                (hv.sum_of_isAllocationOn (orientPair_alloc v hAB0) hM).symm
            have hmin := hinv.min_ge
            rw [← orientPair_min] at hmin
            exact ⟨⟨g, hgM, rfl⟩, by linarith, hdelta_lt_g⟩
          | some s0 =>
            simp only [hsw, Option.or, Option.some.injEq] at hs
            subst hs
            obtain ⟨hmem, hs1, hs2⟩ := hinv.swap_gap s0 hsw
            exact ⟨hmem, hs1, by linarith⟩
      exact ⟨hinv', fun _ ↦ by simpa [hstep_eq] using hcard_lt, fun h ↦ (h hne_cands).elim⟩
  · have hstep_eq : localSearchStep hM v st = st := by
      unfold localSearchStep; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hne)]
    have hnocands : ¬ (lsCandidates v st.A st.B).Nonempty := by
      rintro ⟨g, hg⟩
      have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
      exact hne ⟨g, (Set.Finite.mem_toFinset _).mpr ⟨hBsub hg.1, hg⟩⟩
    exact ⟨by rwa [hstep_eq], fun h ↦ (hnocands h).elim, fun _ ↦ hstep_eq⟩

private lemma lsInvariant_loop {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A0 B0 : Set α} (hAB0 : GameTheory.IsAllocationOn M (pairAlloc A0 B0)) :
    ∀ k, ∃ hinv : LSInvariant hM v A0 B0 (localSearchLoop hM v A0 B0 k),
      (¬ (lsCandidates v (localSearchLoop hM v A0 B0 k).A
          (localSearchLoop hM v A0 B0 k).B).Nonempty) ∨
        k ≤ (hM.subset hinv.moved_sub).toFinset.card := by
  intro k
  induction k with
  | zero => exact ⟨lsInvariant_init hM v hAB0, Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨hinv, hprog⟩ := ih
    obtain ⟨hinv', hinc, hfix⟩ := lsInvariant_step hM hv hnn hAB0 hinv
    refine ⟨hinv', ?_⟩
    rcases hprog with hdone | hge
    · left
      have heq : localSearchLoop hM v A0 B0 (k + 1) = localSearchLoop hM v A0 B0 k := hfix hdone
      rwa [heq]
    · by_cases hcand : (lsCandidates v (localSearchLoop hM v A0 B0 k).A
          (localSearchLoop hM v A0 B0 k).B).Nonempty
      · right
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hge (hinc hcand))
      · left
        have heq : localSearchLoop hM v A0 B0 (k + 1) = localSearchLoop hM v A0 B0 k := hfix hcand
        rwa [heq]

/-- Lemma C.2 (`lem:locals-efx`): `LocalSearch` terminates in `≤ |M|` iterations, returning an
oriented EFX 2-allocation `(A', B')` with `v A' ≤ v B'` and `min(v A, v B) ≤ v A'` (equivalently
`|v B' - v A'| ≤ |v B - v A|`). Moreover, either no swap occurred (with explicit subset relations),
or a swap occurred creating an item `g ∈ M` whose value lies strictly between the new and old
gaps. -/
theorem lemma_localSearch_spec {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A0 B0 : Set α} (hAB0 : GameTheory.IsAllocationOn M (pairAlloc A0 B0)) :
    let p := localSearch hM v A0 B0
    GameTheory.IsAllocationOn M (pairAlloc p.1 p.2) ∧
      v p.1 ≤ v p.2 ∧
      min (v A0) (v B0) ≤ v p.1 ∧
      |v p.2 - v p.1| ≤ |v B0 - v A0| ∧
      (∀ i, IsEFXSatisfied v (pairAlloc p.1 p.2) i) ∧
      (((p.1 = (orientPair v A0 B0).1 ∧ p.2 = (orientPair v A0 B0).2) ∨
        ((orientPair v A0 B0).1 ⊆ p.1 ∧
          ∃ g ∈ (orientPair v A0 B0).2, p.2 ⊆ (orientPair v A0 B0).2 \ {g})) ∨
       (∃ g ∈ M, v p.2 - v p.1 < v {g} ∧
          v {g} < v (orientPair v A0 B0).2 - v (orientPair v A0 B0).1)) := by
  intro p
  obtain ⟨hinv, hterm⟩ := lsInvariant_loop hM hv hnn hAB0 hM.toFinset.card
  set st := localSearchLoop hM v A0 B0 hM.toFinset.card
  -- Prove no candidates remain at step `|M|`.
  have hnocands : ¬ (lsCandidates v st.A st.B).Nonempty := by
    rcases hterm with hdone | hge
    · exact hdone
    · -- All `|M|` items were moved (`st.moved = M`), so every item in `st.B` satisfies
      -- `v {x} ≥ v B - v A`.
      have hcard_eq : (hM.subset hinv.moved_sub).toFinset.card = hM.toFinset.card :=
        le_antisymm (Finset.card_le_card (fun x hx ↦
          (Set.Finite.mem_toFinset hM).mpr
            (hinv.moved_sub ((Set.Finite.mem_toFinset _).mp hx)))) hge
      have hset_eq : (hM.subset hinv.moved_sub).toFinset = hM.toFinset :=
        Finset.eq_of_subset_of_card_le
          (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr
            (hinv.moved_sub ((Set.Finite.mem_toFinset _).mp hx)))
          (le_of_eq hcard_eq.symm)
      rintro ⟨g, hgB, hglt⟩
      have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
      have hgM : g ∈ M := hBsub hgB
      have hgMoved : g ∈ st.moved := by
        have : g ∈ (hM.subset hinv.moved_sub).toFinset :=
          hset_eq ▸ (Set.Finite.mem_toFinset hM).mpr hgM
        exact (Set.Finite.mem_toFinset _).mp this
      have := hinv.moved_B g hgMoved hgB
      linarith
  have hsum_st : v st.A + v st.B = v M := by
    simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn hinv.alloc hM).symm
  have hsum_0 : v A0 + v B0 = v M := by
    simpa [Fin.sum_univ_two] using (hv.sum_of_isAllocationOn hAB0 hM).symm
  have hgap : |v st.B - v st.A| ≤ |v B0 - v A0| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hinv.le)]
    rcases le_total (v A0) (v B0) with h01 | h10
    · rw [abs_of_nonneg (sub_nonneg.mpr h01)]
      have hmin := hinv.min_ge; rw [min_eq_left h01] at hmin
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h10)]
      have hmin := hinv.min_ge; rw [min_eq_right h10] at hmin
      linarith
  have hefx : ∀ i : Fin 2, IsEFXSatisfied v (pairAlloc st.A st.B) i := by
    intro i
    rw [isEFXSatisfied_iff]
    intro k hki
    rw [efxDominates_iff]
    intro g hg
    fin_cases i <;> fin_cases k
    · exact (hki rfl).elim
    · dsimp only [Fin.zero_eta, Fin.mk_one] at hg ⊢
      simp only [pairAlloc_zero, pairAlloc_one] at hg ⊢
      have hBsub : st.B ⊆ M := by simpa using hinv.alloc.subset 1
      rw [hv.sdiff_singleton hBsub (hM.subset hBsub) hg]
      by_contra hlt
      push Not at hlt
      exact hnocands ⟨g, hg, by linarith⟩
    · dsimp only [Fin.zero_eta, Fin.mk_one] at hg ⊢
      simp only [pairAlloc_zero, pairAlloc_one] at hg ⊢
      have hAsub : st.A ⊆ M := by simpa using hinv.alloc.subset 0
      exact (hv.mono_of_isNonnegOn hnn Set.sdiff_subset hAsub (hM.subset hAsub)).trans hinv.le
    · exact (hki rfl).elim
  refine ⟨hinv.alloc, hinv.le, hinv.min_ge, hgap, hefx, ?_⟩
  cases hsw : st.swapped with
  | none =>
    left
    obtain ⟨hAsub, hBsub, hne_move⟩ := hinv.no_swap_sub hsw
    by_cases hmov : st.moved.Nonempty
    · exact Or.inr ⟨hAsub, hne_move hmov⟩
    · left
      rw [Set.not_nonempty_iff_eq_empty] at hmov
      have hA_eq : st.A = (orientPair v A0 B0).1 := by
        obtain ⟨hU1, hD1⟩ := isAllocationOn_pairAlloc_iff.mp hinv.alloc
        obtain ⟨hU0, hD0⟩ := isAllocationOn_pairAlloc_iff.mp (orientPair_alloc v hAB0)
        -- If `st.moved = ∅`, no item ever moved, so `(st.A, st.B)` equals the initial pair.
        have hstep_stay : ∀ k, (localSearchLoop hM v A0 B0 k).moved = ∅ →
            (localSearchLoop hM v A0 B0 k).A = (orientPair v A0 B0).1 ∧
            (localSearchLoop hM v A0 B0 k).B = (orientPair v A0 B0).2 := by
          intro k
          induction k with
          | zero => intro _; exact ⟨rfl, rfl⟩
          | succ k ih =>
            intro hm'
            have hstep_eq : localSearchStep hM v (localSearchLoop hM v A0 B0 k) =
                localSearchLoop hM v A0 B0 k := by
              rw [localSearchLoop] at hm'
              unfold localSearchStep at hm' ⊢
              dsimp only at hm' ⊢
              split_ifs at hm' ⊢ with hne hle
              · exact (Set.nonempty_iff_ne_empty.mp ⟨_, Set.mem_insert _ _⟩ hm').elim
              · exact (Set.nonempty_iff_ne_empty.mp ⟨_, Set.mem_insert _ _⟩ hm').elim
              · rfl
            have hmk : (localSearchLoop hM v A0 B0 k).moved = ∅ := by
              rw [localSearchLoop, hstep_eq] at hm'; exact hm'
            simpa [localSearchLoop, hstep_eq] using ih hmk
        exact (hstep_stay hM.toFinset.card hmov).1
      have hB_eq : st.B = (orientPair v A0 B0).2 := by
        obtain ⟨hU1, hD1⟩ := isAllocationOn_pairAlloc_iff.mp hinv.alloc
        obtain ⟨hU0, hD0⟩ := isAllocationOn_pairAlloc_iff.mp (orientPair_alloc v hAB0)
        rw [hA_eq] at hU1 hD1
        ext x
        constructor
        · exact fun hx ↦ hBsub hx
        · intro hx
          have hxM : x ∈ M := hU0 ▸ Set.mem_union_right _ hx
          have hxU1 : x ∈ (orientPair v A0 B0).1 ∪ st.B := hU1.symm ▸ hxM
          rcases hxU1 with h1 | h2
          · exact (Set.disjoint_left.mp hD0 h1 hx).elim
          · exact h2
      exact ⟨hA_eq, hB_eq⟩
  | some s =>
    right
    obtain ⟨⟨g, hgM, hgv⟩, hs1, hs2⟩ := hinv.swap_gap s hsw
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
    · by_cases h : v 0 P.2 ≤ v 0 P.1
      · fin_cases j <;> simp [cutChooseAlloc, e, h]
      · fin_cases j <;> simp [cutChooseAlloc, e, h]
    · by_cases h : v 1 P.2 ≤ v 1 P.1
      · fin_cases j <;> simp [cutChooseAlloc, e, h]
      · fin_cases j <;> simp [cutChooseAlloc, e, h]
  rw [hcomp]
  exact isAllocationOn_comp_equiv hP e

lemma cutChooseAlloc_picker_val (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    v picker (cutChooseAlloc v picker P picker) = max (v picker P.1) (v picker P.2) := by
  unfold cutChooseAlloc
  simp only [↓reduceIte]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

lemma cutChooseAlloc_other_val (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    v (1 - picker) (cutChooseAlloc v picker P (1 - picker)) =
      if v picker P.2 ≤ v picker P.1 then v (1 - picker) P.2 else v (1 - picker) P.1 := by
  have hne : (1 - picker) ≠ picker := by fin_cases picker <;> decide
  unfold cutChooseAlloc
  simp only [hne, ↓reduceIte]
  split_ifs <;> rfl

lemma cutChooseAlloc_cases (v : Fin 2 → Set α → ℝ) (picker : Fin 2) (P : Set α × Set α) :
    (cutChooseAlloc v picker P (1 - picker) = P.1 ∧ cutChooseAlloc v picker P picker = P.2) ∨
    (cutChooseAlloc v picker P (1 - picker) = P.2 ∧ cutChooseAlloc v picker P picker = P.1) := by
  have hne : (1 - picker) ≠ picker := by fin_cases picker <;> decide
  unfold cutChooseAlloc
  simp only [hne, ↓reduceIte]
  split_ifs
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

lemma cutChooseAlloc_efx {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (picker : Fin 2) {P : Set α × Set α}
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2))
    (hother_efx : ∀ k, IsEFXSatisfied (v (1 - picker)) (pairAlloc P.1 P.2) k) :
    IsEFX v (cutChooseAlloc v picker P) := by
  rw [isEFX_iff]
  have halloc := cutChooseAlloc_alloc v picker hP
  intro i
  by_cases hi : i = picker
  · subst hi
    refine top_isEFXSatisfied hM (hv i) (hnn i) halloc fun k ↦ ?_
    rw [cutChooseAlloc_picker_val v i P]
    by_cases hk : k = i
    · subst hk; rw [cutChooseAlloc_picker_val v k P]
    · have hk_eq : k = 1 - i := by fin_cases i <;> fin_cases k <;> simp_all
      subst hk_eq
      have hval : cutChooseAlloc v i P (1 - i) = P.1 ∨ cutChooseAlloc v i P (1 - i) = P.2 := by
        have hne : (1 - i) ≠ i := by fin_cases i <;> decide
        unfold cutChooseAlloc; simp only [hne, ↓reduceIte]; split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases hval with h1 | h2
      · rw [h1]; exact le_max_left _ _
      · rw [h2]; exact le_max_right _ _
  · have hi_eq : i = 1 - picker := by fin_cases picker <;> fin_cases i <;> simp_all
    subst hi_eq
    rw [isEFXSatisfied_iff]
    intro k hk
    have hk_eq : k = picker := by fin_cases picker <;> fin_cases k <;> simp_all
    subst hk_eq
    have hne : (1 - k) ≠ k := by fin_cases k <;> decide
    unfold cutChooseAlloc
    simp only [hne, ↓reduceIte]
    split_ifs
    · simpa using (isEFXSatisfied_iff.mp (hother_efx 1)) 0 (by decide)
    · simpa using (isEFXSatisfied_iff.mp (hother_efx 0)) 1 (by decide)

/-- Output structure of Algorithm 4 (`alg:two-agents-efx`): either a single envy-free EFX
allocation (`single`), or two bipartitions `(A 0, A 1)` for a uniform 50/50 lottery. -/
inductive TwoAgentOutcome (α : Type*) where
  | single (cutter : Fin 2) (P : Set α × Set α)
  | pair (A0 A1 : Set α × Set α)

/-- Convert a `TwoAgentOutcome` into its induced `RandomizedAllocation` (support size 1 or 2). -/
noncomputable def TwoAgentOutcome.toLottery {M : Set α} (v : Fin 2 → Set α → ℝ)
    (out : TwoAgentOutcome α)
    (hvalid : match out with
      | .single _ P => GameTheory.IsAllocationOn M (pairAlloc P.1 P.2)
      | .pair A0 A1 => GameTheory.IsAllocationOn M (pairAlloc A0.1 A0.2) ∧
          GameTheory.IsAllocationOn M (pairAlloc A1.1 A1.2)) :
    RandomizedAllocation M 2 :=
  match out with
  | .single cutter P =>
      detLottery (cutChooseAlloc v (1 - cutter) P) (cutChooseAlloc_alloc v (1 - cutter) hvalid)
  | .pair A0 A1 =>
      uniformLottery (k := 2)
        (fun t ↦ if t = 0 then cutChooseAlloc v 1 A0 else cutChooseAlloc v 0 A1)
        (fun t ↦ by
          fin_cases t
          · exact cutChooseAlloc_alloc v 1 hvalid.1
          · exact cutChooseAlloc_alloc v 0 hvalid.2)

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

/-- Potential function proving `twoAgentWhile` terminates within `≤ 2 * |M| + 1` iterations:
number of items in `M` strictly smaller than `v_0`'s current gap plus those strictly smaller than
`v_1`'s current gap. -/
private noncomputable def gapPotential {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ)
    (A0 A1 : Set α × Set α) : ℕ :=
  open scoped Classical in
  (hM.toFinset.filter (fun g ↦ v 0 {g} < v 0 A0.2 - v 0 A0.1)).card +
  (hM.toFinset.filter (fun g ↦ v 1 {g} < v 1 A1.2 - v 1 A1.1)).card

private lemma gapPotential_le {M : Set α} (hM : M.Finite) (v : Fin 2 → Set α → ℝ)
    (A0 A1 : Set α × Set α) :
    gapPotential hM v A0 A1 ≤ 2 * hM.toFinset.card := by
  classical
  unfold gapPotential
  have h1 := Finset.card_filter_le hM.toFinset (fun g ↦ v 0 {g} < v 0 A0.2 - v 0 A0.1)
  have h2 := Finset.card_filter_le hM.toFinset (fun g ↦ v 1 {g} < v 1 A1.2 - v 1 A1.1)
  omega

/-- Specification of the pair `(A0, A1)` / single outcome returned by `twoAgentBoBW`:
ex-ante EF, ex-post EFX, and ex-post value guarantee `≥ min(v_i X_i.1, v_i X_i.2)`. -/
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

/-- Helper: single-allocation early return gives both agents ≥ PROP (hence EF and ≥ θ). -/
private lemma single_early_spec {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    {cutter : Fin 2} {P : Set α × Set α}
    (hP : GameTheory.IsAllocationOn M (pairAlloc P.1 P.2))
    (hefx : ∀ k, IsEFXSatisfied (v cutter) (pairAlloc P.1 P.2) k)
    (hle : v cutter P.1 ≤ v cutter P.2)
    (hearly : v cutter P.1 = v cutter P.2 ∨ v (1 - cutter) P.2 ≤ v (1 - cutter) P.1)
    {θ0 θ1 : ℝ} (hθ0 : θ0 ≤ v 0 M / 2) (hθ1 : θ1 ≤ v 1 M / 2)
    (hθc : (if cutter = 0 then θ0 else θ1) ≤ v cutter P.1) :
    OutcomeSpec (M := M) v θ0 θ1 (.single cutter P) := by
  have hsum : ∀ i, v i P.1 + v i P.2 = v i M := fun i ↦ by
    simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hP hM).symm
  have hpicker_ge : v (1 - cutter) M / 2 ≤
      v (1 - cutter) (cutChooseAlloc v (1 - cutter) P (1 - cutter)) := by
    rw [cutChooseAlloc_picker_val v (1 - cutter) P]
    have := hsum (1 - cutter)
    rcases le_total (v (1 - cutter) P.1) (v (1 - cutter) P.2) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hcutter_ge : v cutter M / 2 ≤
      v cutter (cutChooseAlloc v (1 - cutter) P cutter) := by
    have h1 : 1 - (1 - cutter) = cutter := by fin_cases cutter <;> decide
    have hcval := cutChooseAlloc_other_val v (1 - cutter) P
    rw [h1] at hcval
    rw [hcval]
    have := hsum cutter
    split_ifs with hpref
    · linarith
    · rcases hearly with heq | hle'
      · linarith
      · exact (hpref hle').elim
  refine ⟨hP, hefx, hle, hθc, hearly, ?_, ?_⟩
  · fin_cases cutter
    · exact hθ0.trans hcutter_ge
    · exact hθ0.trans (by simpa using hpicker_ge)
  · fin_cases cutter
    · exact hθ1.trans (by simpa using hpicker_ge)
    · exact hθ1.trans hcutter_ge

/-- Helper proving `twoAgentWhile` satisfies `OutcomeSpec` whenever `gapPotential < fuel`. -/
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
      OutcomeSpec (M := M) v θ0 θ1 (twoAgentWhile hM v fuel A0 A1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro A0 A1 hpot hA0 hA1 hefx0 hefx1 h00 h10 h11 h01 hθ0_le hθ1_le
    unfold twoAgentWhile
    dsimp only
    have hsum0 : v 0 A0.1 + v 0 A0.2 = v 0 M := by
      simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA0 hM).symm
    have hsum1 : v 1 A1.1 + v 1 A1.2 = v 1 M := by
      simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA1 hM).symm
    split_ifs with hcond0 hearly0 hearly1 hbothEFX hupd0 hcond1 hearly0' hearly1' hbothEFX' hupd1
    · -- Branch 1a: `v 1 A1.1 < v 1 A0.1` and `earlyCond 0`.
      exact single_early_spec hM hv hA0 hefx0 (le_of_lt h00) hearly0 hθ0 hθ1 (by simpa using hθ0_le)
    · -- Branch 1b: `earlyCond 1` on `A1'`.
      have hspec := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      have h1_ge : v 1 A0.1 ≤ v 1 (localSearch hM (v 1) A0.1 A0.2).1 := by
        have hmin := hspec.2.2.1; rw [min_eq_left (le_of_lt h10)] at hmin; exact hmin
      exact single_early_spec hM hv hspec.1 hspec.2.2.2.2.1 hspec.2.1 hearly1 hθ0 hθ1
        (by simpa using le_trans hθ1_le (le_trans (le_of_lt hcond0) h1_ge))
    · -- Branch 1c: `A1'` is EFX for agent 0 AND `v 0 A0.1 < v 0 A1'.1`: return `(A1', A1')`.
      have hspec := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      have h0_le : v 0 (localSearch hM (v 1) A0.1 A0.2).1 ≤
          v 0 (localSearch hM (v 1) A0.1 A0.2).2 := by
        simp only [earlyCond, not_or, not_le] at hearly1
        exact le_of_lt hearly1.2
      have h1_ge : v 1 A0.1 ≤ v 1 (localSearch hM (v 1) A0.1 A0.2).1 := by
        have hmin := hspec.2.2.1
        rw [min_eq_left (le_of_lt h10)] at hmin
        exact hmin
      exact ⟨hspec.1, hspec.1, hbothEFX, hspec.2.2.2.2.1, h0_le, hspec.2.1,
        le_trans hθ0_le (le_of_lt hupd0), le_trans hθ1_le (le_trans (le_of_lt hcond0) h1_ge),
        le_rfl, le_rfl⟩
    · -- Branch 1d: `A1'` is EFX for agent 0 AND `v 0 A1'.1 ≤ v 0 A0.1`: return `(A0, A1')`.
      push Not at hupd0
      have hspec := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      have h1_ge : v 1 A0.1 ≤ v 1 (localSearch hM (v 1) A0.1 A0.2).1 := by
        have hmin := hspec.2.2.1
        rw [min_eq_left (le_of_lt h10)] at hmin
        exact hmin
      exact ⟨hA0, hspec.1, hefx0, hspec.2.2.2.2.1, le_of_lt h00, hspec.2.1,
        hθ0_le, le_trans hθ1_le (le_trans (le_of_lt hcond0) h1_ge), hupd0, h1_ge⟩
    · -- Branch 1e: Recurse with `(A0, A1')` — show `gapPotential` strictly drops!
      set A1' := localSearch hM (v 1) A0.1 A0.2
      have hspec := lemma_localSearch_spec hM (hv 1) (hnn 1) hA0
      simp only [earlyCond, not_or, not_le] at hearly1
      have h1'_1 : v 1 A1'.1 < v 1 A1'.2 := lt_of_le_of_ne hspec.2.1 hearly1.1
      have h1'_0 : v 0 A1'.1 < v 0 A1'.2 := hearly1.2
      have h1_ge : v 1 A0.1 ≤ v 1 A1'.1 := by
        have hmin := hspec.2.2.1
        rw [min_eq_left (le_of_lt h10)] at hmin
        exact hmin
      -- Show `LocalSearch` performed a swap (otherwise `hbothEFX` or `hearly1` would have fired!).
      have hswap : ∃ g ∈ M, v 1 A1'.2 - v 1 A1'.1 < v 1 {g} ∧
          v 1 {g} < v 1 A0.2 - v 1 A0.1 := by
        have horient := orientPair_eq_of_le (v 1) (le_of_lt h10)
        rcases hspec.2.2.2.2.2 with (⟨hEq1, hEq2⟩ | ⟨hAsub, g, hgB, hBsub⟩) | hsw
        · exfalso
          rw [horient] at hEq1 hEq2
          exact hbothEFX (fun k ↦ by rw [hEq1, hEq2]; exact hefx0 k)
        · exfalso
          rw [horient] at hAsub hgB hBsub
          have hA1'0 : A1'.1 ⊆ M := by simpa using hspec.1.subset 0
          have hA0_1 : A0.2 ⊆ M := by simpa using hA0.subset 1
          have hle1 : v 0 A0.1 ≤ v 0 A1'.1 :=
            (hv 0).mono_of_isNonnegOn (hnn 0) hAsub hA1'0 (hM.subset hA1'0)
          have hle2 : v 0 A1'.2 ≤ v 0 (A0.2 \ {g}) :=
            (hv 0).mono_of_isNonnegOn (hnn 0) hBsub
              (Set.sdiff_subset.trans hA0_1)
              (hM.subset (Set.sdiff_subset.trans hA0_1))
          have hefx_g :=
            (efxDominates_iff.mp ((isEFXSatisfied_iff.mp (hefx0 0)) 1 (by decide))) g
              (by simpa using hgB)
          simp only [pairAlloc_zero, pairAlloc_one] at hefx_g
          linarith
        · rwa [horient] at hsw
      -- Therefore `gapPotential` strictly decreases!
      have hpot_lt : gapPotential hM v A0 A1' < gapPotential hM v A0 A1 := by
        classical
        unfold gapPotential
        have hsum_A0 : v 1 A0.1 + v 1 A0.2 = v 1 M := by
          simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA0 hM).symm
        have hsum_A1' : v 1 A1'.1 + v 1 A1'.2 = v 1 M := by
          simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hspec.1 hM).symm
        have hgap_lt : v 1 A1'.2 - v 1 A1'.1 < v 1 A1.2 - v 1 A1.1 := by linarith
        rcases hswap with ⟨g, hgM, hg1, hg2⟩
        have hssub :
            hM.toFinset.filter (fun x ↦ v 1 {x} < v 1 A1'.2 - v 1 A1'.1) ⊂
            hM.toFinset.filter (fun x ↦ v 1 {x} < v 1 A1.2 - v 1 A1.1) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨g,
              Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hM).mpr hgM, by linarith⟩, ?_⟩
            simp only [Finset.mem_filter, not_and, not_lt]
            intro _; exact le_of_lt hg1
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 hgap_lt⟩
        have hclt := Finset.card_lt_card hssub
        omega
      exact ih A0 A1' (by omega) hA0 hspec.1 hefx0 hspec.2.2.2.2.1 h00 h10 h1'_1 h1'_0
        hθ0_le (le_trans hθ1_le (le_trans (le_of_lt hcond0) h1_ge))
    · -- Branch 2a: `v 0 A0.1 < v 0 A1.1` and `earlyCond 0` on `A0'`.
      have hspec := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      have h0_ge : v 0 A1.1 ≤ v 0 (localSearch hM (v 0) A1.1 A1.2).1 := by
        have hmin := hspec.2.2.1; rw [min_eq_left (le_of_lt h01)] at hmin; exact hmin
      exact single_early_spec hM hv hspec.1 hspec.2.2.2.2.1 hspec.2.1 hearly0' hθ0 hθ1
        (by simpa using le_trans hθ0_le (le_trans (le_of_lt hcond1) h0_ge))
    · -- Branch 2b: `earlyCond 1` on `A1`.
      exact single_early_spec hM hv hA1 hefx1 (le_of_lt h11) hearly1' hθ0 hθ1
        (by simpa using hθ1_le)
    · -- Branch 2c: `A0'` is EFX for agent 1 AND `v 1 A1.1 < v 1 A0'.1`: return `(A0', A0')`.
      have hspec := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      have h1_le : v 1 (localSearch hM (v 0) A1.1 A1.2).1 ≤
          v 1 (localSearch hM (v 0) A1.1 A1.2).2 := by
        simp only [earlyCond, not_or, not_le] at hearly0'
        exact le_of_lt hearly0'.2
      have h0_ge : v 0 A1.1 ≤ v 0 (localSearch hM (v 0) A1.1 A1.2).1 := by
        have hmin := hspec.2.2.1
        rw [min_eq_left (le_of_lt h01)] at hmin
        exact hmin
      exact ⟨hspec.1, hspec.1, hspec.2.2.2.2.1, hbothEFX', hspec.2.1, h1_le,
        le_trans hθ0_le (le_trans (le_of_lt hcond1) h0_ge), le_trans hθ1_le (le_of_lt hupd1),
        le_rfl, le_rfl⟩
    · -- Branch 2d: `A0'` is EFX for agent 1 AND `v 1 A0'.1 ≤ v 1 A1.1`: return `(A0', A1)`.
      push Not at hupd1
      have hspec := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      have h0_ge : v 0 A1.1 ≤ v 0 (localSearch hM (v 0) A1.1 A1.2).1 := by
        have hmin := hspec.2.2.1
        rw [min_eq_left (le_of_lt h01)] at hmin
        exact hmin
      exact ⟨hspec.1, hA1, hspec.2.2.2.2.1, hefx1, hspec.2.1, le_of_lt h11,
        le_trans hθ0_le (le_trans (le_of_lt hcond1) h0_ge), hθ1_le, h0_ge, hupd1⟩
    · -- Branch 2e: Recurse with `(A0', A1)` — symmetric `gapPotential` decrease!
      set A0' := localSearch hM (v 0) A1.1 A1.2
      have hspec := lemma_localSearch_spec hM (hv 0) (hnn 0) hA1
      simp only [earlyCond, not_or, not_le] at hearly0'
      have h0'_0 : v 0 A0'.1 < v 0 A0'.2 := lt_of_le_of_ne hspec.2.1 hearly0'.1
      have h0'_1 : v 1 A0'.1 < v 1 A0'.2 := hearly0'.2
      have h0_ge : v 0 A1.1 ≤ v 0 A0'.1 := by
        have hmin := hspec.2.2.1
        rw [min_eq_left (le_of_lt h01)] at hmin
        exact hmin
      have hswap : ∃ g ∈ M, v 0 A0'.2 - v 0 A0'.1 < v 0 {g} ∧
          v 0 {g} < v 0 A1.2 - v 0 A1.1 := by
        have horient := orientPair_eq_of_le (v 0) (le_of_lt h01)
        rcases hspec.2.2.2.2.2 with (⟨hEq1, hEq2⟩ | ⟨hAsub, g, hgB, hBsub⟩) | hsw
        · exfalso
          rw [horient] at hEq1 hEq2
          exact hbothEFX' (fun k ↦ by rw [hEq1, hEq2]; exact hefx1 k)
        · exfalso
          rw [horient] at hAsub hgB hBsub
          have hA0'0 : A0'.1 ⊆ M := by simpa using hspec.1.subset 0
          have hA1_1 : A1.2 ⊆ M := by simpa using hA1.subset 1
          have hle1 : v 1 A1.1 ≤ v 1 A0'.1 :=
            (hv 1).mono_of_isNonnegOn (hnn 1) hAsub hA0'0 (hM.subset hA0'0)
          have hle2 : v 1 A0'.2 ≤ v 1 (A1.2 \ {g}) :=
            (hv 1).mono_of_isNonnegOn (hnn 1) hBsub
              (Set.sdiff_subset.trans hA1_1)
              (hM.subset (Set.sdiff_subset.trans hA1_1))
          have hefx_g :=
            (efxDominates_iff.mp ((isEFXSatisfied_iff.mp (hefx1 0)) 1 (by decide))) g
              (by simpa using hgB)
          simp only [pairAlloc_zero, pairAlloc_one] at hefx_g
          linarith
        · rwa [horient] at hsw
      have hpot_lt : gapPotential hM v A0' A1 < gapPotential hM v A0 A1 := by
        classical
        unfold gapPotential
        have hsum_A1 : v 0 A1.1 + v 0 A1.2 = v 0 M := by
          simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA1 hM).symm
        have hsum_A0' : v 0 A0'.1 + v 0 A0'.2 = v 0 M := by
          simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hspec.1 hM).symm
        have hgap_lt : v 0 A0'.2 - v 0 A0'.1 < v 0 A0.2 - v 0 A0.1 := by linarith
        rcases hswap with ⟨g, hgM, hg1, hg2⟩
        have hssub :
            hM.toFinset.filter (fun x ↦ v 0 {x} < v 0 A0'.2 - v 0 A0'.1) ⊂
            hM.toFinset.filter (fun x ↦ v 0 {x} < v 0 A0.2 - v 0 A0.1) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨g,
              Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hM).mpr hgM, by linarith⟩, ?_⟩
            simp only [Finset.mem_filter, not_and, not_lt]
            intro _; exact le_of_lt hg1
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 hgap_lt⟩
        have hclt := Finset.card_lt_card hssub
        omega
      exact ih A0' A1 (by omega) hspec.1 hA1 hspec.2.2.2.2.1 hefx1 h0'_0 h0'_1 h11 h01
        (le_trans hθ0_le (le_trans (le_of_lt hcond1) h0_ge)) hθ1_le
    · -- Branch 3: Loop condition false (`v 1 A0.1 ≤ v 1 A1.1 ∧ v 0 A1.1 ≤ v 0 A0.1`).
      push Not at hcond0 hcond1
      exact ⟨hA0, hA1, hefx0, hefx1, le_of_lt h00, le_of_lt h11, hθ0_le, hθ1_le, hcond1, hcond0⟩

/-- Complete structural specification of `twoAgentBoBW` (used both for Proposition 4.1 / Theorem 1.2
and for Stage 3 of the 3-agent polynomial-time BoBW algorithm in `ThreeAgentsPoly.lean`). -/
theorem twoAgentBoBW_allocs {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    ∃ Z0 Z1 : Fin 2 → Set α,
      GameTheory.IsAllocationOn M Z0 ∧
      GameTheory.IsAllocationOn M Z1 ∧
      IsEFX v Z0 ∧ IsEFX v Z1 ∧
      min (v 0 X0.1) (v 0 X0.2) ≤ v 0 (Z0 0) ∧
      min (v 0 X0.1) (v 0 X0.2) ≤ v 0 (Z1 0) ∧
      min (v 1 X1.1) (v 1 X1.2) ≤ v 1 (Z0 1) ∧
      min (v 1 X1.1) (v 1 X1.2) ≤ v 1 (Z1 1) ∧
      v 0 (Z0 1) + v 0 (Z1 1) ≤ v 0 (Z0 0) + v 0 (Z1 0) ∧
      v 1 (Z0 0) + v 1 (Z1 0) ≤ v 1 (Z0 1) + v 1 (Z1 1) ∧
      v 0 M ≤ v 0 (Z0 0) + v 0 (Z1 0) ∧
      v 1 M ≤ v 1 (Z0 1) + v 1 (Z1 1) := by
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
  have hspec0 := lemma_localSearch_spec hM (hv 0) (hnn 0) hX0
  have hspec1 := lemma_localSearch_spec hM (hv 1) (hnn 1) hX1
  set A0init := localSearch hM (v 0) X0.1 X0.2
  set A1init := localSearch hM (v 1) X1.1 X1.2
  have hout : OutcomeSpec (M := M) v (min (v 0 X0.1) (v 0 X0.2)) (min (v 1 X1.1) (v 1 X1.2))
      (twoAgentBoBW hM v X0 X1) := by
    unfold twoAgentBoBW
    dsimp only
    split_ifs with he0 he1
    · exact single_early_spec hM hv hspec0.1 hspec0.2.2.2.2.1 hspec0.2.1 he0 hθ0 hθ1
        (by simpa using hspec0.2.2.1)
    · exact single_early_spec hM hv hspec1.1 hspec1.2.2.2.2.1 hspec1.2.1 he1 hθ0 hθ1
        (by simpa using hspec1.2.2.1)
    · simp only [earlyCond, not_or, not_le] at he0 he1
      exact twoAgentWhile_spec hM hv hnn hθ0 hθ1 (2 * hM.toFinset.card + 1) A0init A1init
        (Nat.lt_succ_of_le (gapPotential_le hM v A0init A1init))
        hspec0.1 hspec1.1 hspec0.2.2.2.2.1 hspec1.2.2.2.2.1
        (lt_of_le_of_ne hspec0.2.1 he0.1) he0.2
        (lt_of_le_of_ne hspec1.2.1 he1.1) he1.2
        hspec0.2.2.1 hspec1.2.2.1
  cases hres : twoAgentBoBW hM v X0 X1 with
  | single cutter P =>
    rw [hres] at hout
    obtain ⟨hP, hefxP, hleP, _, hearlyP, hv0P, hv1P⟩ := hout
    set Z := cutChooseAlloc v (1 - cutter) P
    have hZ_alloc : GameTheory.IsAllocationOn M Z := cutChooseAlloc_alloc v (1 - cutter) hP
    have hZ_sum : ∀ i, v i (Z 0) + v i (Z 1) = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hZ_alloc hM).symm
    have hP_sum : ∀ i, v i P.1 + v i P.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hP hM).symm
    have hpicker_ge : v (1 - cutter) M / 2 ≤ v (1 - cutter) (Z (1 - cutter)) := by
      have := cutChooseAlloc_picker_val v (1 - cutter) P
      have hs := hP_sum (1 - cutter)
      rcases le_total (v (1 - cutter) P.1) (v (1 - cutter) P.2) with h | h
      · change v (1 - cutter) (cutChooseAlloc v (1 - cutter) P (1 - cutter)) = _ at this
        rw [this, max_eq_right h]; linarith
      · change v (1 - cutter) (cutChooseAlloc v (1 - cutter) P (1 - cutter)) = _ at this
        rw [this, max_eq_left h]; linarith
    have hcutter_ge : v cutter M / 2 ≤ v cutter (Z cutter) := by
      have h1 : 1 - (1 - cutter) = cutter := by fin_cases cutter <;> decide
      have hcval := cutChooseAlloc_other_val v (1 - cutter) P
      rw [h1] at hcval
      change v cutter (Z cutter) = _ at hcval
      rw [hcval]
      have hs := hP_sum cutter
      split_ifs with hpref
      · linarith
      · rcases hearlyP with heq | hle'
        · linarith
        · exact (hpref hle').elim
    have hZ0_ge : v 0 M / 2 ≤ v 0 (Z 0) := by
      fin_cases cutter
      · exact hcutter_ge
      · simpa using hpicker_ge
    have hZ1_ge : v 1 M / 2 ≤ v 1 (Z 1) := by
      fin_cases cutter
      · simpa using hpicker_ge
      · exact hcutter_ge
    have hZ_efx : IsEFX v Z := by
      have h1 : 1 - (1 - cutter) = cutter := by fin_cases cutter <;> decide
      exact cutChooseAlloc_efx hM hv hnn (1 - cutter) hP (by simpa [h1] using hefxP)
    have h0s := hZ_sum 0
    have h1s := hZ_sum 1
    exact ⟨Z, Z, hZ_alloc, hZ_alloc, hZ_efx, hZ_efx,
      hv0P, hv0P, hv1P, hv1P, by linarith, by linarith, by linarith, by linarith⟩
  | pair A0 A1 =>
    rw [hres] at hout
    obtain ⟨hA0, hA1, hefx0, hefx1, hle0, hle1, hθ0_le, hθ1_le, h01_le, h10_le⟩ := hout
    set Z0 := cutChooseAlloc v 1 A0
    set Z1 := cutChooseAlloc v 0 A1
    have hZ0_alloc : GameTheory.IsAllocationOn M Z0 := cutChooseAlloc_alloc v 1 hA0
    have hZ1_alloc : GameTheory.IsAllocationOn M Z1 := cutChooseAlloc_alloc v 0 hA1
    have hZ0_efx : IsEFX v Z0 := cutChooseAlloc_efx hM hv hnn 1 hA0 (by simpa using hefx0)
    have hZ1_efx : IsEFX v Z1 := cutChooseAlloc_efx hM hv hnn 0 hA1 (by simpa using hefx1)
    have hA0_sum : ∀ i, v i A0.1 + v i A0.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hA0 hM).symm
    have hA1_sum : ∀ i, v i A1.1 + v i A1.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hA1 hM).symm
    have hZ0_sum : ∀ i, v i (Z0 0) + v i (Z0 1) = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hZ0_alloc hM).symm
    have hZ1_sum : ∀ i, v i (Z1 0) + v i (Z1 1) = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hZ1_alloc hM).symm
    have hZ0_0 : v 0 A0.1 ≤ v 0 (Z0 0) := by
      have ho := cutChooseAlloc_other_val v 1 A0
      have h10 : (1 : Fin 2) - 1 = 0 := by decide
      rw [h10] at ho
      change v 0 (Z0 0) = _ at ho
      rw [ho]; split_ifs
      · exact hle0
      · exact le_rfl
    have hZ1_0 : v 0 (Z1 0) = max (v 0 A1.1) (v 0 A1.2) := cutChooseAlloc_picker_val v 0 A1
    have hZ0_1 : v 1 (Z0 1) = max (v 1 A0.1) (v 1 A0.2) := cutChooseAlloc_picker_val v 1 A0
    have hZ1_1 : v 1 A1.1 ≤ v 1 (Z1 1) := by
      have ho := cutChooseAlloc_other_val v 0 A1
      have h10 : (1 : Fin 2) - 0 = 1 := by decide
      rw [h10] at ho
      change v 1 (Z1 1) = _ at ho
      rw [ho]; split_ifs
      · exact hle1
      · exact le_rfl
    have hZ1_0_ge_half : v 0 M / 2 ≤ v 0 (Z1 0) := by
      have hs := hA1_sum 0
      rw [hZ1_0]
      rcases le_total (v 0 A1.1) (v 0 A1.2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hZ0_1_ge_half : v 1 M / 2 ≤ v 1 (Z0 1) := by
      have hs := hA0_sum 1
      rw [hZ0_1]
      rcases le_total (v 1 A0.1) (v 1 A0.2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hsum_0 : v 0 M ≤ v 0 (Z0 0) + v 0 (Z1 0) := by
      have hs := hA1_sum 0
      have hmax : v 0 A1.2 ≤ v 0 (Z1 0) := by rw [hZ1_0]; exact le_max_right _ _
      linarith
    have hsum_1 : v 1 M ≤ v 1 (Z0 1) + v 1 (Z1 1) := by
      have hs := hA0_sum 1
      have hmax : v 1 A0.2 ≤ v 1 (Z0 1) := by rw [hZ0_1]; exact le_max_right _ _
      linarith
    have hZ0s0 := hZ0_sum 0
    have hZ1s0 := hZ1_sum 0
    have hZ0s1 := hZ0_sum 1
    have hZ1s1 := hZ1_sum 1
    exact ⟨Z0, Z1, hZ0_alloc, hZ1_alloc, hZ0_efx, hZ1_efx,
      le_trans hθ0_le hZ0_0, le_trans hθ0 hZ1_0_ge_half,
      le_trans hθ1 hZ0_1_ge_half, le_trans hθ1_le hZ1_1,
      by linarith, by linarith, hsum_0, hsum_1⟩

/-- Strengthened pair-form output of Algorithm 4 for Stage 3 of the 3-agent polynomial-time BoBW
algorithm (`ThreeAgentsPoly.lean`): always returns TWO 2-partitions `A0, A1` of `M` such that
`A0` is EFX for agent 0 at both bundles, `A1` is EFX for agent 1 at both bundles, each respects
the initial minimum guarantee, and the induced cut-and-choose allocations
`Z0 = cutChooseAlloc v 1 A0`, `Z1 = cutChooseAlloc v 0 A1` satisfy ex-ante EF (`v_i(Z0 i) +
v_i(Z1 i) ≥ v_i(M)`) and ex-post EFX. In the early-return `.single` case, at most one extra
`LocalSearch` call produces the companion EFX partition for the non-cutting agent. -/
theorem twoAgentBoBW_efx_pair {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    ∃ A0 A1 : Set α × Set α,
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
  have hspec0 := lemma_localSearch_spec hM (hv 0) (hnn 0) hX0
  have hspec1 := lemma_localSearch_spec hM (hv 1) (hnn 1) hX1
  set A0init := localSearch hM (v 0) X0.1 X0.2
  set A1init := localSearch hM (v 1) X1.1 X1.2
  have hout : OutcomeSpec (M := M) v (min (v 0 X0.1) (v 0 X0.2)) (min (v 1 X1.1) (v 1 X1.2))
      (twoAgentBoBW hM v X0 X1) := by
    unfold twoAgentBoBW
    dsimp only
    split_ifs with he0 he1
    · exact single_early_spec hM hv hspec0.1 hspec0.2.2.2.2.1 hspec0.2.1 he0 hθ0 hθ1
        (by simpa using hspec0.2.2.1)
    · exact single_early_spec hM hv hspec1.1 hspec1.2.2.2.2.1 hspec1.2.1 he1 hθ0 hθ1
        (by simpa using hspec1.2.2.1)
    · simp only [earlyCond, not_or, not_le] at he0 he1
      exact twoAgentWhile_spec hM hv hnn hθ0 hθ1 (2 * hM.toFinset.card + 1) A0init A1init
        (Nat.lt_succ_of_le (gapPotential_le hM v A0init A1init))
        hspec0.1 hspec1.1 hspec0.2.2.2.2.1 hspec1.2.2.2.2.1
        (lt_of_le_of_ne hspec0.2.1 he0.1) he0.2
        (lt_of_le_of_ne hspec1.2.1 he1.1) he1.2
        hspec0.2.2.1 hspec1.2.2.1
  cases hres : twoAgentBoBW hM v X0 X1 with
  | single cutter P =>
    rw [hres] at hout
    obtain ⟨hP, hefxP, hleP, hθcP, hearlyP, _, _⟩ := hout
    have hP_sum : ∀ i, v i P.1 + v i P.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hP hM).symm
    fin_cases cutter
    · simp only [Fin.zero_eta] at hleP hθcP hearlyP hP hefxP ⊢
      have h0ok : min (v 0 X0.1) (v 0 X0.2) ≤ min (v 0 P.1) (v 0 P.2) := by
        rw [min_eq_left hleP]; simpa using hθcP
      have hmin1_choice : ∃ A1 : Set α × Set α,
          GameTheory.IsAllocationOn M (pairAlloc A1.1 A1.2) ∧
          (∀ k, IsEFXSatisfied (v 1) (pairAlloc A1.1 A1.2) k) ∧
          min (v 1 X1.1) (v 1 X1.2) ≤ min (v 1 A1.1) (v 1 A1.2) ∧
          min (v 1 P.1) (v 1 P.2) ≤ min (v 1 A1.1) (v 1 A1.2) := by
        by_cases h1 : min (v 1 P.1) (v 1 P.2) ≤ min (v 1 X1.1) (v 1 X1.2)
        · refine ⟨A1init, hspec1.1, hspec1.2.2.2.2.1, ?_, ?_⟩
          · rw [min_eq_left hspec1.2.1]; exact hspec1.2.2.1
          · rw [min_eq_left hspec1.2.1]; exact h1.trans hspec1.2.2.1
        · push Not at h1
          have hsp := lemma_localSearch_spec hM (hv 1) (hnn 1) hP
          refine ⟨localSearch hM (v 1) P.1 P.2, hsp.1, hsp.2.2.2.2.1, ?_, ?_⟩
          · rw [min_eq_left hsp.2.1]; exact (le_of_lt h1).trans hsp.2.2.1
          · rw [min_eq_left hsp.2.1]; exact hsp.2.2.1
      obtain ⟨A1, hA1, hA1_efx, hA1_θ, hA1_P⟩ := hmin1_choice
      refine ⟨P, A1, hP, hA1, hefxP, hA1_efx, h0ok, hA1_θ,
        cutChooseAlloc_efx hM hv hnn 1 hP (by simpa using hefxP),
        cutChooseAlloc_efx hM hv hnn 0 hA1 (by simpa using hA1_efx), ?_, ?_⟩
      · have hZ0_0 : v 0 M / 2 ≤ v 0 (cutChooseAlloc v 1 P 0) := by
          have ho := cutChooseAlloc_other_val v 1 P
          have h10 : (1 : Fin 2) - 1 = 0 := by decide
          rw [h10] at ho; rw [ho]
          have hs := hP_sum 0
          split_ifs with hpref
          · linarith
          · rcases hearlyP with heq | hle'
            · linarith
            · exact (hpref hle').elim
        have hZ1_0 : v 0 M / 2 ≤ v 0 (cutChooseAlloc v 0 A1 0) := by
          rw [cutChooseAlloc_picker_val v 0 A1]
          have hs : v 0 A1.1 + v 0 A1.2 = v 0 M := by
            simpa [Fin.sum_univ_two] using ((hv 0).sum_of_isAllocationOn hA1 hM).symm
          rcases le_total (v 0 A1.1) (v 0 A1.2) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        linarith
      · have hZ0_1 : v 1 (cutChooseAlloc v 1 P 1) = max (v 1 P.1) (v 1 P.2) :=
          cutChooseAlloc_picker_val v 1 P
        have hZ1_1 : min (v 1 A1.1) (v 1 A1.2) ≤ v 1 (cutChooseAlloc v 0 A1 1) := by
          have ho := cutChooseAlloc_other_val v 0 A1
          have h10 : (1 : Fin 2) - 0 = 1 := by decide
          rw [h10] at ho; rw [ho]; split_ifs
          · exact min_le_right _ _
          · exact min_le_left _ _
        have hs := hP_sum 1
        have hmm : max (v 1 P.1) (v 1 P.2) + min (v 1 P.1) (v 1 P.2) = v 1 P.1 + v 1 P.2 :=
          max_add_min _ _
        linarith
    · simp only [Fin.mk_one] at hleP hθcP hearlyP hP hefxP ⊢
      have h1ok : min (v 1 X1.1) (v 1 X1.2) ≤ min (v 1 P.1) (v 1 P.2) := by
        rw [min_eq_left hleP]; simpa using hθcP
      have hmin0_choice : ∃ A0 : Set α × Set α,
          GameTheory.IsAllocationOn M (pairAlloc A0.1 A0.2) ∧
          (∀ k, IsEFXSatisfied (v 0) (pairAlloc A0.1 A0.2) k) ∧
          min (v 0 X0.1) (v 0 X0.2) ≤ min (v 0 A0.1) (v 0 A0.2) ∧
          min (v 0 P.1) (v 0 P.2) ≤ min (v 0 A0.1) (v 0 A0.2) := by
        by_cases h0 : min (v 0 P.1) (v 0 P.2) ≤ min (v 0 X0.1) (v 0 X0.2)
        · refine ⟨A0init, hspec0.1, hspec0.2.2.2.2.1, ?_, ?_⟩
          · rw [min_eq_left hspec0.2.1]; exact hspec0.2.2.1
          · rw [min_eq_left hspec0.2.1]; exact h0.trans hspec0.2.2.1
        · push Not at h0
          have hsp := lemma_localSearch_spec hM (hv 0) (hnn 0) hP
          refine ⟨localSearch hM (v 0) P.1 P.2, hsp.1, hsp.2.2.2.2.1, ?_, ?_⟩
          · rw [min_eq_left hsp.2.1]; exact (le_of_lt h0).trans hsp.2.2.1
          · rw [min_eq_left hsp.2.1]; exact hsp.2.2.1
      obtain ⟨A0, hA0, hA0_efx, hA0_θ, hA0_P⟩ := hmin0_choice
      refine ⟨A0, P, hA0, hP, hA0_efx, hefxP, hA0_θ, h1ok,
        cutChooseAlloc_efx hM hv hnn 1 hA0 (by simpa using hA0_efx),
        cutChooseAlloc_efx hM hv hnn 0 hP (by simpa using hefxP), ?_, ?_⟩
      · have hZ1_0 : v 0 (cutChooseAlloc v 0 P 0) = max (v 0 P.1) (v 0 P.2) :=
          cutChooseAlloc_picker_val v 0 P
        have hZ0_0 : min (v 0 A0.1) (v 0 A0.2) ≤ v 0 (cutChooseAlloc v 1 A0 0) := by
          have ho := cutChooseAlloc_other_val v 1 A0
          have h10 : (1 : Fin 2) - 1 = 0 := by decide
          rw [h10] at ho; rw [ho]; split_ifs
          · exact min_le_right _ _
          · exact min_le_left _ _
        have hs := hP_sum 0
        have hmm : max (v 0 P.1) (v 0 P.2) + min (v 0 P.1) (v 0 P.2) = v 0 P.1 + v 0 P.2 :=
          max_add_min _ _
        linarith
      · have hZ1_1 : v 1 M / 2 ≤ v 1 (cutChooseAlloc v 0 P 1) := by
          have ho := cutChooseAlloc_other_val v 0 P
          have h10 : (1 : Fin 2) - 0 = 1 := by decide
          rw [h10] at ho; rw [ho]
          have hs := hP_sum 1
          split_ifs with hpref
          · linarith
          · rcases hearlyP with heq | hle'
            · linarith
            · exact (hpref hle').elim
        have hZ0_1 : v 1 M / 2 ≤ v 1 (cutChooseAlloc v 1 A0 1) := by
          rw [cutChooseAlloc_picker_val v 1 A0]
          have hs : v 1 A0.1 + v 1 A0.2 = v 1 M := by
            simpa [Fin.sum_univ_two] using ((hv 1).sum_of_isAllocationOn hA0 hM).symm
          rcases le_total (v 1 A0.1) (v 1 A0.2) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        linarith
  | pair A0 A1 =>
    rw [hres] at hout
    obtain ⟨hA0, hA1, hefx0, hefx1, hle0, hle1, hθ0_le, hθ1_le, h01_le, h10_le⟩ := hout
    have hA0_sum : ∀ i, v i A0.1 + v i A0.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hA0 hM).symm
    have hA1_sum : ∀ i, v i A1.1 + v i A1.2 = v i M := fun i ↦ by
      simpa [Fin.sum_univ_two] using ((hv i).sum_of_isAllocationOn hA1 hM).symm
    refine ⟨A0, A1, hA0, hA1, hefx0, hefx1,
      by rwa [min_eq_left hle0], by rwa [min_eq_left hle1],
      cutChooseAlloc_efx hM hv hnn 1 hA0 (by simpa using hefx0),
      cutChooseAlloc_efx hM hv hnn 0 hA1 (by simpa using hefx1), ?_, ?_⟩
    · have hZ0_0 : v 0 A0.1 ≤ v 0 (cutChooseAlloc v 1 A0 0) := by
        have ho := cutChooseAlloc_other_val v 1 A0
        have h10 : (1 : Fin 2) - 1 = 0 := by decide
        rw [h10] at ho; rw [ho]; split_ifs
        · exact hle0
        · exact le_rfl
      have hZ1_0 : v 0 A1.2 ≤ v 0 (cutChooseAlloc v 0 A1 0) := by
        rw [cutChooseAlloc_picker_val v 0 A1]; exact le_max_right _ _
      linarith [hA1_sum 0]
    · have hZ0_1 : v 1 A0.2 ≤ v 1 (cutChooseAlloc v 1 A0 1) := by
        rw [cutChooseAlloc_picker_val v 1 A0]; exact le_max_right _ _
      have hZ1_1 : v 1 A1.1 ≤ v 1 (cutChooseAlloc v 0 A1 1) := by
        have ho := cutChooseAlloc_other_val v 0 A1
        have h10 : (1 : Fin 2) - 0 = 1 := by decide
        rw [h10] at ho; rw [ho]; split_ifs
        · exact hle1
        · exact le_rfl
      linarith [hA0_sum 1]

/-- Theorem C.1 (`thm:alg3-ef-efx`) and Lemma C.1 (`lem:min_value-lemma`):
Algorithm 4 (`alg:two-agents-efx`) outputs a uniform lottery over at most 2 allocations that is
ex-ante EF (hence ex-ante proportional), ex-post EFX, and guarantees every agent `i` at least
`min(v_i(X^i_1), v_i(X^i_2))` ex-post in every realized allocation. -/
theorem theorem_alg4_bobw {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {X0 X1 : Set α × Set α}
    (hX0 : GameTheory.IsAllocationOn M (pairAlloc X0.1 X0.2))
    (hX1 : GameTheory.IsAllocationOn M (pairAlloc X1.1 X1.2)) :
    ∃ μ : RandomizedAllocation M 2,
      μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t, min (v 0 X0.1) (v 0 X0.2) ≤ v 0 (μ.alloc t 0) ∧
            min (v 1 X1.1) (v 1 X1.2) ≤ v 1 (μ.alloc t 1)) := by
  obtain ⟨Z0, Z1, hZ0, hZ1, hefx0, hefx1, h00, h01, h10, h11, hef0, hef1, _, _⟩ :=
    twoAgentBoBW_allocs hM hv hnn hX0 hX1
  let allocs' : Fin 2 → (Fin 2 → Set α) := fun t ↦ if t = 0 then Z0 else Z1
  have hallocs : ∀ t, GameTheory.IsAllocationOn M (allocs' t) := fun t ↦ by
    fin_cases t
    · exact hZ0
    · exact hZ1
  let μ := uniformLottery (k := 2) allocs' hallocs
  have hef : IsExAnteEF μ v := by
    rw [isExAnteEF_iff]
    intro i j
    simp only [μ, uniformLottery_expectedVal, Fin.sum_univ_two, allocs', ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  refine ⟨μ, by simp [μ], hef, isExAnteEF_imp_isExAnteProp hM hv hef, ?_, ?_⟩
  · rw [uniformLottery_forall_alloc]
    intro t; fin_cases t
    · exact hefx0
    · exact hefx1
  · rw [uniformLottery_forall_alloc (P := fun A ↦
        min (v 0 X0.1) (v 0 X0.2) ≤ v 0 (A 0) ∧ min (v 1 X1.1) (v 1 X1.2) ≤ v 1 (A 1))]
    intro t; fin_cases t
    · exact ⟨h00, h10⟩
    · exact ⟨h01, h11⟩

/-- Proposition 4.1 (`the:main-2agents`):
Given two arbitrary initial bipartitions `A 0 = (A^0_0, A^0_1)` and `A 1 = (A^1_0, A^1_1)` of `M`,
Algorithm 4 returns a randomized allocation (support `≤ 2`) that is ex-ante EF (hence ex-ante
proportional), ex-post EFX, and guarantees every agent `i` at least
`min (v i (A i 0)) (v i (A i 1))` in every realized allocation. -/
theorem proposition_main_two_agents {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {A : Fin 2 → Fin 2 → Set α} (hA : ∀ i, GameTheory.IsAllocationOn M (A i)) :
    ∃ μ : RandomizedAllocation M 2,
      μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t i, min (v i (A i 0)) (v i (A i 1)) ≤ v i (μ.alloc t i)) := by
  have hp : ∀ i : Fin 2, pairAlloc (A i 0) (A i 1) = A i := fun i ↦ by
    funext j; fin_cases j <;> simp
  obtain ⟨μ, hsup, hef, hprop, hefx, hmin⟩ :=
    theorem_alg4_bobw hM hv hnn (X0 := (A 0 0, A 0 1)) (X1 := (A 1 0, A 1 1))
      (by rw [hp 0]; exact hA 0) (by rw [hp 1]; exact hA 1)
  refine ⟨μ, hsup, hef, hprop, hefx, fun t i ↦ ?_⟩
  fin_cases i
  · exact (hmin t).1
  · exact (hmin t).2

/-- Theorem 1.2 (`cor:main`):
For two agents with additive nonnegative valuations over a finite set of goods `M` and any
`ε > 0`, there exists a polynomial-time-computable randomized allocation (support ≤ 2) that is
ex-ante EF, ex-post EFX, and ex-post `(1 - ε)`-MMS (instantiating Proposition 4.1 with the
self-contained 2-agent MMS FPTAS from `FPTAS.lean`). -/
theorem theorem_two_agents_main {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedAllocation M 2,
      μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (1 - ε)) := by
  have hinit : ∀ i : Fin 2, ∃ X : Fin 2 → Set α, GameTheory.IsAllocationOn M X ∧
      (1 - ε) * mmsVal M 2 (v i) ≤ min (v i (X 0)) (v i (X 1)) := fun i ↦ by
    obtain ⟨X, hX, hmin⟩ := exists_fptas_mms2 hM (hv i) (hnn i) hε
    exact ⟨X, hX, le_min (hmin 0) (hmin 1)⟩
  choose A hA hAmin using hinit
  obtain ⟨μ, hsup, hef, hprop, hefx, hmms⟩ := proposition_main_two_agents hM hv hnn hA
  refine ⟨μ, hsup, hef, hprop, hefx, fun t ↦ ?_⟩
  rw [isAlphaMMS_iff]
  intro i
  exact (hAmin i).trans (hmms t i)

/-- Strengthening of Theorem 1.2 using `PTAS_ALG` (Theorem C.2, `lem:min-ptas`):
for any `ε > 0`, Algorithm 4 initialized with `PTAS_ALG` achieves ex-ante EF, ex-post EFX, and
ex-post `min(MMS_i, (1 - ε) * PROP_i)` simultaneously. -/
theorem theorem_two_agents_ptas_refined {M : Set α} (hM : M.Finite) {v : Fin 2 → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedAllocation M 2,
      μ.supportSize ≤ 2 ∧
      IsExAnteEF μ v ∧
      IsExAnteProp μ v ∧
      (∀ t, IsEFX v (μ.alloc t)) ∧
      (∀ t i, min (mmsVal M 2 (v i)) ((1 - ε) * propShare M 2 (v i)) ≤ v i (μ.alloc t i)) := by
  have hptas : ∀ i : Fin 2, ∃ B1 B2 : Set α,
      GameTheory.IsAllocationOn M (pairAlloc B1 B2) ∧
      min (mmsVal M 2 (v i)) ((1 - ε) * propShare M 2 (v i)) ≤ min (v i B1) (v i B2) := by
    intro i
    obtain ⟨A, hAmem, hA_le, hε_le, _⟩ := theorem_min_ptas hM (hv i) (hnn i) hε
    have hA_alloc : GameTheory.IsAllocationOn M A := by
      have h := mem_ptasFamily_isAllocationOn hAmem
      have hset : {x | x ∈ sortedItems hM (v i)} = M :=
        Set.ext fun x ↦ mem_sortedItems_iff hM (v i) x
      rwa [hset] at h
    have hp : pairAlloc (A 0) (A 1) = A := by funext j; fin_cases j <;> simp
    refine ⟨A 0, A 1, by rwa [hp], ?_⟩
    have hcomm : propShare M 2 (v i) * (1 - ε) = (1 - ε) * propShare M 2 (v i) := mul_comm _ _
    rw [← hcomm]
    exact (hε_le.trans hA_le).trans
      (le_min (GameTheory.bundleMin_le A (v i) 0) (GameTheory.bundleMin_le A (v i) 1))
  obtain ⟨B01, B02, hB0, hb0⟩ := hptas 0
  obtain ⟨B11, B12, hB1, hb1⟩ := hptas 1
  obtain ⟨μ, hsup, hef, hprop, hefx, hmin⟩ :=
    theorem_alg4_bobw hM hv hnn (X0 := (B01, B02)) (X1 := (B11, B12)) hB0 hB1
  refine ⟨μ, hsup, hef, hprop, hefx, fun t i ↦ ?_⟩
  fin_cases i
  · exact hb0.trans (hmin t).1
  · exact hb1.trans (hmin t).2

end TwoAgentAlgorithm

end Papers.arxiv_2602_14668
