/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import PaperLib.Optimization.GameTheory.FairDivision
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# EFX Re-allocation Algorithm (`Realloc` / `Chore-Realloc`)

Formalizes Appendix A (`alg:realloc`, `lem:monotone-min`, `cor:preservs`, `lem:efx-output`,
`lem:new_realloc`, `cor:poly_mms`) and the shared monotonicity/EFX invariants of
Appendix H (`lem:chores-invariants`, `lem:chores-realloc`) from
*Near-Optimal Best-of-Both-Worlds Fairness for Few Agents* (arXiv:2602.14668v2).

## Main declarations

- `bundleMax`: maximum bundle valuation across an allocation.
- `reallocStep`, `reallocTrace`, `realloc`: explicit implementation of Algorithm 3
  (`Realloc`), executing in `|M|` iterations.
- `reallocStep_bundleMin_mono` (Lemma A.2 / `lem:monotone-min`): minimum bundle value never
  decreases.
- `reallocStep_bundleMax_anti` (Lemma H.2 / `lem:chores-invariants`): maximum bundle value never
  increases.
- `realloc_bundleMin_ge` (Corollary A.2 / `cor:preservs`) and `realloc_bundleMax_le`.
- `reallocTrace_efx`, `realloc_efxDominates`, `realloc_isEFXSatisfied` (Lemma A.3 /
  `lem:efx-output`): every bundle EFX-dominates every other bundle (for goods and chores).
- `lemma_new_realloc` (Lemma A.1 / `lem:new_realloc`), `corollary_poly_mms` (Corollary A.1 /
  `cor:poly_mms`), and `corollary_poly_mms_approx`.
-/

public section

open scoped BigOperators Function

namespace Papers.arxiv_2602_14668

section BundleMax

variable {α ι : Type*}

/-- Maximum valuation of a bundle across all parts `j : ι` of an allocation `A`. -/
noncomputable def bundleMax [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v (A j))

lemma le_bundleMax [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) (j : ι) :
    v (A j) ≤ bundleMax A v :=
  Finset.le_sup' (fun j ↦ v (A j)) (Finset.mem_univ j)

lemma bundleMax_le_iff [Fintype ι] [Nonempty ι] {A : ι → Set α} {v : Set α → ℝ} {x : ℝ} :
    bundleMax A v ≤ x ↔ ∀ j, v (A j) ≤ x := by
  simp [bundleMax]

lemma exists_eq_bundleMax [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) :
    ∃ j, v (A j) = bundleMax A v := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ v (A j))
  exact ⟨j, hj.symm⟩

end BundleMax

section ReallocAlgorithm

variable {α : Type*}

/-- Remove item `g` from every bundle of `B`. -/
def removeItem {n : ℕ} (B : Fin n → Set α) (g : α) : Fin n → Set α :=
  fun t ↦ B t \ {g}

/-- Pick a bundle index minimizing `v` on `removeItem B g`. -/
noncomputable def reallocTarget {n : ℕ} [NeZero n] (v : Set α → ℝ)
    (B : Fin n → Set α) (g : α) : Fin n :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun t : Fin n ↦ v (removeItem B g t))
      Finset.univ_nonempty)

lemma reallocTarget_min {n : ℕ} [NeZero n] (v : Set α → ℝ) (B : Fin n → Set α) (g : α)
    (t : Fin n) :
    v (removeItem B g (reallocTarget v B g)) ≤ v (removeItem B g t) :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun t : Fin n ↦ v (removeItem B g t))
      Finset.univ_nonempty)).2 t (Finset.mem_univ t)

/-- One iteration of Algorithm 3 (`Realloc`): remove `g` from its bundle and insert it into a
bundle of minimum current value. -/
noncomputable def reallocStep {n : ℕ} [NeZero n] (v : Set α → ℝ)
    (B : Fin n → Set α) (g : α) : Fin n → Set α :=
  let j := reallocTarget v B g
  fun t ↦ if t = j then insert g (removeItem B g j) else removeItem B g t

lemma mem_reallocStep_self {n : ℕ} [NeZero n] (v : Set α → ℝ) (B : Fin n → Set α) (g : α) :
    g ∈ reallocStep v B g (reallocTarget v B g) := by
  simp [reallocStep]

lemma mem_reallocStep_iff_of_ne {n : ℕ} [NeZero n] (v : Set α → ℝ) (B : Fin n → Set α)
    {g x : α} (hxg : x ≠ g) (t : Fin n) :
    x ∈ reallocStep v B g t ↔ x ∈ B t := by
  simp only [reallocStep, removeItem]
  split_ifs with h <;> simp [hxg, h]

lemma reallocStep_preserves_alloc {M : Set α} {n : ℕ} [NeZero n] (v : Set α → ℝ)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {g : α} (hg : g ∈ M) :
    GameTheory.IsAllocationOn M (reallocStep v B g) := by
  rw [GameTheory.isAllocationOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t x hx
    by_cases hxg : x = g
    · exact hxg ▸ hg
    · rw [mem_reallocStep_iff_of_ne v B hxg t] at hx
      exact hB.subset t hx
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      by_cases hxg : x = g
      · exact hxg ▸ hg
      · rw [mem_reallocStep_iff_of_ne v B hxg t] at ht
        exact hB.subset t ht
    · intro hx
      by_cases hxg : x = g
      · exact ⟨reallocTarget v B g, hxg ▸ mem_reallocStep_self v B g⟩
      · have hxU : x ∈ ⋃ t, B t := hB.iUnion_eq.symm ▸ hx
        rcases Set.mem_iUnion.mp hxU with ⟨t, ht⟩
        exact ⟨t, (mem_reallocStep_iff_of_ne v B hxg t).mpr ht⟩
  · intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hxg : x = g
    · subst hxg
      simp only [reallocStep, removeItem] at hxi hxj
      split_ifs at hxi hxj with hi hj
      · exact hij (hi.trans hj.symm)
      · exact hxj.2 rfl
      · exact hxi.2 rfl
      · exact hxi.2 rfl
    · rw [mem_reallocStep_iff_of_ne v B hxg i] at hxi
      rw [mem_reallocStep_iff_of_ne v B hxg j] at hxj
      exact Set.disjoint_left.mp (hB.disjoint hij) hxi hxj

/-- Lemma A.2 (`lem:monotone-min`): One step of `Realloc` never decreases the minimum bundle
value. -/
theorem reallocStep_bundleMin_mono {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {g : α} (hg : g ∈ M) :
    GameTheory.bundleMin B v ≤ GameTheory.bundleMin (reallocStep v B g) v := by
  have hgU : g ∈ ⋃ t, B t := hB.iUnion_eq.symm ▸ hg
  rcases Set.mem_iUnion.mp hgU with ⟨k, hgk⟩
  set j := reallocTarget v B g
  have hB' : GameTheory.IsAllocationOn M (reallocStep v B g) :=
    reallocStep_preserves_alloc v hB hg
  by_cases hjk : j = k
  · have hEq : reallocStep v B g = B := by
      funext t
      ext x
      by_cases hxg : x = g
      · subst hxg
        simp only [reallocStep, removeItem]
        split_ifs with htj
        · rw [htj]
          change x ∈ insert x (B j \ {x}) ↔ x ∈ B j
          rw [hjk]; simp [hgk]
        · exact ⟨fun h ↦ (h.2 rfl).elim,
            fun hx ↦ (Set.disjoint_left.mp (hB.disjoint (by rwa [← hjk])) hx hgk).elim⟩
      · exact mem_reallocStep_iff_of_ne v B hxg t
    rw [hEq]
  · have hgj : g ∉ B j := fun h ↦ Set.disjoint_left.mp (hB.disjoint hjk) h hgk
    have hremj : removeItem B g j = B j := Set.sdiff_singleton_eq_self hgj
    rw [GameTheory.le_bundleMin_iff]
    intro t
    have hminj : GameTheory.bundleMin B v ≤ v (removeItem B g j) := by
      rw [hremj]
      exact GameTheory.bundleMin_le B v j
    by_cases htj : t = j
    · rw [htj]
      have hval : v (reallocStep v B g j) = v {g} + v (removeItem B g j) := by
        have : reallocStep v B g j = insert g (removeItem B g j) := by simp [reallocStep, j]
        rw [this]
        exact hv.insert_of_notMem (Set.sdiff_subset.trans (hB.subset j))
          ((hB.finite hM j).subset Set.sdiff_subset) hg (fun h ↦ h.2 rfl)
      have hgnn : 0 ≤ v {g} :=
        hv.nonneg_of_isNonnegOn hnn (Set.singleton_subset_iff.mpr hg) (Set.finite_singleton g)
      linarith
    · have hval : reallocStep v B g t = removeItem B g t := by simp [reallocStep, j, htj]
      rw [hval]
      exact hminj.trans (reallocTarget_min v B g t)

/-- Lower bound on the minimum bundle value after `reallocStep` in terms of the target's pre-insert
value. -/
lemma reallocTarget_le_bundleMin_step {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {g : α} (hg : g ∈ M) :
    v (removeItem B g (reallocTarget v B g)) ≤ GameTheory.bundleMin (reallocStep v B g) v := by
  rw [GameTheory.le_bundleMin_iff]
  intro t
  by_cases htj : t = reallocTarget v B g
  · rw [htj]
    set j := reallocTarget v B g
    have : reallocStep v B g j = insert g (removeItem B g j) := by
      simp [reallocStep, j]
    rw [this]
    have hins : v (insert g (removeItem B g j)) = v {g} + v (removeItem B g j) :=
      hv.insert_of_notMem (Set.sdiff_subset.trans (hB.subset j))
        ((hB.finite hM j).subset Set.sdiff_subset) hg (fun h ↦ h.2 rfl)
    have hgnn : 0 ≤ v {g} :=
      hv.nonneg_of_isNonnegOn hnn (Set.singleton_subset_iff.mpr hg) (Set.finite_singleton g)
    linarith
  · have : reallocStep v B g t = removeItem B g t := by simp [reallocStep, htj]
    rw [this]
    exact reallocTarget_min v B g t

/-- Lemma H.2 (`lem:chores-invariants`, max part): One step of `Realloc` / `Chore-Realloc` never
increases the maximum bundle value. -/
theorem reallocStep_bundleMax_anti {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {g : α} (hg : g ∈ M) :
    bundleMax (reallocStep v B g) v ≤ bundleMax B v := by
  have hgU : g ∈ ⋃ t, B t := hB.iUnion_eq.symm ▸ hg
  rcases Set.mem_iUnion.mp hgU with ⟨k, hgk⟩
  set j := reallocTarget v B g
  rw [bundleMax_le_iff]
  intro t
  by_cases htj : t = j
  · rw [htj]
    have hins : reallocStep v B g j = insert g (removeItem B g j) := by simp [reallocStep, j]
    rw [hins]
    have hinsv : v (insert g (removeItem B g j)) = v {g} + v (removeItem B g j) :=
      hv.insert_of_notMem (Set.sdiff_subset.trans (hB.subset j))
        ((hB.finite hM j).subset Set.sdiff_subset) hg (fun h ↦ h.2 rfl)
    have hmink : v (removeItem B g j) ≤ v (removeItem B g k) := reallocTarget_min v B g k
    have hBk : v (removeItem B g k) = v (B k) - v {g} :=
      hv.sdiff_singleton (hB.subset k) (hB.finite hM k) hgk
    have hmaxk : v (B k) ≤ bundleMax B v := le_bundleMax B v k
    linarith
  · have hrem : reallocStep v B g t = removeItem B g t := by simp [reallocStep, j, htj]
    rw [hrem]
    have hmono : v (removeItem B g t) ≤ v (B t) :=
      hv.mono_of_isNonnegOn hnn Set.sdiff_subset (hB.subset t) (hB.finite hM t)
    exact hmono.trans (le_bundleMax B v t)

/-- Trace of allocations produced by running `reallocStep` along the first `t` items of list `w`. -/
noncomputable def reallocTrace {n : ℕ} [NeZero n] (v : Set α → ℝ)
    (B : Fin n → Set α) (w : List α) : ℕ → (Fin n → Set α)
  | 0 => B
  | t + 1 =>
      if h : t < w.length then
        reallocStep v (reallocTrace v B w t) w[t]
      else
        reallocTrace v B w t

lemma reallocTrace_succ_of_lt {n : ℕ} [NeZero n] (v : Set α → ℝ) (B : Fin n → Set α)
    (w : List α) {t : ℕ} (ht : t < w.length) :
    reallocTrace v B w (t + 1) = reallocStep v (reallocTrace v B w t) w[t] := by
  simp [reallocTrace, ht]

lemma reallocTrace_preserves_alloc {M : Set α} {n : ℕ} [NeZero n] (v : Set α → ℝ)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {w : List α}
    (hwM : ∀ g ∈ w, g ∈ M) :
    ∀ t, GameTheory.IsAllocationOn M (reallocTrace v B w t) := by
  intro t
  induction t with
  | zero => exact hB
  | succ t ih =>
    by_cases ht : t < w.length
    · rw [reallocTrace_succ_of_lt v B w ht]
      exact reallocStep_preserves_alloc v ih (hwM _ (List.getElem_mem ht))
    · simp [reallocTrace, ht, ih]

/-- Lemma A.2 (`lem:monotone-min`) across arbitrary steps `s ≤ t` of the trace. -/
theorem reallocTrace_bundleMin_mono {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {w : List α}
    (hwM : ∀ g ∈ w, g ∈ M) {s t : ℕ} (hst : s ≤ t) :
    GameTheory.bundleMin (reallocTrace v B w s) v ≤
      GameTheory.bundleMin (reallocTrace v B w t) v := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    exact le_rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hsle : s ≤ t := Nat.lt_succ_iff.mp hlt
      refine (ih hsle).trans ?_
      by_cases ht : t < w.length
      · rw [reallocTrace_succ_of_lt v B w ht]
        exact reallocStep_bundleMin_mono hM hv hnn
          (reallocTrace_preserves_alloc v hB hwM t) (hwM _ (List.getElem_mem ht))
      · simp [reallocTrace, ht]

/-- Lemma H.2 (`lem:chores-invariants`, max part) across arbitrary steps `s ≤ t` of the trace. -/
theorem reallocTrace_bundleMax_anti {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {w : List α}
    (hwM : ∀ g ∈ w, g ∈ M) {s t : ℕ} (hst : s ≤ t) :
    bundleMax (reallocTrace v B w t) v ≤ bundleMax (reallocTrace v B w s) v := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    exact le_rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hsle : s ≤ t := Nat.lt_succ_iff.mp hlt
      refine le_trans ?_ (ih hsle)
      by_cases ht : t < w.length
      · rw [reallocTrace_succ_of_lt v B w ht]
        exact reallocStep_bundleMax_anti hM hv hnn
          (reallocTrace_preserves_alloc v hB hwM t) (hwM _ (List.getElem_mem ht))
      · simp [reallocTrace, ht]

/-- Once item `w[idx]` has been processed (at step `idx + 1`), its bundle membership never
changes at any later step `r ≥ idx + 1` (assuming `w.Nodup`). -/
lemma reallocTrace_mem_stable {n : ℕ} [NeZero n] (v : Set α → ℝ) (B : Fin n → Set α)
    {w : List α} (hnodup : w.Nodup) {idx : ℕ} (hidx : idx < w.length)
    (j : Fin n) {r : ℕ} (hr : idx + 1 ≤ r) (hrlen : r ≤ w.length) :
    w[idx] ∈ reallocTrace v B w r j ↔ w[idx] ∈ reallocTrace v B w (idx + 1) j := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hr with heq | hlt
    · rw [heq]
    · have hle : idx + 1 ≤ r := Nat.lt_succ_iff.mp hlt
      have hrlt : r < w.length := Nat.lt_of_succ_le hrlen
      rw [reallocTrace_succ_of_lt v B w hrlt]
      have hne : w[idx] ≠ w[r] := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnodup).mp heq
        omega
      rw [mem_reallocStep_iff_of_ne v _ hne j]
      exact ih hle (Nat.le_of_lt hrlt)

/-- Lemma A.3 (`lem:efx-output`) & Lemma H.1 (`lem:chores-realloc`, EFX part):
At step `w.length`, every bundle EFX-dominates every other bundle under `v`. -/
theorem reallocTrace_efx {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {w : List α}
    (hnodup : w.Nodup) (hwM : ∀ g, g ∈ w ↔ g ∈ M)
    (hsorted : w.Pairwise (fun x y ↦ v {y} ≤ v {x})) :
    ∀ (j i : Fin n), EFXDominates v (reallocTrace v B w w.length i)
      (reallocTrace v B w w.length j) := by
  have hwM' : ∀ g ∈ w, g ∈ M := fun g hg ↦ (hwM g).mp hg
  have hallocEnd : GameTheory.IsAllocationOn M (reallocTrace v B w w.length) :=
    reallocTrace_preserves_alloc v hB hwM' w.length
  intro j i
  rw [efxDominates_iff]
  intro g' hg'
  -- Collect all indices of items in the final bundle `reallocTrace v B w w.length j`.
  classical
  let idxSet : Finset (Fin w.length) :=
    Finset.univ.filter (fun p : Fin w.length ↦ w[p.1] ∈ reallocTrace v B w w.length j)
  have hg'M : g' ∈ M := hallocEnd.subset j hg'
  have hg'w : g' ∈ w := (hwM g').mpr hg'M
  rcases List.getElem_of_mem hg'w with ⟨idx', hidx', hget'⟩
  have hne : idxSet.Nonempty := by
    refine ⟨⟨idx', hidx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [hget'] using hg'
  obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ :=
    Finset.exists_max_image idxSet (fun p : Fin w.length ↦ p.1) hne
  have hpmax_in : w[pmax.1] ∈ reallocTrace v B w w.length j := (Finset.mem_filter.mp hpmax_mem).2
  set t := pmax.1
  have ht : t < w.length := pmax.2
  set g := w[t]
  -- `v {g} ≤ v {g'}` because `idx' ≤ t` and `w` is sorted non-increasingly.
  have hle_val : v {g} ≤ v {g'} := by
    have hidx'_mem : ⟨idx', hidx'⟩ ∈ idxSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hget'] using hg'
    have hle_idx : idx' ≤ t := hpmax_ge ⟨idx', hidx'⟩ hidx'_mem
    rcases Nat.eq_or_lt_of_le hle_idx with heq | hlt
    · have : g = g' := by simp [g, ← hget', heq]
      rw [this]
    · have hpw := List.pairwise_iff_getElem.mp hsorted idx' t hidx' ht hlt
      simpa [g, hget'] using hpw
  -- `g` was placed into bundle `j` at step `t` (so `j = reallocTarget ...`).
  have hj_target : j = reallocTarget v (reallocTrace v B w t) g := by
    have hg_at_t1 : g ∈ reallocTrace v B w (t + 1) j :=
      (reallocTrace_mem_stable v B hnodup ht j (Nat.succ_le_of_lt ht) le_rfl).mp hpmax_in
    rw [reallocTrace_succ_of_lt v B w ht] at hg_at_t1
    by_contra hne_j
    simp [reallocStep, removeItem, hne_j, g] at hg_at_t1
  -- Every item `x ∈ final j \ {g}` was processed at some index `< t`, hence was already in
  -- `removeItem (reallocTrace v B w t) g j`.
  have hsub : reallocTrace v B w w.length j \ {g} ⊆
      removeItem (reallocTrace v B w t) g j := by
    intro x hx
    have hxM : x ∈ M := hallocEnd.subset j hx.1
    rcases List.getElem_of_mem ((hwM x).mpr hxM) with ⟨s, hs, hgets⟩
    have hs_mem : ⟨s, hs⟩ ∈ idxSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hgets] using hx.1
    have hsle : s ≤ t := hpmax_ge ⟨s, hs⟩ hs_mem
    have hsne : s ≠ t := by
      intro heq
      apply hx.2
      simp [g, ← hgets, heq]
    have hslt : s < t := Nat.lt_of_le_of_ne hsle hsne
    have hst1 : s + 1 ≤ t := Nat.succ_le_of_lt hslt
    have hx_at_s1 : w[s] ∈ reallocTrace v B w (s + 1) j :=
      (reallocTrace_mem_stable v B hnodup hs j (Nat.succ_le_of_lt hs) le_rfl).mp
        (by simpa [hgets] using hx.1)
    have hx_at_t : w[s] ∈ reallocTrace v B w t j :=
      (reallocTrace_mem_stable v B hnodup hs j hst1 (Nat.le_of_lt ht)).mpr hx_at_s1
    exact ⟨by simpa [hgets] using hx_at_t, hx.2⟩
  -- Now chain the inequalities:
  -- Chain: `v (end j \ {g'}) ≤ v (end j \ {g}) ≤ v (rem_t j) ≤ bundleMin (t+1) ≤ v (end i)`.
  have h1 : v (reallocTrace v B w w.length j \ {g'}) ≤
      v (reallocTrace v B w w.length j \ {g}) := by
    rw [hv.sdiff_singleton (hallocEnd.subset j) (hallocEnd.finite hM j) hg',
      hv.sdiff_singleton (hallocEnd.subset j) (hallocEnd.finite hM j) hpmax_in]
    linarith
  have halloc_t : GameTheory.IsAllocationOn M (reallocTrace v B w t) :=
    reallocTrace_preserves_alloc v hB hwM' t
  have h2 : v (reallocTrace v B w w.length j \ {g}) ≤
      v (removeItem (reallocTrace v B w t) g j) :=
    hv.mono_of_isNonnegOn hnn hsub (Set.sdiff_subset.trans (halloc_t.subset j))
      ((halloc_t.finite hM j).subset Set.sdiff_subset)
  have h3 : v (removeItem (reallocTrace v B w t) g j) ≤
      GameTheory.bundleMin (reallocTrace v B w (t + 1)) v := by
    rw [reallocTrace_succ_of_lt v B w ht, hj_target]
    exact reallocTarget_le_bundleMin_step hM hv hnn halloc_t (hwM' g (List.getElem_mem ht))
  have h4 : GameTheory.bundleMin (reallocTrace v B w (t + 1)) v ≤
      GameTheory.bundleMin (reallocTrace v B w w.length) v :=
    reallocTrace_bundleMin_mono hM hv hnn hB hwM' (Nat.succ_le_of_lt ht)
  have h5 : GameTheory.bundleMin (reallocTrace v B w w.length) v ≤
      v (reallocTrace v B w w.length i) :=
    GameTheory.bundleMin_le _ v i
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Sorted non-increasing list of all items in a finite ground set `M`. -/
noncomputable def sortedItems {M : Set α} (hM : M.Finite) (v : Set α → ℝ) : List α :=
  letI : DecidableRel (fun x y : α ↦ v {y} ≤ v {x}) := fun _ _ ↦ Classical.dec _
  hM.toFinset.toList.mergeSort (fun x y ↦ decide (v {y} ≤ v {x}))

lemma sortedItems_nodup {M : Set α} (hM : M.Finite) (v : Set α → ℝ) :
    (sortedItems hM v).Nodup := by
  unfold sortedItems
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

lemma mem_sortedItems_iff {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (g : α) :
    g ∈ sortedItems hM v ↔ g ∈ M := by
  unfold sortedItems
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]

lemma sortedItems_length {M : Set α} (hM : M.Finite) (v : Set α → ℝ) :
    (sortedItems hM v).length = hM.toFinset.card := by
  simp only [sortedItems, List.length_mergeSort, Finset.length_toList]

lemma sortedItems_pairwise {M : Set α} (hM : M.Finite) (v : Set α → ℝ) :
    (sortedItems hM v).Pairwise (fun x y ↦ v {y} ≤ v {x}) := by
  classical
  unfold sortedItems
  have hpw := List.pairwise_mergeSort
    (le := fun x y : α ↦ decide (v {y} ≤ v {x}))
    (l := hM.toFinset.toList)
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (by
      intro a b
      rcases le_total (v {b}) (v {a}) with h | h <;> simp [h])
  exact hpw.imp fun h ↦ by simpa only [decide_eq_true_eq] using h

/-- Algorithm 3 (`Realloc` / `Chore-Realloc`): run `reallocTrace` for `|M|` steps on the sorted
items of `M`. -/
noncomputable def realloc {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    (v : Set α → ℝ) (B : Fin n → Set α) : Fin n → Set α :=
  let w := sortedItems hM v
  reallocTrace v B w w.length

lemma realloc_isAllocationOn {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    (v : Set α → ℝ) {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) :
    GameTheory.IsAllocationOn M (realloc hM v B) :=
  reallocTrace_preserves_alloc v hB (fun g hg ↦ (mem_sortedItems_iff hM v g).mp hg) _

/-- Corollary A.2 (`cor:preservs`): `Realloc` preserves (weakly increases) the minimum bundle
value. -/
theorem realloc_bundleMin_ge {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) :
    GameTheory.bundleMin B v ≤ GameTheory.bundleMin (realloc hM v B) v :=
  reallocTrace_bundleMin_mono hM hv hnn hB (fun g hg ↦ (mem_sortedItems_iff hM v g).mp hg)
    (Nat.zero_le _)

/-- Corollary for chores (Lemma H.1 part 2): `Realloc` / `Chore-Realloc` weakly decreases the
maximum bundle value. -/
theorem realloc_bundleMax_le {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) :
    bundleMax (realloc hM v B) v ≤ bundleMax B v :=
  reallocTrace_bundleMax_anti hM hv hnn hB (fun g hg ↦ (mem_sortedItems_iff hM v g).mp hg)
    (Nat.zero_le _)

/-- Lemma A.3 (`lem:efx-output`): Every bundle produced by `Realloc` EFX-dominates every other
bundle under `v`. -/
theorem realloc_efxDominates {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) :
    ∀ j i, EFXDominates v (realloc hM v B i) (realloc hM v B j) :=
  reallocTrace_efx hM hv hnn hB (sortedItems_nodup hM v) (mem_sortedItems_iff hM v)
    (sortedItems_pairwise hM v)

theorem realloc_isEFXSatisfied {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) (i : Fin n) :
    IsEFXSatisfied v (realloc hM v B) i := by
  rw [isEFXSatisfied_iff]
  exact fun k _ ↦ realloc_efxDominates hM hv hnn hB k i

/-- Lemma A.1 (`lem:new_realloc`): Given any additive nonnegative valuation `v` and any
`n`-partition `B` of `M`, `Realloc` transforms `B` in `|M|` iterations into an EFX partition
with weakly larger minimum bundle value (and weakly smaller maximum bundle value). -/
theorem lemma_new_realloc {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) :
    let B' := realloc hM v B
    GameTheory.IsAllocationOn M B' ∧
      (∀ i, IsEFXSatisfied v B' i) ∧
      GameTheory.bundleMin B v ≤ GameTheory.bundleMin B' v ∧
      bundleMax B' v ≤ bundleMax B v :=
  ⟨realloc_isAllocationOn hM v hB,
    realloc_isEFXSatisfied hM hv hnn hB,
    realloc_bundleMin_ge hM hv hnn hB,
    realloc_bundleMax_le hM hv hnn hB⟩

/-- Corollary A.1 (`cor:poly_mms`), generalized to any `(1 - ε)`-MMS partition (set `ε = 0` for
exact MMS): applying `Realloc` yields an `MMS^(ε)-EFX` partition. -/
theorem corollary_poly_mms_approx {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B)
    (hBmin : ∀ j, (1 - ε) * mmsVal M n v ≤ v (B j)) :
    IsMMSEFXPartition M n v ε (realloc hM v B) := by
  rw [isMMSEFXPartition_iff]
  refine ⟨realloc_isAllocationOn hM v hB, ?_, realloc_isEFXSatisfied hM hv hnn hB⟩
  intro j
  have h1 : (1 - ε) * mmsVal M n v ≤ GameTheory.bundleMin B v :=
    GameTheory.le_bundleMin_iff.mpr hBmin
  exact h1.trans ((realloc_bundleMin_ge hM hv hnn hB).trans (GameTheory.bundleMin_le _ v j))

/-- Corollary A.1 (`cor:poly_mms`): Given an exact `MMS(v, n)` partition, `Realloc` outputs an
`MMS-EFX` partition. -/
theorem corollary_poly_mms {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B)
    (hBmms : ∀ j, mmsVal M n v ≤ v (B j)) :
    IsMMSEFXPartition M n v 0 (realloc hM v B) :=
  corollary_poly_mms_approx hM hv hnn hB (by simpa using hBmms)

end ReallocAlgorithm

end Papers.arxiv_2602_14668
