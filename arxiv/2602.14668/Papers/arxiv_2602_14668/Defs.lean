/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import PaperLib.Optimization.GameTheory.FairDivision
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Preliminaries and Fairness Criteria for arXiv:2602.14668v2

Core definitions and basic implications from Section 2 and Section 3.1 of
*Near-Optimal Best-of-Both-Worlds Fairness for Few Agents*
(Moshe Babaioff and Gefen Frosh, arXiv:2602.14668v2).

Reuses `GameTheory.IsAdditiveOn`, `GameTheory.IsNonnegOn`, `GameTheory.IsAllocationOn`,
`GameTheory.bundleMin`, and `GameTheory.maximinShare` from
`PaperLib.Optimization.GameTheory.FairDivision`.

## Main declarations

- `allocs`, `propShare`, `mmsVal`: allocation family, proportional share, and maximin share
  (Definition 2.1).
- `EFXDominates`, `IsEFXSatisfied`, `IsEFX`, `IsEFXPlusSatisfied`, `IsEFXPlus`:
  EFX and `EFX_+` (Definition 2.2), and `top_isEFXSatisfied` (Observation 2.1).
- `IsEEFXCertificate`, `IsEEFXSatisfied`, `IsEEFX`, `IsEEFXPlus`:
  Epistemic EFX and certificates (Definition 2.3).
- `mxsVal`, `IsMXS`, `mxsPlusVal`, `IsMXSPlus`:
  Minimum EFX share (Definition 2.4), `isEEFXPlus_imp_isMXSPlus` (Theorem 2.1),
  `isEEFX_imp_isMXS` (Observation 2.2), `isEFX_imp_isEFXPlus` (Observation 2.3),
  and `isEEFX_imp_isEEFXPlus` (Corollary 2.1).
- `IsMMSEFXPartition` (Definition 3.1) and `IsEpsIMMX`, `IsIMMX` (Definition 3.2).
- `RandomizedAllocation`, `expectedVal`, `IsExAnteProp`, `IsExAnteAlphaProp`, `IsExAnteEF`.
- `IsResidualSelfFeasible`, `rmmsVal`, `IsRMMS`, `IsAlphaRMMS`, and finite attainment
  `isResidualSelfFeasible_rmmsVal` (Appendix F / Definition F.1).
-/

public section

open scoped BigOperators Function

namespace Papers.arxiv_2602_14668

section BasicModel

variable {α ι : Type*}

/-- The family of all complete allocations of ground set `M` among agents indexed by `ι`. -/
def allocs (ι : Type*) (M : Set α) : Set (ι → Set α) :=
  {A | GameTheory.IsAllocationOn M A}

lemma mem_allocs_iff {M : Set α} {A : ι → Set α} :
    A ∈ allocs ι M ↔ GameTheory.IsAllocationOn M A :=
  Iff.rfl

lemma allocs_finite [Finite ι] {M : Set α} (hM : M.Finite) : (allocs ι M).Finite :=
  GameTheory.isAllocationOn_finite hM

lemma allocs_nonempty [Nonempty ι] (M : Set α) : (allocs ι M).Nonempty :=
  GameTheory.isAllocationOn_nonempty M

/-- Helper to form a 2-agent allocation from two bundles. -/
def pairAlloc (A B : Set α) : Fin 2 → Set α :=
  fun i ↦ if i = 0 then A else B

@[simp]
lemma pairAlloc_zero (A B : Set α) : pairAlloc A B 0 = A := by simp [pairAlloc]

@[simp]
lemma pairAlloc_one (A B : Set α) : pairAlloc A B 1 = B := by simp [pairAlloc]

/-- Helper to form a 3-agent allocation from three bundles. -/
def tripleAlloc (A B C : Set α) : Fin 3 → Set α :=
  fun i ↦ if i = 0 then A else if i = 1 then B else C

@[simp]
lemma tripleAlloc_zero (A B C : Set α) : tripleAlloc A B C 0 = A := by simp [tripleAlloc]

@[simp]
lemma tripleAlloc_one (A B C : Set α) : tripleAlloc A B C 1 = B := by simp [tripleAlloc]

@[simp]
lemma tripleAlloc_two (A B C : Set α) : tripleAlloc A B C 2 = C := by simp [tripleAlloc]

lemma isAllocationOn_pairAlloc_iff {M A B : Set α} :
    GameTheory.IsAllocationOn M (pairAlloc A B) ↔ A ∪ B = M ∧ Disjoint A B := by
  rw [GameTheory.isAllocationOn_iff]
  constructor
  · rintro ⟨_, hU, hD⟩
    refine ⟨?_, hD (by decide : (0 : Fin 2) ≠ 1)⟩
    rw [← hU]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, pairAlloc_zero, pairAlloc_one]
  · rintro ⟨hU, hD⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, pairAlloc_zero]; rw [← hU]; exact Set.subset_union_left
      · simp only [Fin.mk_one, pairAlloc_one]; rw [← hU]; exact Set.subset_union_right
    · rw [← hU]
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_two, pairAlloc_zero, pairAlloc_one]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hD
      · exact hD.symm
      · exact (hij rfl).elim

private lemma tripleAlloc_iUnion (A B C : Set α) :
    (⋃ i : Fin 3, tripleAlloc A B C i) = A ∪ B ∪ C := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

lemma isAllocationOn_tripleAlloc_iff {M A B C : Set α} :
    GameTheory.IsAllocationOn M (tripleAlloc A B C) ↔
      A ∪ B ∪ C = M ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  rw [GameTheory.isAllocationOn_iff, tripleAlloc_iUnion]
  constructor
  · rintro ⟨_, hU, hD⟩
    exact ⟨hU, hD (by decide : (0 : Fin 3) ≠ 1),
      hD (by decide : (0 : Fin 3) ≠ 2), hD (by decide : (1 : Fin 3) ≠ 2)⟩
  · rintro ⟨hU, hAB, hAC, hBC⟩
    refine ⟨?_, hU, ?_⟩
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, tripleAlloc_zero]; rw [← hU]
        exact Set.subset_union_left.trans Set.subset_union_left
      · simp only [Fin.mk_one, tripleAlloc_one]; rw [← hU]
        exact Set.subset_union_right.trans Set.subset_union_left
      · simp only [Fin.reduceFinMk, tripleAlloc_two]; rw [← hU]
        exact Set.subset_union_right
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hAB
      · exact hAC
      · exact hAB.symm
      · exact (hij rfl).elim
      · exact hBC
      · exact hAC.symm
      · exact hBC.symm
      · exact (hij rfl).elim

/-- Permuting an allocation by an equivalence of agent indices preserves `IsAllocationOn`. -/
lemma isAllocationOn_comp_equiv {M : Set α} {A : ι → Set α}
    (hA : GameTheory.IsAllocationOn M A) (e : ι ≃ ι) :
    GameTheory.IsAllocationOn M (A ∘ e) := by
  rw [GameTheory.isAllocationOn_iff]
  refine ⟨fun i ↦ hA.subset (e i), ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      rw [← hA.iUnion_eq]
      exact Set.mem_iUnion.mpr ⟨e i, hi⟩
    · intro hx
      rw [← hA.iUnion_eq] at hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
      exact ⟨e.symm j, by simpa using hj⟩
  · intro i j hij
    exact hA.disjoint (e.injective.ne hij)

/-- The proportional share `PROP(v, n) = v(M) / n` (Section 2.2).
Totalized safely via `n > 0` hypotheses in all theorems. -/
noncomputable def propShare (M : Set α) (n : ℕ) (v : Set α → ℝ) : ℝ :=
  v M / (n : ℝ)

lemma propShare_def (M : Set α) (n : ℕ) (v : Set α → ℝ) :
    propShare M n v = v M / (n : ℝ) := by
  rw [propShare]

/-- Definition 2.1: Maximin share `MMS(v, n)` over all `n`-partitions of `M`. -/
noncomputable def mmsVal (M : Set α) (n : ℕ) [NeZero n] (v : Set α → ℝ) : ℝ :=
  GameTheory.maximinShare (allocs (Fin n) M) v

lemma mmsVal_def (M : Set α) (n : ℕ) [NeZero n] (v : Set α → ℝ) :
    mmsVal M n v = GameTheory.maximinShare (allocs (Fin n) M) v := by
  rw [mmsVal]

lemma exists_mms_partition {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n] (v : Set α → ℝ) :
    ∃ A : Fin n → Set α,
      GameTheory.IsAllocationOn M A ∧ mmsVal M n v = GameTheory.bundleMin A v :=
  GameTheory.exists_mem_maximinShare_eq (allocs_finite hM) (allocs_nonempty M)

lemma bundleMin_le_mmsVal {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n] {v : Set α → ℝ}
    {A : Fin n → Set α} (hA : GameTheory.IsAllocationOn M A) :
    GameTheory.bundleMin A v ≤ mmsVal M n v :=
  GameTheory.bundleMin_le_maximinShare (allocs_finite hM) hA

lemma mmsVal_nonneg {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n] {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) :
    0 ≤ mmsVal M n v :=
  GameTheory.maximinShare_nonneg_of_nonneg (allocs_finite hM) (allocs_nonempty M)
    fun _ hA j ↦ hv.nonneg_of_isNonnegOn hnn (hA.subset j) (hA.finite hM j)

/-- For any additive valuation `v` on finite `M` and `n > 0`, `MMS(v, n) ≤ PROP(v, n)`. -/
lemma mmsVal_le_propShare {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n] {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) :
    mmsVal M n v ≤ propShare M n v := by
  obtain ⟨A, hA, hEq⟩ := exists_mms_partition hM n v
  rw [hEq, propShare]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [le_div_iff₀ hn_pos]
  have hsum : v M = ∑ j : Fin n, v (A j) := hv.sum_of_isAllocationOn hA hM
  have hle : ∑ _j : Fin n, GameTheory.bundleMin A v ≤ ∑ j : Fin n, v (A j) :=
    Finset.sum_le_sum fun j _ ↦ GameTheory.bundleMin_le A v j
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hsum]
    using hle

lemma bundleMin_pairAlloc (A B : Set α) (v : Set α → ℝ) :
    GameTheory.bundleMin (pairAlloc A B) v = min (v A) (v B) := by
  apply le_antisymm
  · exact le_min (GameTheory.bundleMin_le (pairAlloc A B) v 0)
      (GameTheory.bundleMin_le (pairAlloc A B) v 1)
  · rw [GameTheory.le_bundleMin_iff]
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma bundleMin_tripleAlloc (A B C : Set α) (v : Set α → ℝ) :
    GameTheory.bundleMin (tripleAlloc A B C) v = min (v A) (min (v B) (v C)) := by
  apply le_antisymm
  · exact le_min (GameTheory.bundleMin_le (tripleAlloc A B C) v 0)
      (le_min (GameTheory.bundleMin_le (tripleAlloc A B C) v 1)
        (GameTheory.bundleMin_le (tripleAlloc A B C) v 2))
  · rw [GameTheory.le_bundleMin_iff]
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

lemma mmsVal_pair_ge_min {M A B : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hU : A ∪ B = M) (hD : Disjoint A B) :
    min (v A) (v B) ≤ mmsVal M 2 v := by
  rw [← bundleMin_pairAlloc]
  exact bundleMin_le_mmsVal hM (isAllocationOn_pairAlloc_iff.mpr ⟨hU, hD⟩)

/-- A valuation is monotone on subsets of `M`: `S ⊆ T ⊆ M → v S ≤ v T`. -/
def IsMonotoneOn (M : Set α) (v : Set α → ℝ) : Prop :=
  ∀ ⦃S T⦄, S ⊆ T → T ⊆ M → v S ≤ v T

lemma isMonotoneOn_iff {M : Set α} {v : Set α → ℝ} :
    IsMonotoneOn M v ↔ ∀ ⦃S T⦄, S ⊆ T → T ⊆ M → v S ≤ v T := Iff.rfl

lemma isMonotoneOn_of_additive_nonneg {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) :
    IsMonotoneOn M v :=
  fun _ _ hST hTM ↦ hv.mono_of_isNonnegOn hnn hST hTM (hM.subset hTM)

end BasicModel

/-! ### EFX, EFX+, EEFX, and MXS (Section 2.2) -/

section EnvyCriteria

variable {α ι : Type*}

/-- Bundle `X` EFX-dominates bundle `Y` under `v` (strong EFX, including zero-valued goods,
Definition 2.2 / Plaut–Roughgarden 2020). -/
def EFXDominates (v : Set α → ℝ) (X Y : Set α) : Prop :=
  ∀ g ∈ Y, v (Y \ {g}) ≤ v X

lemma efxDominates_iff {v : Set α → ℝ} {X Y : Set α} :
    EFXDominates v X Y ↔ ∀ g ∈ Y, v (Y \ {g}) ≤ v X := Iff.rfl

/-- Weak EFX-dominance (`EFX_+`, Caragiannis et al. 2019): only requires eliminating envy after
removing goods whose removal strictly decreases `v(Y)` (equivalently `v {g} > 0` for additive). -/
def EFXPlusDominates (v : Set α → ℝ) (X Y : Set α) : Prop :=
  ∀ g ∈ Y, v (Y \ {g}) < v Y → v (Y \ {g}) ≤ v X

lemma EFXDominates.toPlus {v : Set α → ℝ} {X Y : Set α} (h : EFXDominates v X Y) :
    EFXPlusDominates v X Y :=
  fun g hg _ ↦ h g hg

/-- Definition 2.2: Agent `i` is EFX-satisfied by allocation `A` under valuation `v`. -/
def IsEFXSatisfied (v : Set α → ℝ) (A : ι → Set α) (i : ι) : Prop :=
  ∀ k, k ≠ i → EFXDominates v (A i) (A k)

lemma isEFXSatisfied_iff {v : Set α → ℝ} {A : ι → Set α} {i : ι} :
    IsEFXSatisfied v A i ↔ ∀ k, k ≠ i → EFXDominates v (A i) (A k) := Iff.rfl

/-- `EFX_+`-satisfaction for agent `i` under allocation `A`. -/
def IsEFXPlusSatisfied (v : Set α → ℝ) (A : ι → Set α) (i : ι) : Prop :=
  ∀ k, k ≠ i → EFXPlusDominates v (A i) (A k)

/-- Definition 2.2: Allocation `A` is an EFX allocation under profile `v`. -/
def IsEFX (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i, IsEFXSatisfied (v i) A i

lemma isEFX_iff {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsEFX v A ↔ ∀ i, IsEFXSatisfied (v i) A i := Iff.rfl

/-- Allocation `A` is an `EFX_+` allocation under profile `v`. -/
def IsEFXPlus (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i, IsEFXPlusSatisfied (v i) A i

/-- Observation 2.1 (`obs:top-is-EFX`): If agent `i` values her own bundle highest among all
bundles in `A`, then agent `i` is EFX-satisfied. -/
theorem top_isEFXSatisfied {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A : ι → Set α} (hA : GameTheory.IsAllocationOn M A) {i : ι}
    (htop : ∀ k, v (A k) ≤ v (A i)) :
    IsEFXSatisfied v A i := by
  intro k _ g _
  have hsub : A k \ {g} ⊆ A k := Set.sdiff_subset
  exact (hv.mono_of_isNonnegOn hnn hsub (hA.subset k) (hA.finite hM k)).trans (htop k)

/-- Observation 2.1 for general monotone valuations. -/
theorem top_isEFXSatisfied_monotone {M : Set α} {v : Set α → ℝ} (hmono : IsMonotoneOn M v)
    {A : ι → Set α} (hA : GameTheory.IsAllocationOn M A) {i : ι}
    (htop : ∀ k, v (A k) ≤ v (A i)) :
    IsEFXSatisfied v A i :=
  fun k _ _ _ ↦ (hmono Set.sdiff_subset (hA.subset k)).trans (htop k)

/-- Observation 2.3 (`EFX ⇒ EFX_+`): Every EFX allocation is an `EFX_+` allocation. -/
theorem isEFX_imp_isEFXPlus {v : ι → Set α → ℝ} {A : ι → Set α} (h : IsEFX v A) :
    IsEFXPlus v A :=
  fun i k hk ↦ (h i k hk).toPlus

/-- Definition 2.3: Allocation `Y` is an EEFX certificate for agent `i` and bundle `X`. -/
def IsEEFXCertificate (M : Set α) (v : Set α → ℝ) (X : Set α) (Y : ι → Set α) (i : ι) : Prop :=
  GameTheory.IsAllocationOn M Y ∧ Y i = X ∧ IsEFXSatisfied v Y i

lemma isEEFXCertificate_iff {M : Set α} {v : Set α → ℝ} {X : Set α} {Y : ι → Set α} {i : ι} :
    IsEEFXCertificate M v X Y i ↔
      GameTheory.IsAllocationOn M Y ∧ Y i = X ∧ IsEFXSatisfied v Y i := Iff.rfl

/-- Weak (`EEFX_+`) certificate for agent `i` and bundle `X`. -/
def IsEEFXPlusCertificate (M : Set α) (v : Set α → ℝ) (X : Set α) (Y : ι → Set α) (i : ι) : Prop :=
  GameTheory.IsAllocationOn M Y ∧ Y i = X ∧ IsEFXPlusSatisfied v Y i

/-- Definition 2.3: Agent `i` is EEFX-satisfied by bundle `X` (with respect to `M` and `ι`). -/
def IsEEFXSatisfied (M : Set α) (v : Set α → ℝ) (ι : Type*) (i : ι) (X : Set α) : Prop :=
  ∃ Y : ι → Set α, IsEEFXCertificate M v X Y i

lemma isEEFXSatisfied_iff {M : Set α} {v : Set α → ℝ} {i : ι} {X : Set α} :
    IsEEFXSatisfied M v ι i X ↔ ∃ Y : ι → Set α, IsEEFXCertificate M v X Y i := Iff.rfl

/-- Agent `i` is `EEFX_+`-satisfied by bundle `X`. -/
def IsEEFXPlusSatisfied (M : Set α) (v : Set α → ℝ) (ι : Type*) (i : ι) (X : Set α) : Prop :=
  ∃ Y : ι → Set α, IsEEFXPlusCertificate M v X Y i

/-- Definition 2.3: Allocation `A` is Epistemic EFX (EEFX). -/
def IsEEFX (M : Set α) (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i, IsEEFXSatisfied M (v i) ι i (A i)

lemma isEEFX_iff {M : Set α} {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsEEFX M v A ↔ ∀ i, IsEEFXSatisfied M (v i) ι i (A i) := Iff.rfl

/-- Allocation `A` is `EEFX_+`. -/
def IsEEFXPlus (M : Set α) (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i, IsEEFXPlusSatisfied M (v i) ι i (A i)

/-- EFX satisfaction implies EEFX satisfaction (with `A` itself as certificate). -/
lemma isEFXSatisfied_imp_isEEFXSatisfied {M : Set α} {v : Set α → ℝ} {A : ι → Set α}
    (hA : GameTheory.IsAllocationOn M A) {i : ι} (hefx : IsEFXSatisfied v A i) :
    IsEEFXSatisfied M v ι i (A i) :=
  ⟨A, hA, rfl, hefx⟩

/-- Corollary 2.1 (`EEFX ⇒ EEFX_+`): Every EEFX allocation is an `EEFX_+` allocation. -/
theorem isEEFX_imp_isEEFXPlus {M : Set α} {v : ι → Set α → ℝ} {A : ι → Set α}
    (h : IsEEFX M v A) : IsEEFXPlus M v A := by
  intro i
  rcases h i with ⟨Y, hY, hYi, hEFX⟩
  exact ⟨Y, hY, hYi, fun k hk ↦ (hEFX k hk).toPlus⟩

/-- EEFX satisfaction is independent of the agent slot `i` when `ι` is permuted. -/
lemma isEEFXSatisfied_of_exists_slot {M : Set α} {v : Set α → ℝ} {X : Set α}
    {Y : ι → Set α} {j : ι} (hcert : IsEEFXCertificate M v X Y j) (i : ι) :
    IsEEFXSatisfied M v ι i X := by
  classical
  obtain ⟨hY_alloc, hYj, hY_efx⟩ := isEEFXCertificate_iff.mp hcert
  let e : ι ≃ ι := Equiv.swap i j
  refine ⟨Y ∘ e, isAllocationOn_comp_equiv hY_alloc e, ?_, ?_⟩
  · simp [e, hYj]
  · intro k hk
    have hne : e k ≠ j := by
      intro heq
      have : k = i := e.injective (by simp [e, heq])
      exact hk this
    have hdom := hY_efx (e k) hne
    simpa [e] using hdom

/-- Definition 2.4: The set `𝔼𝔽𝕏(v, ι, i)` of allocations where agent `i` is EFX-satisfied. -/
def efxAllocSet (M : Set α) (v : Set α → ℝ) (i : ι) : Set (ι → Set α) :=
  {Z | GameTheory.IsAllocationOn M Z ∧ IsEFXSatisfied v Z i}

/-- The set `𝔼𝔽𝕏_+(v, ι, i)` of allocations where agent `i` is `EFX_+`-satisfied. -/
def efxPlusAllocSet (M : Set α) (v : Set α → ℝ) (i : ι) : Set (ι → Set α) :=
  {Z | GameTheory.IsAllocationOn M Z ∧ IsEFXPlusSatisfied v Z i}

lemma efxAllocSet_nonempty {M : Set α} (v : Set α → ℝ) (i : ι) :
    (efxAllocSet M v i).Nonempty := by
  classical
  let Z : ι → Set α := fun k ↦ if k = i then M else ∅
  have hZ : GameTheory.IsAllocationOn M Z := by
    rw [GameTheory.isAllocationOn_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro k; by_cases hk : k = i <;> simp [Z, hk]
    · ext x; simp only [Set.mem_iUnion, Z]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨i, by simp [hx]⟩⟩
      split_ifs at hk
      · exact hk
      · exact hk.elim
    · intro j k hjk
      dsimp only [Function.onFun, Z]
      by_cases hj : j = i <;> by_cases hk : k = i
      · exact (hjk (hj.trans hk.symm)).elim
      · simp [hj, hk]
      · simp [hj, hk]
      · simp [hj, hk]
  refine ⟨Z, hZ, ?_⟩
  intro k hki g hg
  simp [Z, hki] at hg

lemma efxPlusAllocSet_nonempty {M : Set α} (v : Set α → ℝ) (i : ι) :
    (efxPlusAllocSet M v i).Nonempty := by
  rcases efxAllocSet_nonempty (M := M) v i with ⟨Z, hZ, hEFX⟩
  exact ⟨Z, hZ, fun k hk ↦ (hEFX k hk).toPlus⟩

/-- Definition 2.4: Minimum EFX share `MXS(v, n)` for agent `i`. -/
noncomputable def mxsVal (M : Set α) (n : ℕ) (v : Set α → ℝ) (i : Fin n) : ℝ :=
  sInf ((fun Z : Fin n → Set α ↦ v (Z i)) '' efxAllocSet M v i)

lemma mxsVal_le_of_efx {M : Set α} (hM : M.Finite) {n : ℕ} {v : Set α → ℝ} {i : Fin n}
    {Z : Fin n → Set α} (hZ : GameTheory.IsAllocationOn M Z) (hefx : IsEFXSatisfied v Z i) :
    mxsVal M n v i ≤ v (Z i) := by
  have hfin : (efxAllocSet M v i).Finite := (allocs_finite hM).subset fun W hW ↦ hW.1
  exact csInf_le (hfin.image _).bddBelow ⟨Z, ⟨hZ, hefx⟩, rfl⟩

/-- Minimum `EFX_+` share `MXS_+(v, n)` for agent `i`. -/
noncomputable def mxsPlusVal (M : Set α) (n : ℕ) (v : Set α → ℝ) (i : Fin n) : ℝ :=
  sInf ((fun Z : Fin n → Set α ↦ v (Z i)) '' efxPlusAllocSet M v i)

/-- Definition 2.4: Allocation `A` is an MXS allocation. -/
def IsMXS (M : Set α) (n : ℕ) (v : Fin n → Set α → ℝ) (A : Fin n → Set α) : Prop :=
  ∀ i, mxsVal M n (v i) i ≤ v i (A i)

/-- Allocation `A` is an `MXS_+` allocation. -/
def IsMXSPlus (M : Set α) (n : ℕ) (v : Fin n → Set α → ℝ) (A : Fin n → Set α) : Prop :=
  ∀ i, mxsPlusVal M n (v i) i ≤ v i (A i)

/-- Theorem 2.1 (`EEFX_+ ⇒ MXS_+`, Caragiannis et al. 2022 Theorem 1):
Every `EEFX_+` allocation is an `MXS_+` allocation. -/
theorem isEEFXPlus_imp_isMXSPlus {M : Set α} (hM : M.Finite) {n : ℕ}
    {v : Fin n → Set α → ℝ} {A : Fin n → Set α} (h : IsEEFXPlus M v A) :
    IsMXSPlus M n v A := by
  intro i
  rcases h i with ⟨Y, hY, hYi, hEFX⟩
  have hfin : (efxPlusAllocSet M (v i) i).Finite :=
    (allocs_finite hM).subset fun Z hZ ↦ hZ.1
  have hbdd : BddBelow ((fun Z : Fin n → Set α ↦ v i (Z i)) '' efxPlusAllocSet M (v i) i) :=
    (hfin.image _).bddBelow
  rw [mxsPlusVal, ← hYi]
  exact csInf_le hbdd ⟨Y, ⟨hY, hEFX⟩, rfl⟩

/-- Observation 2.2 (`obs:eefx-mxs`, `EEFX ⇒ MXS`): Every EEFX allocation is an MXS allocation. -/
theorem isEEFX_imp_isMXS {M : Set α} (hM : M.Finite) {n : ℕ}
    {v : Fin n → Set α → ℝ} {A : Fin n → Set α} (h : IsEEFX M v A) :
    IsMXS M n v A := by
  intro i
  rcases h i with ⟨Y, hY, hYi, hEFX⟩
  have hfin : (efxAllocSet M (v i) i).Finite :=
    (allocs_finite hM).subset fun Z hZ ↦ hZ.1
  have hbdd : BddBelow ((fun Z : Fin n → Set α ↦ v i (Z i)) '' efxAllocSet M (v i) i) :=
    (hfin.image _).bddBelow
  rw [mxsVal, ← hYi]
  exact csInf_le hbdd ⟨Y, ⟨hY, hEFX⟩, rfl⟩

end EnvyCriteria

/-! ### MMS-EFX Partitions and IMMX Allocations (Definitions 3.1 & 3.2) -/

section IMMXDefs

variable {α : Type*}

/-- Definition 3.1: `MMS^(ε)-EFX` partition for agent with valuation `v` into `n` bundles. -/
def IsMMSEFXPartition (M : Set α) (n : ℕ) [NeZero n] (v : Set α → ℝ) (ε : ℝ)
    (P : Fin n → Set α) : Prop :=
  GameTheory.IsAllocationOn M P ∧
    (∀ j, (1 - ε) * mmsVal M n v ≤ v (P j)) ∧
    (∀ j, IsEFXSatisfied v P j)

lemma isMMSEFXPartition_iff {M : Set α} {n : ℕ} [NeZero n] {v : Set α → ℝ} {ε : ℝ}
    {P : Fin n → Set α} :
    IsMMSEFXPartition M n v ε P ↔
      GameTheory.IsAllocationOn M P ∧
        (∀ j, (1 - ε) * mmsVal M n v ≤ v (P j)) ∧
        (∀ j, IsEFXSatisfied v P j) := Iff.rfl

/-- Definition 3.2: `(1 - ε)-IMMX` allocation — every agent either receives at least
`(1 - ε) * MMS_i` or is EFX-satisfied. -/
def IsEpsIMMX (M : Set α) (n : ℕ) [NeZero n] (v : Fin n → Set α → ℝ) (ε : ℝ)
    (A : Fin n → Set α) : Prop :=
  ∀ i, (1 - ε) * mmsVal M n (v i) ≤ v i (A i) ∨ IsEFXSatisfied (v i) A i

lemma isEpsIMMX_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ} {ε : ℝ}
    {A : Fin n → Set α} :
    IsEpsIMMX M n v ε A ↔
      ∀ i, (1 - ε) * mmsVal M n (v i) ≤ v i (A i) ∨ IsEFXSatisfied (v i) A i := Iff.rfl

/-- Definition 3.2 (`ε = 0`): An `IMMX` allocation — every agent either receives at least
her exact MMS or is EFX-satisfied. -/
def IsIMMX (M : Set α) (n : ℕ) [NeZero n] (v : Fin n → Set α → ℝ)
    (A : Fin n → Set α) : Prop :=
  ∀ i, mmsVal M n (v i) ≤ v i (A i) ∨ IsEFXSatisfied (v i) A i

lemma isIMMX_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ}
    {A : Fin n → Set α} :
    IsIMMX M n v A ↔
      ∀ i, mmsVal M n (v i) ≤ v i (A i) ∨ IsEFXSatisfied (v i) A i := Iff.rfl

lemma isEpsIMMX_zero_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ}
    {A : Fin n → Set α} :
    IsEpsIMMX M n v 0 A ↔ IsIMMX M n v A := by
  simp only [IsEpsIMMX, IsIMMX, sub_zero, one_mul]

/-- Multiplicative `c`-MMS allocation: every agent receives at least `c * MMS_i`. -/
def IsAlphaMMS (M : Set α) {n : ℕ} [NeZero n] (v : Fin n → Set α → ℝ)
    (A : Fin n → Set α) (c : ℝ) : Prop :=
  ∀ i, c * mmsVal M n (v i) ≤ v i (A i)

lemma isAlphaMMS_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ}
    {A : Fin n → Set α} {c : ℝ} :
    IsAlphaMMS M v A c ↔ ∀ i, c * mmsVal M n (v i) ≤ v i (A i) := Iff.rfl

/-- Multiplicative `c`-IMMX allocation: every agent receives at least `c * MMS_i` or is
EFX-satisfied. -/
def IsAlphaIMMX (M : Set α) (n : ℕ) [NeZero n] (v : Fin n → Set α → ℝ)
    (A : Fin n → Set α) (c : ℝ) : Prop :=
  ∀ i, c * mmsVal M n (v i) ≤ v i (A i) ∨ IsEFXSatisfied (v i) A i

lemma isAlphaIMMX_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ}
    {A : Fin n → Set α} {c : ℝ} :
    IsAlphaIMMX M n v A c ↔
      ∀ i, c * mmsVal M n (v i) ≤ v i (A i) ∨ IsEFXSatisfied (v i) A i := Iff.rfl

end IMMXDefs

/-! ### Randomized Allocations and Ex-Ante Fairness -/

section RandomizedAllocations

variable {α : Type*}

/-- A finitely supported randomized allocation (lottery) over `supportSize` deterministic
allocations of `M` among `n` agents. -/
structure RandomizedAllocation (M : Set α) (n : ℕ) where
  /-- Number of allocations in the support list. -/
  supportSize : ℕ
  /-- The deterministic allocations in the support. -/
  alloc : Fin supportSize → (Fin n → Set α)
  /-- Probability weights on the support. -/
  prob : Fin supportSize → ℝ
  /-- All probability weights are nonnegative. -/
  prob_nonneg : ∀ t, 0 ≤ prob t
  /-- Probability weights sum to `1`. -/
  prob_sum_one : ∑ t, prob t = 1
  /-- Every entry in the support is a valid allocation of `M`. -/
  isAlloc : ∀ t, GameTheory.IsAllocationOn M (alloc t)

/-- Expected value of bundle slot `j` under randomized allocation `μ` according to `v`. -/
noncomputable def expectedVal {M : Set α} {n : ℕ} (μ : RandomizedAllocation M n)
    (v : Set α → ℝ) (j : Fin n) : ℝ :=
  ∑ t, μ.prob t * v (μ.alloc t j)

lemma expectedVal_def {M : Set α} {n : ℕ} (μ : RandomizedAllocation M n)
    (v : Set α → ℝ) (j : Fin n) :
    expectedVal μ v j = ∑ t, μ.prob t * v (μ.alloc t j) := by
  rw [expectedVal]

/-- A randomized allocation is ex-ante proportional if every agent's expected value is at least
her proportional share. -/
def IsExAnteProp {M : Set α} {n : ℕ} (μ : RandomizedAllocation M n)
    (v : Fin n → Set α → ℝ) : Prop :=
  ∀ i, propShare M n (v i) ≤ expectedVal μ (v i) i

lemma isExAnteProp_iff {M : Set α} {n : ℕ} {μ : RandomizedAllocation M n}
    {v : Fin n → Set α → ℝ} :
    IsExAnteProp μ v ↔ ∀ i, propShare M n (v i) ≤ expectedVal μ (v i) i := Iff.rfl

/-- A randomized allocation is ex-ante `α`-proportional. -/
def IsExAnteAlphaProp {M : Set α} {n : ℕ} (μ : RandomizedAllocation M n)
    (v : Fin n → Set α → ℝ) (c : ℝ) : Prop :=
  ∀ i, c * propShare M n (v i) ≤ expectedVal μ (v i) i

lemma isExAnteAlphaProp_iff {M : Set α} {n : ℕ} {μ : RandomizedAllocation M n}
    {v : Fin n → Set α → ℝ} {c : ℝ} :
    IsExAnteAlphaProp μ v c ↔ ∀ i, c * propShare M n (v i) ≤ expectedVal μ (v i) i := Iff.rfl

/-- A randomized allocation is ex-ante envy-free if no agent prefers another agent's expected
bundle value to her own. -/
def IsExAnteEF {M : Set α} {n : ℕ} (μ : RandomizedAllocation M n)
    (v : Fin n → Set α → ℝ) : Prop :=
  ∀ i j, expectedVal μ (v i) j ≤ expectedVal μ (v i) i

lemma isExAnteEF_iff {M : Set α} {n : ℕ} {μ : RandomizedAllocation M n}
    {v : Fin n → Set α → ℝ} :
    IsExAnteEF μ v ↔ ∀ i j, expectedVal μ (v i) j ≤ expectedVal μ (v i) i := Iff.rfl

/-- For additive valuations, ex-ante envy-freeness implies ex-ante proportionality. -/
theorem isExAnteEF_imp_isExAnteProp {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {μ : RandomizedAllocation M n} {v : Fin n → Set α → ℝ}
    (hv : ∀ i, GameTheory.IsAdditiveOn M (v i)) (hef : IsExAnteEF μ v) :
    IsExAnteProp μ v := by
  intro i
  rw [propShare]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn_pos]
  have hsum : ∑ j : Fin n, expectedVal μ (v i) j = v i M := by
    simp only [expectedVal]
    rw [Finset.sum_comm]
    have hterm : ∀ t : Fin μ.supportSize,
        ∑ j : Fin n, μ.prob t * v i (μ.alloc t j) = μ.prob t * v i M := by
      intro t
      rw [← Finset.mul_sum, ← (hv i).sum_of_isAllocationOn (μ.isAlloc t) hM]
    simp_rw [hterm]
    rw [← Finset.sum_mul, μ.prob_sum_one, one_mul]
  have hle : ∑ j : Fin n, expectedVal μ (v i) j ≤ ∑ _j : Fin n, expectedVal μ (v i) i :=
    Finset.sum_le_sum fun j _ ↦ hef i j
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hle
  exact hle

/-- Construct a uniform randomized allocation over a nonempty finite family of allocations. -/
noncomputable def uniformLottery {M : Set α} {n k : ℕ} [NeZero k]
    (allocs' : Fin k → (Fin n → Set α))
    (hallocs : ∀ t, GameTheory.IsAllocationOn M (allocs' t)) :
    RandomizedAllocation M n where
  supportSize := k
  alloc := allocs'
  prob := fun _ ↦ (1 : ℝ) / (k : ℝ)
  prob_nonneg := fun _ ↦ by positivity
  prob_sum_one := by
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk]
  isAlloc := hallocs

/-- Construct a deterministic (support size 1) randomized allocation. -/
noncomputable def detLottery {M : Set α} {n : ℕ}
    (A : Fin n → Set α) (hA : GameTheory.IsAllocationOn M A) :
    RandomizedAllocation M n :=
  uniformLottery (k := 1) (fun _ ↦ A) (fun _ ↦ hA)

@[simp]
lemma uniformLottery_supportSize {M : Set α} {n k : ℕ} [NeZero k]
    (allocs' : Fin k → (Fin n → Set α))
    (hallocs : ∀ t, GameTheory.IsAllocationOn M (allocs' t)) :
    (uniformLottery allocs' hallocs).supportSize = k := by
  simp [uniformLottery]

lemma uniformLottery_expectedVal {M : Set α} {n k : ℕ} [NeZero k]
    (allocs' : Fin k → (Fin n → Set α))
    (hallocs : ∀ t, GameTheory.IsAllocationOn M (allocs' t))
    (v : Set α → ℝ) (j : Fin n) :
    expectedVal (uniformLottery allocs' hallocs) v j =
      (∑ t : Fin k, v (allocs' t j)) / (k : ℝ) := by
  rw [expectedVal_def]
  simp only [uniformLottery]
  rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
  rfl

lemma uniformLottery_forall_alloc {M : Set α} {n k : ℕ} [NeZero k]
    (allocs' : Fin k → (Fin n → Set α))
    (hallocs : ∀ t, GameTheory.IsAllocationOn M (allocs' t))
    (P : (Fin n → Set α) → Prop) :
    (∀ t, P ((uniformLottery allocs' hallocs).alloc t)) ↔ ∀ t : Fin k, P (allocs' t) := by
  simp [uniformLottery]

lemma detLottery_expectedVal {M : Set α} {n : ℕ}
    (A : Fin n → Set α) (hA : GameTheory.IsAllocationOn M A)
    (v : Set α → ℝ) (j : Fin n) :
    expectedVal (detLottery A hA) v j = v (A j) := by
  simp [detLottery, uniformLottery_expectedVal]

lemma detLottery_forall_alloc {M : Set α} {n : ℕ}
    (A : Fin n → Set α) (hA : GameTheory.IsAllocationOn M A)
    (P : (Fin n → Set α) → Prop) :
    (∀ t, P ((detLottery A hA).alloc t)) ↔ P A := by
  simp [detLottery, uniformLottery_forall_alloc]

end RandomizedAllocations

/-! ### Residual Maximin Share (RMMS, Appendix F / Definition F.1) -/

section RMMSDefs

variable {α : Type*}

/-- Definition F.1 (`def:RMMS`, Feige–Norkin 2025):
A threshold `t` is residual self-feasible for `(M, n, v)` if for every `0 ≤ k < n` and every
`k` disjoint bundles `B_1, ..., B_k ⊆ M` each with `v(B_r) < t`, the remaining set
`M \ ⋃ r, B_r` admits an `(n - k)`-partition where every part has value `≥ t`. -/
def IsResidualSelfFeasible (M : Set α) (n : ℕ) (v : Set α → ℝ) (t : ℝ) : Prop :=
  ∀ (k : ℕ), k < n →
    ∀ (B : Fin k → Set α),
      (∀ r, B r ⊆ M) →
      Pairwise (Function.onFun Disjoint B) →
      (∀ r, v (B r) < t) →
      ∃ Q : Fin (n - k) → Set α,
        GameTheory.IsAllocationOn (M \ ⋃ r, B r) Q ∧
        ∀ s, t ≤ v (Q s)

lemma isResidualSelfFeasible_iff {M : Set α} {n : ℕ} {v : Set α → ℝ} {t : ℝ} :
    IsResidualSelfFeasible M n v t ↔
      ∀ (k : ℕ), k < n →
        ∀ (B : Fin k → Set α),
          (∀ r, B r ⊆ M) →
          Pairwise (Function.onFun Disjoint B) →
          (∀ r, v (B r) < t) →
          ∃ Q : Fin (n - k) → Set α,
            GameTheory.IsAllocationOn (M \ ⋃ r, B r) Q ∧
            ∀ s, t ≤ v (Q s) := Iff.rfl

lemma isResidualSelfFeasible_mono {M : Set α} {n : ℕ} {v : Set α → ℝ} {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) (h : IsResidualSelfFeasible M n v t₂) :
    IsResidualSelfFeasible M n v t₁ := by
  intro k hk B hBM hBdisj hBlt
  obtain ⟨Q, hQ, hQt⟩ := h k hk B hBM hBdisj fun r ↦ (hBlt r).trans_le hle
  exact ⟨Q, hQ, fun s ↦ hle.trans (hQt s)⟩

lemma isResidualSelfFeasible_zero {M : Set α} (hM : M.Finite) {n : ℕ}
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) :
    IsResidualSelfFeasible M n v 0 := by
  intro k hk B _ _ _
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hk⟩⟩
  obtain ⟨Q, hQ⟩ := allocs_nonempty (ι := Fin (n - k)) (M \ ⋃ r, B r)
  have hQ' : GameTheory.IsAllocationOn (M \ ⋃ r, B r) Q := mem_allocs_iff.mp hQ
  refine ⟨Q, hQ', fun s ↦ ?_⟩
  have hsub : Q s ⊆ M := (hQ'.subset s).trans Set.sdiff_subset
  exact hv.nonneg_of_isNonnegOn hnn hsub (hM.subset hsub)

lemma isResidualSelfFeasible_le_mmsVal {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} {t : ℝ} (ht : IsResidualSelfFeasible M n v t) :
    t ≤ mmsVal M n v := by
  have h0 := ht 0 (NeZero.pos n) Fin.elim0 (fun r ↦ r.elim0) (fun r ↦ r.elim0) (fun r ↦ r.elim0)
  obtain ⟨Q, hQ, hQt⟩ := h0
  have hQ' : GameTheory.IsAllocationOn M (fun s : Fin n ↦ Q (s.cast (Nat.sub_zero n).symm)) := by
    have hdiff : M \ ⋃ r : Fin 0, Fin.elim0 r = M := by simp
    rw [hdiff] at hQ
    let e : Fin n ≃ Fin (n - 0) := finCongr (Nat.sub_zero n).symm
    have hcomp : (fun s : Fin n ↦ Q (s.cast (Nat.sub_zero n).symm)) = Q ∘ e := rfl
    rw [hcomp, GameTheory.isAllocationOn_iff]
    refine ⟨fun s ↦ hQ.subset (e s), ?_, fun a b hab ↦ hQ.disjoint (e.injective.ne hab)⟩
    ext x; simp only [Set.mem_iUnion, Function.comp_apply]
    constructor
    · rintro ⟨s, hs⟩; exact hQ.subset (e s) hs
    · intro hx; rw [← hQ.iUnion_eq] at hx
      rcases Set.mem_iUnion.mp hx with ⟨s, hs⟩
      exact ⟨e.symm s, by simpa using hs⟩
  have hbm : t ≤ GameTheory.bundleMin (fun s : Fin n ↦ Q (s.cast (Nat.sub_zero n).symm)) v := by
    rw [GameTheory.le_bundleMin_iff]; intro s; exact hQt _
  exact hbm.trans (bundleMin_le_mmsVal hM hQ')

/-- Definition F.1 (`def:RMMS`): The residual maximin share `RMMS(v, n)` for `n > 0` is the
supremum (attained maximum on finite `M`) of all residual self-feasible thresholds `t`. -/
noncomputable def rmmsVal (M : Set α) (n : ℕ) [NeZero n] (v : Set α → ℝ) : ℝ :=
  match n, ‹NeZero n› with
  | 0, h0 => absurd rfl h0.out
  | k + 1, _ => sSup {t : ℝ | IsResidualSelfFeasible M (k + 1) v t}

lemma rmmsVal_eq_sSup (M : Set α) (n : ℕ) [NeZero n] (v : Set α → ℝ) :
    rmmsVal M n v = sSup {t : ℝ | IsResidualSelfFeasible M n v t} := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl

/-- Definition F.1: An allocation is an `RMMS` allocation if every agent receives at least her
residual maximin share. -/
def IsRMMS (M : Set α) {n : ℕ} [NeZero n] (v : Fin n → Set α → ℝ) (A : Fin n → Set α) : Prop :=
  ∀ i, rmmsVal M n (v i) ≤ v i (A i)

lemma isRMMS_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ} {A : Fin n → Set α} :
    IsRMMS M v A ↔ ∀ i, rmmsVal M n (v i) ≤ v i (A i) := Iff.rfl

/-- Definition F.1: An allocation is an `α-RMMS` allocation if every agent receives at least
`α * RMMS_i`. -/
def IsAlphaRMMS (M : Set α) {n : ℕ} [NeZero n] (v : Fin n → Set α → ℝ)
    (A : Fin n → Set α) (c : ℝ) : Prop :=
  ∀ i, c * rmmsVal M n (v i) ≤ v i (A i)

lemma isAlphaRMMS_iff {M : Set α} {n : ℕ} [NeZero n] {v : Fin n → Set α → ℝ}
    {A : Fin n → Set α} {c : ℝ} :
    IsAlphaRMMS M v A c ↔ ∀ i, c * rmmsVal M n (v i) ≤ v i (A i) := Iff.rfl

lemma le_rmmsVal_of_isResidualSelfFeasible {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} {t : ℝ} (ht : IsResidualSelfFeasible M n v t) :
    t ≤ rmmsVal M n v := by
  rw [rmmsVal_eq_sSup]
  exact le_csSup ⟨mmsVal M n v, fun _ hu ↦ isResidualSelfFeasible_le_mmsVal hM hu⟩ ht

lemma rmmsVal_nonneg {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) :
    0 ≤ rmmsVal M n v :=
  le_rmmsVal_of_isResidualSelfFeasible hM (isResidualSelfFeasible_zero hM hv hnn)

lemma rmmsVal_le_mmsVal {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) :
    rmmsVal M n v ≤ mmsVal M n v := by
  rw [rmmsVal_eq_sSup]
  exact csSup_le ⟨0, isResidualSelfFeasible_zero hM hv hnn⟩
    fun _ hu ↦ isResidualSelfFeasible_le_mmsVal hM hu

/-- On finite `M`, `rmmsVal M n v` (for `n > 0`) is attained: it is itself residual
self-feasible. -/
lemma isResidualSelfFeasible_rmmsVal {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) :
    IsResidualSelfFeasible M n v (rmmsVal M n v) := by
  set tStar := rmmsVal M n v
  set V : Set ℝ := v '' M.powerset
  have hVfin : V.Finite := hM.powerset.image v
  set Vlt : Set ℝ := {x ∈ V | x < tStar}
  have hVlt_fin : Vlt.Finite := hVfin.subset fun _ h ↦ h.1
  have hgap : ∃ t0 < tStar, ∀ x ∈ Vlt, x < t0 := by
    by_cases hne : Vlt.Nonempty
    · let Sfin : Finset ℝ := hVlt_fin.toFinset
      have hSne : Sfin.Nonempty := by
        rcases hne with ⟨x, hx⟩
        exact ⟨x, hVlt_fin.mem_toFinset.mpr hx⟩
      let m := Sfin.max' hSne
      have hm_mem : m ∈ Vlt := hVlt_fin.mem_toFinset.mp (Finset.max'_mem Sfin hSne)
      have hm_lt : m < tStar := hm_mem.2
      refine ⟨(m + tStar) / 2, by linarith, fun x hx ↦ ?_⟩
      have hxm : x ≤ m := Finset.le_max' Sfin x (hVlt_fin.mem_toFinset.mpr hx)
      linarith
    · refine ⟨tStar - 1, by linarith, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨t0, ht0_lt, ht0_above⟩ := hgap
  have hTne : {t : ℝ | IsResidualSelfFeasible M n v t}.Nonempty :=
    ⟨0, isResidualSelfFeasible_zero hM hv hnn⟩
  have ht0_lt_sup : t0 < sSup {t : ℝ | IsResidualSelfFeasible M n v t} := by
    rwa [← rmmsVal_eq_sSup]
  obtain ⟨t, ht_feas, ht0_lt_t⟩ := exists_lt_of_lt_csSup hTne ht0_lt_sup
  intro k hk B hBM hBdisj hBlt
  have hBlt_t : ∀ r, v (B r) < t := fun r ↦
    (ht0_above (v (B r)) ⟨⟨B r, hBM r, rfl⟩, hBlt r⟩).trans ht0_lt_t
  obtain ⟨Q, hQ, hQt⟩ := ht_feas k hk B hBM hBdisj hBlt_t
  refine ⟨Q, hQ, fun s ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub : Q s ⊆ M := (hQ.subset s).trans Set.sdiff_subset
  have hmem : v (Q s) ∈ Vlt := ⟨⟨Q s, hsub, rfl⟩, hlt⟩
  have hlt_t : v (Q s) < t := (ht0_above (v (Q s)) hmem).trans ht0_lt_t
  linarith [hQt s]

lemma rmmsVal_lt_of_not_isResidualSelfFeasible {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {c : ℝ} (hnot : ¬ IsResidualSelfFeasible M n v c) :
    rmmsVal M n v < c := by
  by_contra hge
  push Not at hge
  exact hnot (isResidualSelfFeasible_mono hge (isResidualSelfFeasible_rmmsVal hM n hv hnn))

/-- Shared 3-to-2 RMMS reduction (Lemma F.1 subdivider step):
for any residual self-feasible threshold `t` of `(M, 3, v)` and any 3-partition `(A, B, C)` of `M`,
if `max (v B) (v C) ≤ m` and `(1 - δ) * max (MMS_2(A ∪ B)) (MMS_2(A ∪ C)) ≤ m` (`δ ≤ 1`,
`0 ≤ δ * t`), then `(1 - δ) * t ≤ m`. -/
lemma residualSelfFeasible_le_of_repartition {M A B C : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    {δ t m : ℝ} (hδ1 : δ ≤ 1) (hδt : 0 ≤ δ * t)
    (ht : IsResidualSelfFeasible M 3 v t)
    (hmaxBC : max (v B) (v C) ≤ m)
    (hmaxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ m) :
    (1 - δ) * t ≤ m := by
  by_cases hC : t ≤ v C
  · have h1 : (1 - δ) * t ≤ t := by linarith
    exact h1.trans (hC.trans ((le_max_right (v B) (v C)).trans hmaxBC))
  · push Not at hC
    obtain ⟨hU, _, hdisjAC, hdisjBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
    have hCM : C ⊆ M := by simpa using hABC.subset 2
    obtain ⟨Q, hQ, hQt⟩ := ht 1 (by decide) (fun _ ↦ C) (fun _ ↦ hCM)
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (fun _ ↦ hC)
    have hdiff : M \ ⋃ _ : Fin 1, C = A ∪ B := by
      rw [Set.iUnion_const, ← hU]
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨(hA | hB) | hC', hnC⟩
        · exact Or.inl hA
        · exact Or.inr hB
        · exact (hnC hC').elim
      · rintro (hA | hB)
        · exact ⟨Or.inl (Or.inl hA), fun hC' ↦ Set.disjoint_left.mp hdisjAC hA hC'⟩
        · exact ⟨Or.inl (Or.inr hB), fun hC' ↦ Set.disjoint_left.mp hdisjBC hB hC'⟩
    rw [hdiff] at hQ
    have hbm : t ≤ GameTheory.bundleMin Q v := GameTheory.le_bundleMin_iff.mpr fun s ↦ hQt s
    have hABfin : (A ∪ B).Finite :=
      hM.subset (Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 1))
    have hmms_le : t ≤ max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) :=
      (hbm.trans (bundleMin_le_mmsVal hABfin hQ)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hmms_le (by linarith)).trans hmaxMMS

lemma rmmsVal_le_min_of_repartition {M A B C P1 P2 : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmaxBC : max (v B) (v C) ≤ min (v P1) (v P2))
    (hmaxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v P1) (v P2)) :
    (1 - δ) * rmmsVal M 3 v ≤ min (v P1) (v P2) :=
  residualSelfFeasible_le_of_repartition hM hABC hδ1
    (mul_nonneg hδ0 (rmmsVal_nonneg hM 3 hv hnn))
    (isResidualSelfFeasible_rmmsVal hM 3 hv hnn) hmaxBC hmaxMMS

end RMMSDefs

/-! ### Shared Finite-Weight Additive Valuation Helper -/

section FiniteWeightVal

/-- Additive valuation on `Fin m` induced by a real weight vector `w`. -/
noncomputable def finWeightVal {m : ℕ} (w : Fin m → ℝ) (S : Set (Fin m)) : ℝ :=
  open scoped Classical in
  ∑ g ∈ Finset.univ, if g ∈ S then w g else 0

lemma finWeightVal_eq_sum {m : ℕ} (w : Fin m → ℝ) (S : Set (Fin m)) :
    open scoped Classical in
    finWeightVal w S = ∑ g : Fin m, if g ∈ S then w g else 0 := by
  rfl

lemma finWeightVal_singleton {m : ℕ} (w : Fin m → ℝ) (g : Fin m) :
    finWeightVal w {g} = w g := by
  unfold finWeightVal
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma finWeightVal_empty {m : ℕ} (w : Fin m → ℝ) : finWeightVal w ∅ = 0 := by
  unfold finWeightVal
  simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]

lemma finWeightVal_isAdditive {m : ℕ} (w : Fin m → ℝ) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin m)) (finWeightVal w) := by
  rw [GameTheory.isAdditiveOn_iff]
  intro S _ hS
  simp_rw [finWeightVal_singleton]
  unfold finWeightVal
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]

lemma finWeightVal_isNonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 ≤ w g) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin m)) (finWeightVal w) := by
  rw [GameTheory.isNonnegOn_iff]
  intro g _
  rw [finWeightVal_singleton]
  exact hw g

end FiniteWeightVal

end Papers.arxiv_2602_14668
