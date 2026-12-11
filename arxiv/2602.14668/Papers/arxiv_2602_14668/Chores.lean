/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import PaperLib.Optimization.GameTheory.FairDivision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# IMMX Allocations for Three Agents with Chores (Appendix H)

Formalizes Appendix H (`sec:immx-chores`) of
*Near-Optimal Best-of-Both-Worlds Fairness for Few Agents* (arXiv:2602.14668v2):

- Definitions H.1–H.4: `mmsChoresVal`, `ChoresEFXDominates`, `IsChoresEFXSatisfied`,
  `IsChoresEFX`, `IsChoresEpsIMMX`, `IsChoresIMMX`, `IsChoresMMSEFXPartition`.
- Equation (2) (`propShare_le_mmsChoresVal`): `PROP(c, n) ≤ MMS(c, n)` for chores.
- Observation H.1 (`chores_min_implies_efx`): lowest-cost bundle implies EFX-satisfaction.
- Lemmas H.1 & H.2 (`lemma_chores_realloc`, `lemma_chores_invariants`) and
  Corollary H.1 (`corollary_chores_mms_efx`).
- Observations H.2 & H.3 (`obs_chores_dichotomy`, `obs_chores_B1`).
- Theorem H.1 (`theorem_chores_immx`) and Corollary H.2 (`corollary_chores_immx_approx`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

section ChoresDefs

variable {α ι : Type*}

/-- Definition H.1: Maximin share for chores `MMS(c, n) = min_{Z ∈ Γ_n} max_{j} c(Z_j)`. -/
noncomputable def mmsChoresVal (M : Set α) (n : ℕ) [NeZero n] (c : Set α → ℝ) : ℝ :=
  sInf ((fun Z : Fin n → Set α ↦ bundleMax Z c) '' allocs (Fin n) M)

lemma exists_chores_mms_partition {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    (c : Set α → ℝ) :
    ∃ Z : Fin n → Set α,
      GameTheory.IsAllocationOn M Z ∧ mmsChoresVal M n c = bundleMax Z c := by
  have hfin : ((fun Z : Fin n → Set α ↦ bundleMax Z c) '' allocs (Fin n) M).Finite :=
    (allocs_finite hM).image _
  have hne : ((fun Z : Fin n → Set α ↦ bundleMax Z c) '' allocs (Fin n) M).Nonempty :=
    (allocs_nonempty M).image _
  obtain ⟨Z, hZ, hEq⟩ := Set.Finite.exists_minimalFor' (s := allocs (Fin n) M)
    (f := fun Z : Fin n → Set α ↦ bundleMax Z c) hfin (allocs_nonempty M)
  refine ⟨Z, mem_allocs_iff.mp hZ,
    le_antisymm (csInf_le hfin.bddBelow ⟨Z, hZ, rfl⟩) ?_⟩
  refine le_csInf hne ?_
  rintro _ ⟨W, hW, rfl⟩
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge (hEq hW (le_of_lt hlt)) hlt

lemma mmsChoresVal_le_bundleMax {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {c : Set α → ℝ} {Z : Fin n → Set α} (hZ : GameTheory.IsAllocationOn M Z) :
    mmsChoresVal M n c ≤ bundleMax Z c :=
  csInf_le ((allocs_finite hM).image _).bddBelow ⟨Z, mem_allocs_iff.mpr hZ, rfl⟩

lemma mmsChoresVal_nonneg {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n] {c : Set α → ℝ}
    (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c) :
    0 ≤ mmsChoresVal M n c := by
  obtain ⟨Z, hZ, hEq⟩ := exists_chores_mms_partition hM n c
  rw [hEq]
  have j0 : Fin n := ⟨0, NeZero.pos n⟩
  exact (hc.nonneg_of_isNonnegOn hnn (hZ.subset j0) (hZ.finite hM j0)).trans (le_bundleMax Z c j0)

/-- Equation (2) (`eq:chores-prop-mms`): For chores, `PROP(c, n) ≤ MMS(c, n)`. -/
theorem propShare_le_mmsChoresVal {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    {c : Set α → ℝ} (hc : GameTheory.IsAdditiveOn M c) :
    propShare M n c ≤ mmsChoresVal M n c := by
  obtain ⟨Z, hZ, hEq⟩ := exists_chores_mms_partition hM n c
  rw [hEq, propShare_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn_pos]
  have hsum : c M = ∑ j : Fin n, c (Z j) := hc.sum_of_isAllocationOn hZ hM
  have hle : ∑ j : Fin n, c (Z j) ≤ ∑ _j : Fin n, bundleMax Z c :=
    Finset.sum_le_sum fun j _ ↦ le_bundleMax Z c j
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hsum]
    using hle

/-- Definition H.2 (`def:chores-efx`): Bundle `X` EFX-dominates `Y` for chores under cost `c`. -/
def ChoresEFXDominates (c : Set α → ℝ) (X Y : Set α) : Prop :=
  ∀ g ∈ X, c (X \ {g}) ≤ c Y

/-- Definition H.2: Agent `i` is EFX-satisfied by chore allocation `A` under cost `c`. -/
def IsChoresEFXSatisfied (c : Set α → ℝ) (A : ι → Set α) (i : ι) : Prop :=
  ∀ k, k ≠ i → ChoresEFXDominates c (A i) (A k)

/-- Definition H.2: Chore allocation `A` is EFX under cost profile `c`. -/
def IsChoresEFX (c : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i, IsChoresEFXSatisfied (c i) A i

/-- Observation H.1 (`obs:chores-min-implies-efx`): If agent `i` incurs the lowest cost among all
bundles, then agent `i` is EFX-satisfied for chores. -/
theorem chores_min_implies_efx {M : Set α} (hM : M.Finite) {c : Set α → ℝ}
    (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {A : ι → Set α} (hA : GameTheory.IsAllocationOn M A) {i : ι}
    (hmin : ∀ k, c (A i) ≤ c (A k)) :
    IsChoresEFXSatisfied c A i := by
  intro k _ g _
  exact (hc.mono_of_isNonnegOn hnn Set.sdiff_subset (hA.subset i) (hA.finite hM i)).trans (hmin k)

/-- Definition H.3: `(1 + ε)-IMMX` allocation for chores (`ε = 0` gives `IMMX` for chores). -/
def IsChoresEpsIMMX (M : Set α) (n : ℕ) [NeZero n] (c : Fin n → Set α → ℝ) (ε : ℝ)
    (A : Fin n → Set α) : Prop :=
  ∀ i, c i (A i) ≤ (1 + ε) * mmsChoresVal M n (c i) ∨ IsChoresEFXSatisfied (c i) A i

/-- Definition H.3: `IMMX` allocation for chores. -/
def IsChoresIMMX (M : Set α) (n : ℕ) [NeZero n] (c : Fin n → Set α → ℝ)
    (A : Fin n → Set α) : Prop :=
  ∀ i, c i (A i) ≤ mmsChoresVal M n (c i) ∨ IsChoresEFXSatisfied (c i) A i

/-- Definition H.4: `MMS-EFX` partition for chores. -/
def IsChoresMMSEFXPartition (M : Set α) (n : ℕ) [NeZero n] (c : Set α → ℝ)
    (P : Fin n → Set α) : Prop :=
  GameTheory.IsAllocationOn M P ∧
    (∀ j, c (P j) ≤ mmsChoresVal M n c) ∧
    (∀ j, IsChoresEFXSatisfied c P j)

end ChoresDefs

section ChoresReallocAndMain

variable {α : Type*}

/-- Lemma H.2 (`lem:chores-invariants`): Throughout `Chore-Realloc` (= `Realloc`), the maximum
bundle cost never increases and the minimum bundle cost never decreases. -/
theorem lemma_chores_invariants {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {c : Set α → ℝ} (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) {w : List α}
    (hwM : ∀ g ∈ w, g ∈ M) {s t : ℕ} (hst : s ≤ t) :
    bundleMax (reallocTrace c B w t) c ≤ bundleMax (reallocTrace c B w s) c ∧
      GameTheory.bundleMin (reallocTrace c B w s) c ≤
        GameTheory.bundleMin (reallocTrace c B w t) c :=
  ⟨reallocTrace_bundleMax_anti hM hc hnn hB hwM hst,
   reallocTrace_bundleMin_mono hM hc hnn hB hwM hst⟩

/-- Lemma H.1 (`lem:chores-realloc`): `Chore-Realloc` transforms any partition of chores into one
where every bundle EFX-dominates every other bundle for chores, without increasing the maximum cost
or decreasing the minimum cost. -/
theorem lemma_chores_realloc {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {c : Set α → ℝ} (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B) :
    let B' := realloc hM c B
    GameTheory.IsAllocationOn M B' ∧
      (∀ i k, ChoresEFXDominates c (B' i) (B' k)) ∧
      bundleMax B' c ≤ bundleMax B c ∧
      GameTheory.bundleMin B c ≤ GameTheory.bundleMin B' c :=
  ⟨realloc_isAllocationOn hM c hB,
   fun i k ↦ efxDominates_iff.mp (realloc_efxDominates hM hc hnn hB i k),
   realloc_bundleMax_le hM hc hnn hB,
   realloc_bundleMin_ge hM hc hnn hB⟩

/-- Corollary H.1 (`cor:chores-mms-efx`): Given any `MMS(c, n)` chore partition, `Chore-Realloc`
outputs an `MMS-EFX` partition for chores. -/
theorem corollary_chores_mms_efx {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {c : Set α → ℝ} (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {B : Fin n → Set α} (hB : GameTheory.IsAllocationOn M B)
    (hBmms : ∀ j, c (B j) ≤ mmsChoresVal M n c) :
    IsChoresMMSEFXPartition M n c (realloc hM c B) := by
  refine ⟨realloc_isAllocationOn hM c hB, ?_, ?_⟩
  · intro j
    have hmax : bundleMax B c ≤ mmsChoresVal M n c := bundleMax_le_iff.mpr hBmms
    exact (le_bundleMax _ c j).trans ((realloc_bundleMax_le hM hc hnn hB).trans hmax)
  · intro j k _
    exact efxDominates_iff.mp (realloc_efxDominates hM hc hnn hB j k)

/-- Observation H.2 (`obs:chores-dichotomy`): For any 3-partition `P` of `M` and two additive cost
functions `c₂, c₃`, either there exist distinct bundles `s₂ ≠ s₃` of cost at most proportional share
for `c₂, c₃` respectively, OR there is a unique common bundle `a` with `c_l(P a) ≤ PROP_l` and
`c_l(P s) > PROP_l` for both `s ≠ a` and `l ∈ {2, 3}`. -/
theorem obs_chores_dichotomy {M : Set α} (hM : M.Finite) {c₂ c₃ : Set α → ℝ}
    (hc₂ : GameTheory.IsAdditiveOn M c₂) (hc₃ : GameTheory.IsAdditiveOn M c₃)
    {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P) :
    (∃ s₂ s₃ : Fin 3, s₂ ≠ s₃ ∧ c₂ (P s₂) ≤ propShare M 3 c₂ ∧ c₃ (P s₃) ≤ propShare M 3 c₃) ∨
    (∃ a : Fin 3,
      c₂ (P a) ≤ propShare M 3 c₂ ∧ c₃ (P a) ≤ propShare M 3 c₃ ∧
      (∀ s : Fin 3, s ≠ a → propShare M 3 c₂ < c₂ (P s) ∧ propShare M 3 c₃ < c₃ (P s))) := by
  have hex : ∀ c : Set α → ℝ, GameTheory.IsAdditiveOn M c →
      ∃ s : Fin 3, c (P s) ≤ propShare M 3 c := by
    intro c hc
    by_contra hall
    push Not at hall
    have hsum : c M = c (P 0) + c (P 1) + c (P 2) := by
      simpa [Fin.sum_univ_three, add_assoc] using hc.sum_of_isAllocationOn hP hM
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    simp only [propShare_def] at h0 h1 h2
    linarith
  by_cases hcase1 : ∃ s₂ s₃ : Fin 3,
      s₂ ≠ s₃ ∧ c₂ (P s₂) ≤ propShare M 3 c₂ ∧ c₃ (P s₃) ≤ propShare M 3 c₃
  · exact Or.inl hcase1
  · right
    push Not at hcase1
    obtain ⟨a₂, ha₂⟩ := hex c₂ hc₂
    obtain ⟨a₃, ha₃⟩ := hex c₃ hc₃
    have haeq : a₂ = a₃ := by
      by_contra hne
      exact not_le_of_gt (hcase1 a₂ a₃ hne ha₂) ha₃
    subst haeq
    refine ⟨a₂, ha₂, ha₃, fun s hsa ↦ ⟨?_, ?_⟩⟩
    · by_contra hle
      push Not at hle
      exact not_le_of_gt (hcase1 s a₂ hsa hle) ha₃
    · exact hcase1 a₂ s hsa.symm ha₂

/-- Observation H.3 (`obs:chores-B1`): In Case II, taking `Z` to be the cheaper of `{B, C}` for
the subdivider and repartitioning `A ∪ Z` via `Chore-Realloc` (on any 2-partition with max ≤ `c₂ Z`,
in particular `{A, Z}` or an MMS 2-partition) yields `max(c₂ P₁, c₂ P₂) ≤ c₂ Z ≤ c₂ L`. -/
theorem obs_chores_B1 {M A B C : Set α} (hM : M.Finite) {c₂ : Set α → ℝ}
    (hc₂ : GameTheory.IsAdditiveOn M c₂) (hnn₂ : GameTheory.IsNonnegOn M c₂)
    (hP : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    (hA_lt_B : c₂ A < c₂ B) (hA_lt_C : c₂ A < c₂ C) :
    let Z := if c₂ B ≤ c₂ C then B else C
    let L := if c₂ B ≤ c₂ C then C else B
    have hAZfin : (A ∪ Z).Finite := by
      dsimp only [Z]; split_ifs
      · exact hM.subset (Set.union_subset (by simpa using hP.subset 0) (by simpa using hP.subset 1))
      · exact hM.subset (Set.union_subset (by simpa using hP.subset 0) (by simpa using hP.subset 2))
    let Q := realloc hAZfin c₂ (pairAlloc A Z)
    max (c₂ (Q 0)) (c₂ (Q 1)) ≤ c₂ Z ∧ c₂ Z = min (c₂ B) (c₂ C) ∧ c₂ Z ≤ c₂ L := by
  intro Z L hAZfin Q
  obtain ⟨_, hAB, hAC, _⟩ := isAllocationOn_tripleAlloc_iff.mp hP
  have hAZ_sub : A ∪ Z ⊆ M := by
    dsimp only [Z]; split_ifs
    · exact Set.union_subset (by simpa using hP.subset 0) (by simpa using hP.subset 1)
    · exact Set.union_subset (by simpa using hP.subset 0) (by simpa using hP.subset 2)
  have hAZ_disj : Disjoint A Z := by
    dsimp only [Z]; split_ifs
    · exact hAB
    · exact hAC
  have hAZ_alloc : GameTheory.IsAllocationOn (A ∪ Z) (pairAlloc A Z) :=
    isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hAZ_disj⟩
  have hA_le_Z : c₂ A ≤ c₂ Z := by
    dsimp only [Z]; split_ifs
    · exact le_of_lt hA_lt_B
    · exact le_of_lt hA_lt_C
  have hmax_init : bundleMax (pairAlloc A Z) c₂ ≤ c₂ Z := by
    rw [bundleMax_le_iff]
    intro i; fin_cases i
    · simpa using hA_le_Z
    · simp
  have hmax_Q : bundleMax Q c₂ ≤ c₂ Z :=
    (realloc_bundleMax_le hAZfin (hc₂.mono hAZ_sub)
      (GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn₂ g (hAZ_sub hg))
      hAZ_alloc).trans hmax_init
  refine ⟨max_le ((le_bundleMax Q c₂ 0).trans hmax_Q) ((le_bundleMax Q c₂ 1).trans hmax_Q),
    ?_, ?_⟩
  · dsimp only [Z]; split_ifs with hBC
    · exact (min_eq_left hBC).symm
    · exact (min_eq_right (le_of_not_ge hBC)).symm
  · dsimp only [Z, L]; split_ifs with hBC
    · exact hBC
    · exact le_of_not_ge hBC

/-- Core construction for Theorem H.1 & Corollary H.2: given ANY 3-partition `P` of `M` whose
bundles all cost the divider `d` at most `θ` (take `θ = mmsChoresVal` for Theorem H.1 or
`θ = (1 + ε) * mmsChoresVal` for Corollary H.2), constructs an allocation `X` where:
1. Divider `d` incurs cost `≤ θ`,
2. Chooser `ch` incurs cost `≤ PROP(c ch, 3)`,
3. Subdivider `s` either incurs cost `≤ PROP(c s, 3)` or is EFX-satisfied for chores. -/
theorem chores_three_agent_from_divider_partition {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ}
    (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    {θ : ℝ} {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    (hP_bound : ∀ j, c d (P j) ≤ θ) :
    ∃ X : Fin 3 → Set α, GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ θ ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) := by
  have hall_agents : ∀ r : Fin 3, r = d ∨ r = s ∨ r = ch := by
    intro r; fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases r <;> simp_all
  rcases obs_chores_dichotomy hM (hc s) (hc ch) hP with
    ⟨j_s, j_ch, hne_j, hs_prop, hch_prop⟩ | ⟨a, ha_s, ha_ch, hrest⟩
  · -- Case I: distinct low-cost bundles `j_s ≠ j_ch` exist in `P`.
    obtain ⟨j_d, hjd_s, hjd_ch⟩ : ∃ j_d : Fin 3, j_d ≠ j_s ∧ j_d ≠ j_ch := by
      fin_cases j_s <;> fin_cases j_ch <;>
        first
        | exact (hne_j rfl).elim
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    let X : Fin 3 → Set α := fun r ↦ if r = d then P j_d else if r = s then P j_s else P j_ch
    have hX_d : X d = P j_d := by simp [X]
    have hX_s : X s = P j_s := by simp [X, hds.symm]
    have hX_ch : X ch = P j_ch := by simp [X, hdch.symm, hsch.symm]
    have hX_alloc : GameTheory.IsAllocationOn M X := by
      let e : Fin 3 ≃ Fin 3 :=
        { toFun := fun r ↦ if r = d then j_d else if r = s then j_s else j_ch
          invFun := fun j ↦ if j = j_d then d else if j = j_s then s else ch
          left_inv := fun r ↦ by
            rcases hall_agents r with rfl | rfl | rfl
            · simp
            · simp [hds.symm, hjd_s.symm]
            · simp [hdch.symm, hsch.symm, hjd_ch.symm, hne_j.symm]
          right_inv := fun j ↦ by
            have hj_all : j = j_d ∨ j = j_s ∨ j = j_ch := by
              fin_cases j_d <;> fin_cases j_s <;> fin_cases j_ch <;> fin_cases j <;> simp_all
            rcases hj_all with rfl | rfl | rfl
            · simp
            · simp [hjd_s.symm, hds.symm]
            · simp [hjd_ch.symm, hne_j.symm, hdch.symm, hsch.symm] }
      have hcomp : X = P ∘ e := by
        funext r; dsimp only [X, e, Function.comp_apply, Equiv.coe_fn_mk]; split_ifs <;> rfl
      rw [hcomp]
      exact isAllocationOn_comp_equiv hP e
    refine ⟨X, hX_alloc, ?_, ?_, Or.inl ?_⟩
    · rw [hX_d]; exact hP_bound j_d
    · rw [hX_ch]; exact hch_prop
    · rw [hX_s]; exact hs_prop
  · -- Case II: unique common low-cost bundle `a`; pick `b, c_idx` as the other two slots.
    obtain ⟨b, c_idx, hab, hac, hbc⟩ : ∃ b c_idx : Fin 3, a ≠ b ∧ a ≠ c_idx ∧ b ≠ c_idx := by
      fin_cases a
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    let A := P a; let B := P b; let C := P c_idx
    have hP_triple : GameTheory.IsAllocationOn M (tripleAlloc A B C) := by
      let e : Fin 3 ≃ Fin 3 :=
        { toFun := fun i ↦ if i = 0 then a else if i = 1 then b else c_idx
          invFun := fun j ↦ if j = a then 0 else if j = b then 1 else 2
          left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
          right_inv := fun j ↦ by
            have hj_all : j = a ∨ j = b ∨ j = c_idx := by
              fin_cases a <;> fin_cases b <;> fin_cases c_idx <;> fin_cases j <;> simp_all
            rcases hj_all with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
      have hcomp : tripleAlloc A B C = P ∘ e := by
        funext i; fin_cases i <;> simp [e, A, B, C]
      rw [hcomp]
      exact isAllocationOn_comp_equiv hP e
    have hA_lt_B_s : c s A < c s B := lt_of_le_of_lt ha_s (hrest b hab.symm).1
    have hA_lt_C_s : c s A < c s C := lt_of_le_of_lt ha_s (hrest c_idx hac.symm).1
    let Z := if c s B ≤ c s C then B else C
    let L := if c s B ≤ c s C then C else B
    have hZ_eq : Z = P (if c s B ≤ c s C then b else c_idx) := by
      dsimp only [Z, B, C]; split_ifs <;> rfl
    have hL_eq : L = P (if c s B ≤ c s C then c_idx else b) := by
      dsimp only [L, B, C]; split_ifs <;> rfl
    have hAZ_sub : A ∪ Z ⊆ M := by
      dsimp only [Z]; split_ifs
      · exact Set.union_subset (by simpa using hP_triple.subset 0)
          (by simpa using hP_triple.subset 1)
      · exact Set.union_subset (by simpa using hP_triple.subset 0)
          (by simpa using hP_triple.subset 2)
    have hAZ_fin : (A ∪ Z).Finite := hM.subset hAZ_sub
    obtain ⟨hU_ABC, hAB_d, hAC_d, hBC_d⟩ := isAllocationOn_tripleAlloc_iff.mp hP_triple
    have hAZ_disj : Disjoint A Z := by
      dsimp only [Z]; split_ifs
      · exact hAB_d
      · exact hAC_d
    have hAZ_L_union : (A ∪ Z) ∪ L = M := by
      dsimp only [Z, L]; split_ifs
      · exact hU_ABC
      · rw [← hU_ABC]; ext x; simp only [Set.mem_union]; tauto
    have hAZ_L_disj : Disjoint (A ∪ Z) L := by
      dsimp only [Z, L]; split_ifs
      · exact Disjoint.union_left hAC_d hBC_d
      · exact Disjoint.union_left hAB_d hBC_d.symm
    let Q := realloc hAZ_fin (c s) (pairAlloc A Z)
    have hQ_alloc : GameTheory.IsAllocationOn (A ∪ Z) Q :=
      realloc_isAllocationOn hAZ_fin (c s) (isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hAZ_disj⟩)
    have hB1 := obs_chores_B1 hM (hc s) (hnn s) hP_triple hA_lt_B_s hA_lt_C_s
    have hQ_max_le_L : max (c s (Q 0)) (c s (Q 1)) ≤ c s L :=
      hB1.1.trans hB1.2.2
    have hQ_efx : ∀ i k : Fin 2, ChoresEFXDominates (c s) (Q i) (Q k) :=
      fun i k ↦ efxDominates_iff.mp (realloc_efxDominates hAZ_fin ((hc s).mono hAZ_sub)
        (GameTheory.isNonnegOn_iff.mpr fun g hg ↦
          GameTheory.isNonnegOn_iff.mp (hnn s) g (hAZ_sub hg))
        (isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hAZ_disj⟩) i k)
    -- Chooser picks the cheaper of `Q 0` and `Q 1`; subdivider gets the other; divider gets `L`.
    let q_ch : Fin 2 := if c ch (Q 0) ≤ c ch (Q 1) then 0 else 1
    let q_s : Fin 2 := if c ch (Q 0) ≤ c ch (Q 1) then 1 else 0
    have hq_ne : q_ch ≠ q_s := by dsimp only [q_ch, q_s]; split_ifs <;> decide
    let X : Fin 3 → Set α := fun r ↦ if r = d then L else if r = ch then Q q_ch else Q q_s
    have hX_d : X d = L := by simp [X]
    have hX_ch : X ch = Q q_ch := by simp [X, hdch.symm]
    have hX_s : X s = Q q_s := by simp [X, hds.symm, hsch]
    have hX_alloc : GameTheory.IsAllocationOn M X := by
      have hQ_pair : GameTheory.IsAllocationOn (A ∪ Z) (pairAlloc (Q q_ch) (Q q_s)) := by
        let e2 : Fin 2 ≃ Fin 2 :=
          if c ch (Q 0) ≤ c ch (Q 1) then Equiv.refl _ else Equiv.swap 0 1
        have hcomp : pairAlloc (Q q_ch) (Q q_s) = Q ∘ e2 := by
          funext i; fin_cases i <;> dsimp only [q_ch, q_s, e2] <;> split_ifs <;> simp
        rw [hcomp]
        exact isAllocationOn_comp_equiv hQ_alloc e2
      obtain ⟨hQU, hQD⟩ := isAllocationOn_pairAlloc_iff.mp hQ_pair
      have h3 : GameTheory.IsAllocationOn M (tripleAlloc L (Q q_ch) (Q q_s)) := by
        rw [isAllocationOn_tripleAlloc_iff]
        refine ⟨?_,
          (hAZ_L_disj.symm.mono_right (hQU ▸ Set.subset_union_left)),
          (hAZ_L_disj.symm.mono_right (hQU ▸ Set.subset_union_right)),
          hQD⟩
        rw [← hAZ_L_union, ← hQU]
        ext x; simp only [Set.mem_union]; tauto
      let e3 : Fin 3 ≃ Fin 3 :=
        { toFun := fun r ↦ if r = d then 0 else if r = ch then 1 else 2
          invFun := fun i ↦ if i = 0 then d else if i = 1 then ch else s
          left_inv := fun r ↦ by
            rcases hall_agents r with rfl | rfl | rfl <;> simp [hds.symm, hdch.symm, hsch]
          right_inv := fun i ↦ by fin_cases i <;> simp [hds.symm, hdch.symm, hsch] }
      have hcomp : X = tripleAlloc L (Q q_ch) (Q q_s) ∘ e3 := by
        funext r
        rcases hall_agents r with rfl | rfl | rfl <;> simp [X, e3, hds.symm, hdch.symm, hsch]
      rw [hcomp]
      exact isAllocationOn_comp_equiv h3 e3
    refine ⟨X, hX_alloc, ?_, ?_, Or.inr ?_⟩
    · -- Divider gets `L`, which is a bundle of `P`.
      rw [hX_d, hL_eq]
      exact hP_bound _
    · -- Chooser gets `min(c ch (Q 0), c ch (Q 1)) < PROP(c ch, 3)`.
      rw [hX_ch]
      have hch_min : c ch (Q q_ch) ≤ (c ch (Q 0) + c ch (Q 1)) / 2 := by
        dsimp only [q_ch]; split_ifs with h01 <;> linarith
      have hQ_sum : c ch (A ∪ Z) = c ch (Q 0) + c ch (Q 1) := by
        have hs := ((hc ch).mono hAZ_sub).sum_of_isAllocationOn hQ_alloc hAZ_fin
        simpa [Fin.sum_univ_two] using hs
      have hM_sum : c ch M = c ch (A ∪ Z) + c ch L := by
        have := (hc ch).union hAZ_sub (hAZ_L_union ▸ Set.subset_union_right) hAZ_fin
          (hM.subset (hAZ_L_union ▸ Set.subset_union_right)) hAZ_L_disj
        rwa [hAZ_L_union] at this
      have hL_gt : propShare M 3 (c ch) < c ch L := by
        rw [hL_eq]; split_ifs
        · exact (hrest c_idx hac.symm).2
        · exact (hrest b hab.symm).2
      simp only [propShare_def] at hL_gt ⊢
      linarith
    · -- Subdivider gets `Q q_s` and is EFX-satisfied against both `Q q_ch` and `L`.
      intro k hks g hg
      rw [hX_s] at hg ⊢
      rcases hall_agents k with rfl | rfl | rfl
      · rw [hX_d]
        have hmono : c s (Q q_s \ {g}) ≤ c s (Q q_s) :=
          (hc s).mono_of_isNonnegOn (hnn s) Set.sdiff_subset (hX_s ▸ hX_alloc.subset s)
            (hX_s ▸ hX_alloc.finite hM s)
        have hle_max : c s (Q q_s) ≤ max (c s (Q 0)) (c s (Q 1)) := by
          dsimp only [q_s]; split_ifs
          · exact le_max_right _ _
          · exact le_max_left _ _
        exact hmono.trans (hle_max.trans hQ_max_le_L)
      · exact (hks rfl).elim
      · rw [hX_ch]
        exact hQ_efx q_s q_ch g hg

/-- Theorem H.1 (`thm:chores-immx`): For three agents with additive cost functions and any role
assignment `(d, s, ch)`, there exists an allocation where the divider incurs at most her MMS,
the chooser incurs at most her proportional share (hence at most her MMS), and the subdivider
either incurs at most her proportional share or is EFX-satisfied. In particular, it is IMMX. -/
theorem theorem_chores_immx {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ}
    (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch) :
    ∃ X : Fin 3 → Set α, GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ mmsChoresVal M 3 (c d) ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) ∧
      IsChoresIMMX M 3 c X := by
  obtain ⟨P, hP, hPmms⟩ := exists_chores_mms_partition hM 3 (c d)
  have hPbound : ∀ j, c d (P j) ≤ mmsChoresVal M 3 (c d) := fun j ↦
    hPmms ▸ le_bundleMax P (c d) j
  obtain ⟨X, hX, hd_ok, hch_ok, hs_ok⟩ :=
    chores_three_agent_from_divider_partition hM hc hnn hds hdch hsch hP hPbound
  refine ⟨X, hX, hd_ok, hch_ok, hs_ok, ?_⟩
  intro i
  have hall : i = d ∨ i = s ∨ i = ch := by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases i <;> simp_all
  rcases hall with rfl | rfl | rfl
  · exact Or.inl hd_ok
  · rcases hs_ok with hs_prop | hs_efx
    · exact Or.inl (hs_prop.trans (propShare_le_mmsChoresVal hM 3 (hc i)))
    · exact Or.inr hs_efx
  · exact Or.inl (hch_ok.trans (propShare_le_mmsChoresVal hM 3 (hc i)))

/-- Corollary H.2 (`cor:chores-immx-fptas`, parameterized by any `(1 + ε)`-MMS chore partition for
the divider): outputs a `(1 + ε)-IMMX` allocation in polynomial time given the divider's
`(1 + ε)`-MMS partition. -/
theorem corollary_chores_immx_approx {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ}
    (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    {ε : ℝ} (hε : 0 ≤ ε)
    {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    (hP_approx : ∀ j, c d (P j) ≤ (1 + ε) * mmsChoresVal M 3 (c d)) :
    ∃ X : Fin 3 → Set α, GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ (1 + ε) * mmsChoresVal M 3 (c d) ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) ∧
      IsChoresEpsIMMX M 3 c ε X := by
  obtain ⟨X, hX, hd_ok, hch_ok, hs_ok⟩ :=
    chores_three_agent_from_divider_partition hM hc hnn hds hdch hsch hP hP_approx
  refine ⟨X, hX, hd_ok, hch_ok, hs_ok, ?_⟩
  intro i
  have hmms_le : mmsChoresVal M 3 (c i) ≤ (1 + ε) * mmsChoresVal M 3 (c i) := by
    have hnn_m := mmsChoresVal_nonneg hM 3 (hc i) (hnn i)
    nlinarith
  have hall : i = d ∨ i = s ∨ i = ch := by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases i <;> simp_all
  rcases hall with rfl | rfl | rfl
  · exact Or.inl hd_ok
  · rcases hs_ok with hs_prop | hs_efx
    · exact Or.inl ((hs_prop.trans (propShare_le_mmsChoresVal hM 3 (hc i))).trans hmms_le)
    · exact Or.inr hs_efx
  · exact Or.inl ((hch_ok.trans (propShare_le_mmsChoresVal hM 3 (hc i))).trans hmms_le)

end ChoresReallocAndMain

end Papers.arxiv_2602_14668
