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
- Explicit 3-agent chores IMMX algorithm (`choresThreeAgentAlloc`), Theorem H.1
  (`theorem_chores_immx`), and Corollary H.2 (`corollary_chores_immx_approx`).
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
    by_contra hall; push Not at hall
    have hsum : c M = c (P 0) + c (P 1) + c (P 2) := by
      simpa [Fin.sum_univ_three, add_assoc] using hc.sum_of_isAllocationOn hP hM
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    simp only [propShare_def] at h0 h1 h2; linarith
  by_cases hcase1 : ∃ s₂ s₃ : Fin 3,
      s₂ ≠ s₃ ∧ c₂ (P s₂) ≤ propShare M 3 c₂ ∧ c₃ (P s₃) ≤ propShare M 3 c₃
  · exact Or.inl hcase1
  · right
    push Not at hcase1
    obtain ⟨a₂, ha₂⟩ := hex c₂ hc₂
    obtain ⟨a₃, ha₃⟩ := hex c₃ hc₃
    have haeq : a₂ = a₃ := by
      by_contra hne; exact not_le_of_gt (hcase1 a₂ a₃ hne ha₂) ha₃
    subst haeq
    refine ⟨a₂, ha₂, ha₃, fun s hsa ↦ ⟨?_, hcase1 a₂ s hsa.symm ha₂⟩⟩
    by_contra hle; push Not at hle
    exact not_le_of_gt (hcase1 s a₂ hsa hle) ha₃

/-- Observation H.3 (`obs:chores-B1`): In Case II, taking `Z` to be the cheaper of `{B, C}` for
the subdivider and repartitioning `A ∪ Z` via `Chore-Realloc` yields
`max(c₂ P₁, c₂ P₂) ≤ c₂ Z ≤ c₂ L`. -/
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
  have hAZ_disj : Disjoint A Z := by dsimp only [Z]; split_ifs <;> assumption
  have hAZ_alloc : GameTheory.IsAllocationOn (A ∪ Z) (pairAlloc A Z) :=
    isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hAZ_disj⟩
  have hA_le_Z : c₂ A ≤ c₂ Z := by
    dsimp only [Z]; split_ifs
    · exact le_of_lt hA_lt_B
    · exact le_of_lt hA_lt_C
  have hmax_init : bundleMax (pairAlloc A Z) c₂ ≤ c₂ Z := by
    rw [bundleMax_le_iff]; intro i; fin_cases i <;> simp [hA_le_Z]
  have hmax_Q : bundleMax Q c₂ ≤ c₂ Z :=
    (realloc_bundleMax_le hAZfin (hc₂.mono hAZ_sub)
      (GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn₂ g (hAZ_sub hg))
      hAZ_alloc).trans hmax_init
  refine ⟨max_le ((le_bundleMax Q c₂ 0).trans hmax_Q) ((le_bundleMax Q c₂ 1).trans hmax_Q), ?_, ?_⟩
  · dsimp only [Z]; split_ifs with hBC
    · exact (min_eq_left hBC).symm
    · exact (min_eq_right (le_of_not_ge hBC)).symm
  · dsimp only [Z, L]; split_ifs with hBC
    · exact hBC
    · exact le_of_not_ge hBC

/-- Case II helper for `choresThreeAgentAlloc`: given the unique common low-cost slot `a`,
repartitions `A ∪ Z` via `Chore-Realloc`, assigns the cheaper piece to `ch`, the other to `s`,
and the remaining bundle `L` to `d`. -/
noncomputable def choresCase2Alloc {M : Set α} (hM : M.Finite)
    (c : Fin 3 → Set α → ℝ) (d ch : Fin 3) (P : Fin 3 → Set α) (a : Fin 3) : Fin 3 → Set α := by
  classical
  let b : Fin 3 := if a = 0 then 1 else 0
  let c_idx : Fin 3 := if a = 2 then 1 else 2
  let A := P a; let B := P b; let C := P c_idx
  let Z := if c (if d ≠ 0 ∧ ch ≠ 0 then 0 else if d ≠ 1 ∧ ch ≠ 1 then 1 else 2) B ≤
      c (if d ≠ 0 ∧ ch ≠ 0 then 0 else if d ≠ 1 ∧ ch ≠ 1 then 1 else 2) C then B else C
  let L := if c (if d ≠ 0 ∧ ch ≠ 0 then 0 else if d ≠ 1 ∧ ch ≠ 1 then 1 else 2) B ≤
      c (if d ≠ 0 ∧ ch ≠ 0 then 0 else if d ≠ 1 ∧ ch ≠ 1 then 1 else 2) C then C else B
  let s : Fin 3 := if d ≠ 0 ∧ ch ≠ 0 then 0 else if d ≠ 1 ∧ ch ≠ 1 then 1 else 2
  let hAZfin : (M ∩ (A ∪ Z)).Finite := hM.subset Set.inter_subset_left
  let Q := realloc hAZfin (c s) (pairAlloc (M ∩ A) (M ∩ Z))
  let q_ch : Fin 2 := if c ch (Q 0) ≤ c ch (Q 1) then 0 else 1
  let q_s : Fin 2 := if c ch (Q 0) ≤ c ch (Q 1) then 1 else 0
  exact fun r ↦ if r = d then L else if r = ch then Q q_ch else Q q_s

/-- Explicit 3-agent chores IMMX algorithm from a divider 3-partition `P`:
in Case I assigns distinct `≤ PROP` bundles to subdivider `s` and chooser `ch` and the remaining
bundle to divider `d`; in Case II runs `Chore-Realloc` on `A ∪ Z`, gives the cheaper piece to `ch`,
the other piece to `s`, and the remaining bundle `L` to `d`. -/
noncomputable def choresThreeAgentAlloc {M : Set α} (hM : M.Finite)
    (c : Fin 3 → Set α → ℝ) (d s ch : Fin 3) (P : Fin 3 → Set α) : Fin 3 → Set α := by
  classical
  by_cases h1 : ∃ j_s j_ch : Fin 3, j_s ≠ j_ch ∧
      c s (P j_s) ≤ propShare M 3 (c s) ∧ c ch (P j_ch) ≤ propShare M 3 (c ch)
  · let j_s := h1.choose
    let j_ch := h1.choose_spec.choose
    let j_d : Fin 3 := if (0 : Fin 3) ≠ j_s ∧ (0 : Fin 3) ≠ j_ch then 0
      else if (1 : Fin 3) ≠ j_s ∧ (1 : Fin 3) ≠ j_ch then 1 else 2
    exact fun r ↦ if r = d then P j_d else if r = s then P j_s else P j_ch
  · by_cases h2 : ∃ a : Fin 3,
      c s (P a) ≤ propShare M 3 (c s) ∧ c ch (P a) ≤ propShare M 3 (c ch)
    · exact choresCase2Alloc hM c d ch P h2.choose
    · exact P

private lemma fin3_third_slot (j_s j_ch : Fin 3) (hne : j_s ≠ j_ch) :
    let j_d : Fin 3 := if (0 : Fin 3) ≠ j_s ∧ (0 : Fin 3) ≠ j_ch then 0
      else if (1 : Fin 3) ≠ j_s ∧ (1 : Fin 3) ≠ j_ch then 1 else 2
    j_d ≠ j_s ∧ j_d ≠ j_ch := by
  fin_cases j_s <;> fin_cases j_ch <;> simp_all

private lemma fin3_perm_alloc {M : Set α} {P : Fin 3 → Set α}
    (hP : GameTheory.IsAllocationOn M P) {d s ch j_d j_s j_ch : Fin 3}
    (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    (hjds : j_d ≠ j_s) (hjdch : j_d ≠ j_ch) (hjsch : j_s ≠ j_ch) :
    GameTheory.IsAllocationOn M
      (fun r ↦ if r = d then P j_d else if r = s then P j_s else P j_ch) := by
  have hall : ∀ r : Fin 3, r = d ∨ r = s ∨ r = ch := fun r ↦ by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases r <;> simp_all
  have hjall : ∀ j : Fin 3, j = j_d ∨ j = j_s ∨ j = j_ch := fun j ↦ by
    fin_cases j_d <;> fin_cases j_s <;> fin_cases j_ch <;> fin_cases j <;> simp_all
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := fun r ↦ if r = d then j_d else if r = s then j_s else j_ch
      invFun := fun j ↦ if j = j_d then d else if j = j_s then s else ch
      left_inv := fun r ↦ by
        rcases hall r with rfl | rfl | rfl <;>
          simp [hds.symm, hdch.symm, hsch.symm, hjds.symm, hjdch.symm, hjsch.symm]
      right_inv := fun j ↦ by
        rcases hjall j with rfl | rfl | rfl <;>
          simp [hds.symm, hdch.symm, hsch.symm, hjds.symm, hjdch.symm, hjsch.symm] }
  have hcomp : (fun r ↦ if r = d then P j_d else if r = s then P j_s else P j_ch) = P ∘ e := by
    funext r; dsimp only [e, Function.comp_apply, Equiv.coe_fn_mk]; split_ifs <;> rfl
  rw [hcomp]
  exact isAllocationOn_comp_equiv hP e

private lemma chores_case2_alloc_valid {M A Z L : Set α} {d s ch : Fin 3}
    (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    (hAZ_L_union : (A ∪ Z) ∪ L = M) (hAZ_L_disj : Disjoint (A ∪ Z) L)
    {Q : Fin 2 → Set α} (hQ_alloc : GameTheory.IsAllocationOn (A ∪ Z) Q)
    (q_ch q_s : Fin 2) (hcond : (q_ch = 0 ∧ q_s = 1) ∨ (q_ch = 1 ∧ q_s = 0)) :
    GameTheory.IsAllocationOn M
      (fun r ↦ if r = d then L else if r = ch then Q q_ch else Q q_s) := by
  have hall : ∀ r : Fin 3, r = d ∨ r = s ∨ r = ch := fun r ↦ by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases r <;> simp_all
  have hQ_pair : GameTheory.IsAllocationOn (A ∪ Z) (pairAlloc (Q q_ch) (Q q_s)) := by
    rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : pairAlloc (Q 0) (Q 1) = Q := by funext i; fin_cases i <;> simp
      rwa [this]
    · have : pairAlloc (Q 1) (Q 0) = Q ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> simp
      rw [this]; exact isAllocationOn_comp_equiv hQ_alloc (Equiv.swap 0 1)
  obtain ⟨hQU, hQD⟩ := isAllocationOn_pairAlloc_iff.mp hQ_pair
  have h3 : GameTheory.IsAllocationOn M (tripleAlloc L (Q q_ch) (Q q_s)) := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨?_, hAZ_L_disj.symm.mono_right (hQU ▸ Set.subset_union_left),
      hAZ_L_disj.symm.mono_right (hQU ▸ Set.subset_union_right), hQD⟩
    rw [← hAZ_L_union, ← hQU]; ext x; simp only [Set.mem_union]; tauto
  let e3 : Fin 3 ≃ Fin 3 :=
    { toFun := fun r ↦ if r = d then 0 else if r = ch then 1 else 2
      invFun := fun i ↦ if i = 0 then d else if i = 1 then ch else s
      left_inv := fun r ↦ by
        rcases hall r with rfl | rfl | rfl <;> simp [hds.symm, hdch.symm, hsch]
      right_inv := fun i ↦ by fin_cases i <;> simp [hds.symm, hdch.symm, hsch] }
  have hcomp : (fun r ↦ if r = d then L else if r = ch then Q q_ch else Q q_s) =
      tripleAlloc L (Q q_ch) (Q q_s) ∘ e3 := by
    funext r; rcases hall r with rfl | rfl | rfl <;> simp [e3, hds.symm, hdch.symm, hsch]
  rw [hcomp]
  exact isAllocationOn_comp_equiv h3 e3

private lemma realloc_congr_set {S T : Set α} (hST : S = T) (hS : S.Finite) (hT : T.Finite)
    {n : ℕ} [NeZero n] (v : Set α → ℝ) {B B' : Fin n → Set α} (hB : B = B') :
    realloc hS v B = realloc hT v B' := by
  subst hST; subst hB; rfl

private lemma chores_case2_guarantees {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ} (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    {θ : ℝ} {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    (hP_bound : ∀ j, c d (P j) ≤ θ) {a : Fin 3}
    (ha_s : c s (P a) ≤ propShare M 3 (c s))
    (hrest : ∀ t : Fin 3, t ≠ a → propShare M 3 (c s) < c s (P t) ∧
      propShare M 3 (c ch) < c ch (P t)) :
    let X := choresCase2Alloc hM c d ch P a
    GameTheory.IsAllocationOn M X ∧ c d (X d) ≤ θ ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧ IsChoresEFXSatisfied (c s) X s := by
  have hs_eq : (if d ≠ 0 ∧ ch ≠ 0 then (0 : Fin 3) else if d ≠ 1 ∧ ch ≠ 1 then 1 else 2) = s := by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> simp_all
  let b : Fin 3 := if a = 0 then 1 else 0
  let c_idx : Fin 3 := if a = 2 then 1 else 2
  let A := P a; let B := P b; let C := P c_idx
  let Z := if c s B ≤ c s C then B else C
  let L := if c s B ≤ c s C then C else B
  have hdistinct : a ≠ b ∧ a ≠ c_idx ∧ b ≠ c_idx := by
    dsimp only [b, c_idx]; fin_cases a <;> decide
  obtain ⟨hab, hac, hbc⟩ := hdistinct
  have hP_triple : GameTheory.IsAllocationOn M (tripleAlloc A B C) := by
    let e : Fin 3 ≃ Fin 3 :=
      { toFun := fun i ↦ if i = 0 then a else if i = 1 then b else c_idx
        invFun := fun j ↦ if j = a then 0 else if j = b then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
        right_inv := fun j ↦ by
          have hj : j = a ∨ j = b ∨ j = c_idx := by
            dsimp only [b, c_idx]; fin_cases a <;> fin_cases j <;> decide
          rcases hj with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
    have hcomp : tripleAlloc A B C = P ∘ e := by funext i; fin_cases i <;> simp [e, A, B, C]
    rw [hcomp]; exact isAllocationOn_comp_equiv hP e
  obtain ⟨hU_ABC, hAB_d, hAC_d, hBC_d⟩ := isAllocationOn_tripleAlloc_iff.mp hP_triple
  have hAM : A ⊆ M := hP.subset a
  have hZM : Z ⊆ M := by dsimp only [Z, B, C]; split_ifs <;> exact hP.subset _
  have hAZ_sub : A ∪ Z ⊆ M := Set.union_subset hAM hZM
  have hAZ_disj : Disjoint A Z := by dsimp only [Z]; split_ifs <;> assumption
  have hAZ_L_union : (A ∪ Z) ∪ L = M := by
    dsimp only [Z, L]; split_ifs
    · exact hU_ABC
    · rw [← hU_ABC]; ext x; simp only [Set.mem_union]; tauto
  have hAZ_L_disj : Disjoint (A ∪ Z) L := by
    dsimp only [Z, L]; split_ifs
    · exact Disjoint.union_left hAC_d hBC_d
    · exact Disjoint.union_left hAB_d hBC_d.symm
  let Q := realloc (hM.subset hAZ_sub) (c s) (pairAlloc A Z)
  let q_ch : Fin 2 := if c ch (Q 0) ≤ c ch (Q 1) then 0 else 1
  let q_s : Fin 2 := if c ch (Q 0) ≤ c ch (Q 1) then 1 else 0
  have hX_eq : choresCase2Alloc hM c d ch P a =
      (fun r ↦ if r = d then L else if r = ch then Q q_ch else Q q_s) := by
    dsimp only [choresCase2Alloc]
    simp only [hs_eq]
    have hQeq : realloc (hM.subset Set.inter_subset_left) (c s) (pairAlloc (M ∩ A) (M ∩ Z)) = Q :=
      realloc_congr_set (Set.inter_eq_right.mpr hAZ_sub) _ _ (c s)
        (by rw [Set.inter_eq_right.mpr hAM, Set.inter_eq_right.mpr hZM])
    dsimp only [A, B, C, Z, L, q_ch, q_s] at hQeq ⊢
    rw [hQeq]
  dsimp only
  rw [hX_eq]
  have hQ_alloc : GameTheory.IsAllocationOn (A ∪ Z) Q :=
    realloc_isAllocationOn (hM.subset hAZ_sub) (c s)
      (isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hAZ_disj⟩)
  have hX_alloc : GameTheory.IsAllocationOn M
      (fun r ↦ if r = d then L else if r = ch then Q q_ch else Q q_s) :=
    chores_case2_alloc_valid hds hdch hsch hAZ_L_union hAZ_L_disj hQ_alloc q_ch q_s
      (by dsimp only [q_ch, q_s]; split_ifs <;> simp)
  have hL_eq : L = P (if c s B ≤ c s C then c_idx else b) := by
    dsimp only [L, B, C]; split_ifs <;> rfl
  refine ⟨hX_alloc, ?_, ?_, ?_⟩
  · simp only [↓reduceIte, hL_eq]; exact hP_bound _
  · simp only [hdch.symm, ↓reduceIte]
    have hch_min : c ch (Q q_ch) ≤ (c ch (Q 0) + c ch (Q 1)) / 2 := by
      dsimp only [q_ch]; split_ifs <;> linarith
    have hQ_sum : c ch (A ∪ Z) = c ch (Q 0) + c ch (Q 1) := by
      simpa [Fin.sum_univ_two] using
        ((hc ch).mono hAZ_sub).sum_of_isAllocationOn hQ_alloc (hM.subset hAZ_sub)
    have hM_sum : c ch M = c ch (A ∪ Z) + c ch L := by
      have h := (hc ch).union hAZ_sub (hAZ_L_union ▸ Set.subset_union_right) (hM.subset hAZ_sub)
        (hM.subset (hAZ_L_union ▸ Set.subset_union_right)) hAZ_L_disj
      rwa [hAZ_L_union] at h
    have hL_gt : propShare M 3 (c ch) < c ch L := by
      rw [hL_eq]; split_ifs
      · exact (hrest c_idx hac.symm).2
      · exact (hrest b hab.symm).2
    simp only [propShare_def] at hL_gt ⊢; linarith
  · obtain ⟨hB1_max, _, hZ_le_L⟩ := obs_chores_B1 hM (hc s) (hnn s) hP_triple
      (lt_of_le_of_lt ha_s (hrest b hab.symm).1) (lt_of_le_of_lt ha_s (hrest c_idx hac.symm).1)
    have hQ_efx : ∀ i k : Fin 2, ChoresEFXDominates (c s) (Q i) (Q k) := fun i k ↦
      efxDominates_iff.mp (realloc_efxDominates (hM.subset hAZ_sub) ((hc s).mono hAZ_sub)
        (GameTheory.isNonnegOn_iff.mpr fun g hg ↦
          GameTheory.isNonnegOn_iff.mp (hnn s) g (hAZ_sub hg))
        (isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hAZ_disj⟩) i k)
    have hall : ∀ k : Fin 3, k = d ∨ k = s ∨ k = ch := fun k ↦ by
      fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases k <;> simp_all
    intro k hks g hg
    simp only [hds.symm, hsch, ↓reduceIte] at hg ⊢
    rcases hall k with rfl | rfl | rfl
    · simp only [↓reduceIte]
      have hmono : c s (Q q_s \ {g}) ≤ c s (Q q_s) :=
        (hc s).mono_of_isNonnegOn (hnn s) Set.sdiff_subset ((hQ_alloc.subset q_s).trans hAZ_sub)
          (hM.subset ((hQ_alloc.subset q_s).trans hAZ_sub))
      have hle_max : c s (Q q_s) ≤ max (c s (Q 0)) (c s (Q 1)) := by
        dsimp only [q_s]; split_ifs; exacts [le_max_right _ _, le_max_left _ _]
      exact hmono.trans (hle_max.trans (hB1_max.trans hZ_le_L))
    · exact (hks rfl).elim
    · simp only [hdch.symm, ↓reduceIte]; exact hQ_efx q_s q_ch g hg

/-- Core construction for Theorem H.1 & Corollary H.2: given ANY 3-partition `P` of `M` whose
bundles all cost the divider `d` at most `θ`, `choresThreeAgentAlloc hM c d s ch P` satisfies:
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
    let X := choresThreeAgentAlloc hM c d s ch P
    GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ θ ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) := by
  classical
  dsimp only [choresThreeAgentAlloc]
  by_cases h1 : ∃ j_s j_ch : Fin 3, j_s ≠ j_ch ∧
      c s (P j_s) ≤ propShare M 3 (c s) ∧ c ch (P j_ch) ≤ propShare M 3 (c ch)
  · simp only [h1, ↓reduceDIte]
    obtain ⟨hj_ne, hs_prop, hch_prop⟩ := h1.choose_spec.choose_spec
    obtain ⟨hjd_s, hjd_ch⟩ := fin3_third_slot h1.choose h1.choose_spec.choose hj_ne
    refine ⟨fin3_perm_alloc hP hds hdch hsch hjd_s hjd_ch hj_ne, ?_, ?_, Or.inl ?_⟩
    · simp only [↓reduceIte]; exact hP_bound _
    · simp only [hdch.symm, hsch.symm, ↓reduceIte]; exact hch_prop
    · simp only [hds.symm, ↓reduceIte]; exact hs_prop
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : ∃ a : Fin 3,
        c s (P a) ≤ propShare M 3 (c s) ∧ c ch (P a) ≤ propShare M 3 (c ch)
    · simp only [h2, ↓reduceDIte]
      rcases obs_chores_dichotomy hM (hc s) (hc ch) hP with h1' | ⟨a0, ha0_s, ha0_ch, hrest0⟩
      · exact (h1 h1').elim
      · have ha_eq : h2.choose = a0 := by
          by_contra hne
          exact not_le_of_gt (hrest0 h2.choose hne).1 h2.choose_spec.1
        have hrest : ∀ t : Fin 3, t ≠ h2.choose →
            propShare M 3 (c s) < c s (P t) ∧ propShare M 3 (c ch) < c ch (P t) := by
          rw [ha_eq]; exact hrest0
        obtain ⟨hXa, hXd, hXch, hXs⟩ := chores_case2_guarantees hM hc hnn hds hdch hsch hP
          hP_bound h2.choose_spec.1 hrest
        exact ⟨hXa, hXd, hXch, Or.inr hXs⟩
    · rcases obs_chores_dichotomy hM (hc s) (hc ch) hP with h1' | ⟨a0, ha0_s, ha0_ch, _⟩
      · exact (h1 h1').elim
      · exact (h2 ⟨a0, ha0_s, ha0_ch⟩).elim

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
  obtain ⟨hX, hd_ok, hch_ok, hs_ok⟩ :=
    chores_three_agent_from_divider_partition hM hc hnn hds hdch hsch hP hPbound
  refine ⟨choresThreeAgentAlloc hM c d s ch P, hX, hd_ok, hch_ok, hs_ok, fun i ↦ ?_⟩
  have hall : i = d ∨ i = s ∨ i = ch := by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases i <;> simp_all
  rcases hall with rfl | rfl | rfl
  · exact Or.inl hd_ok
  · exact hs_ok.imp (fun h ↦ h.trans (propShare_le_mmsChoresVal hM 3 (hc i))) id
  · exact Or.inl (hch_ok.trans (propShare_le_mmsChoresVal hM 3 (hc i)))

/-- Corollary H.2 (`cor:chores-immx-fptas`, parameterized by any `(1 + ε)`-MMS chore partition for
the divider): `choresThreeAgentAlloc hM c d s ch P` is a `(1 + ε)-IMMX` allocation. -/
theorem corollary_chores_immx_approx {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ}
    (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    {ε : ℝ} (hε : 0 ≤ ε)
    {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    (hP_approx : ∀ j, c d (P j) ≤ (1 + ε) * mmsChoresVal M 3 (c d)) :
    let X := choresThreeAgentAlloc hM c d s ch P
    GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ (1 + ε) * mmsChoresVal M 3 (c d) ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) ∧
      IsChoresEpsIMMX M 3 c ε X := by
  obtain ⟨hX, hd_ok, hch_ok, hs_ok⟩ :=
    chores_three_agent_from_divider_partition hM hc hnn hds hdch hsch hP hP_approx
  refine ⟨hX, hd_ok, hch_ok, hs_ok, fun i ↦ ?_⟩
  have hmms_le : mmsChoresVal M 3 (c i) ≤ (1 + ε) * mmsChoresVal M 3 (c i) := by
    nlinarith [mmsChoresVal_nonneg hM 3 (hc i) (hnn i)]
  have hall : i = d ∨ i = s ∨ i = ch := by
    fin_cases d <;> fin_cases s <;> fin_cases ch <;> fin_cases i <;> simp_all
  rcases hall with rfl | rfl | rfl
  · exact Or.inl hd_ok
  · exact hs_ok.imp (fun h ↦ (h.trans (propShare_le_mmsChoresVal hM 3 (hc i))).trans hmms_le) id
  · exact Or.inl ((hch_ok.trans (propShare_le_mmsChoresVal hM 3 (hc i))).trans hmms_le)

end ChoresReallocAndMain

end Papers.arxiv_2602_14668
