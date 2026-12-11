/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.ThreeAgentsExistence
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Agent Tightness, Failure Counterexample, and Residual MMS (RMMS)

Formalizes Remark B.1, Appendix E.2, and Appendix F of arXiv:2602.14668v2:
- Remark B.1 (`remark_nine_tenths_tight`): `9/10`-MMS is tight for Algorithm 1.
- Appendix E.2 (`theorem_three_agents_approx_identical_failure`): naive approximate MMS
  plug-in fails even for identical additive valuations.
- Appendix F (`mxsVal_le_rmmsVal`, `rmms_share_hierarchy`, `lemma_alg1_guarantees_rmms`,
  `theorem_rmms_gt_nine_tenths_mms`, `theorem_rmms_lt_nine_tenths_mms`): share hierarchy
  `MXS ≤ RMMS ≤ MMS ≤ PROP`, Algorithm 1 RMMS guarantee, and incomparability with `9/10`-MMS.
-/

public section

namespace Papers.arxiv_2602_14668

/-! ## Remark B.1 (`tightmms`), Appendix E.2, and Appendix F (`RMMS`) -/

section TightnessAndRMMS

variable {α : Type*}

/-- Additive valuation on `Fin m` induced by a real weight vector `w`. -/
noncomputable def wVal {m : ℕ} (w : Fin m → ℝ) (S : Set (Fin m)) : ℝ :=
  open scoped Classical in
  ∑ g ∈ Finset.univ, if g ∈ S then w g else 0

private lemma wVal_isAdditive {m : ℕ} (w : Fin m → ℝ) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin m)) (wVal w) := by
  rw [GameTheory.isAdditiveOn_iff]
  intro S _ hS
  have hsingle : ∀ g : Fin m, wVal w {g} = w g := fun g ↦ by
    unfold wVal
    simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hsingle]
  unfold wVal
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext g
  simp

private lemma wVal_isNonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 ≤ w g) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin m)) (wVal w) := by
  rw [GameTheory.isNonnegOn_iff]
  intro g _
  have hsingle : wVal w {g} = w g := by
    unfold wVal
    simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsingle]; exact hw g

/-- Remark B.1 (`tightmms`): Tightness of the `(9 / 10)`-MMS analysis of Algorithm 1.
On the 8-good instance `(6, 6, 7, 1, 1, 3, 3, 3)`, `MMS(v, 3) = 10` (witnessed by
`({0, 3, 5}, {1, 4, 6}, {2, 7})`), while for the partition `A = {0, 1}` (12), `B = {2, 3, 4}` (9),
`C = {5, 6, 7}` (9), `A` is the unique top bundle and `max(MMS_2(A ∪ B), MMS_2(A ∪ C)) = 9 =
(9 / 10) * MMS(v, 3)`. -/
theorem remark_nine_tenths_tight :
    let w : Fin 8 → ℝ := ![6, 6, 7, 1, 1, 3, 3, 3]
    let v : Set (Fin 8) → ℝ := wVal w
    let A : Set (Fin 8) := {0, 1}
    let B : Set (Fin 8) := {2, 3, 4}
    let C : Set (Fin 8) := {5, 6, 7}
    GameTheory.IsAdditiveOn Set.univ v ∧
    GameTheory.IsNonnegOn Set.univ v ∧
    GameTheory.IsAllocationOn Set.univ (tripleAlloc A B C) ∧
    mmsVal (Set.univ : Set (Fin 8)) 3 v = 10 ∧
    v B < v A ∧ v C < v A ∧
    max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) = (9 / 10 : ℝ) * mmsVal Set.univ 3 v := by
  intro w v A B C
  have hv : GameTheory.IsAdditiveOn Set.univ v := wVal_isAdditive w
  have hnn : GameTheory.IsNonnegOn Set.univ v := wVal_isNonneg fun g ↦ by
    fin_cases g <;> simp [w]
  have hM : (Set.univ : Set (Fin 8)).Finite := Set.finite_univ
  have hABC : GameTheory.IsAllocationOn Set.univ (tripleAlloc A B C) := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp [A, B, C],
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all [A, B],
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all [A, C],
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all [B, C]⟩
  have hvM : v Set.univ = 30 := by
    simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
  have hvA : v A = 12 := by simp [v, wVal, A, Fin.sum_univ_eight, w]; norm_num
  have hvB : v B = 9 := by simp [v, wVal, B, Fin.sum_univ_eight, w]; norm_num
  have hvC : v C = 9 := by simp [v, wVal, C, Fin.sum_univ_eight, w]; norm_num
  have hmms3 : mmsVal (Set.univ : Set (Fin 8)) 3 v = 10 := by
    apply le_antisymm
    · have hle := mmsVal_le_propShare hM 3 hv
      rw [propShare_def, hvM] at hle; linarith
    · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
          (tripleAlloc {0, 3, 5} {1, 4, 6} {2, 7}) := by
        rw [isAllocationOn_tripleAlloc_iff]
        refine ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
      refine le_trans ?_ (bundleMin_le_mmsVal hM hW)
      rw [bundleMin_tripleAlloc]
      have h0 : v ({0, 3, 5} : Set (Fin 8)) = 10 := by
        simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
      have h1 : v ({1, 4, 6} : Set (Fin 8)) = 10 := by
        simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
      have h2 : v ({2, 7} : Set (Fin 8)) = 10 := by
        simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
      rw [h0, h1, h2]; norm_num
  have hmms_ge : (9 : ℝ) ≤ max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) := by
    have h := max_mms2_union_ge_nine_tenths_mms3 hM hv hnn hABC (by linarith) (by linarith)
    rw [hmms3] at h; linarith
  have hmmsAB_le : mmsVal (A ∪ B) 2 v ≤ 9 := by
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition (hM.subset (Set.subset_univ _)) 2 v
    rw [hEq]
    have hbm : GameTheory.bundleMin P v ≤ min (v (P 0)) (v (P 1)) :=
      le_min (GameTheory.bundleMin_le P v 0) (GameTheory.bundleMin_le P v 1)
    have hsum : v (P 0) + v (P 1) = 21 := by
      have hs := ((hv.mono (Set.subset_univ _)).sum_of_isAllocationOn hP
        (hM.subset (Set.subset_univ _))).symm
      have hvAB : v (A ∪ B) = 21 := by simp [v, wVal, A, B, Fin.sum_univ_eight, w]; norm_num
      simpa [Fin.sum_univ_two, hvAB] using hs
    -- Among `{0, 1, 2} ⊆ A ∪ B`, by pigeonhole one of `P 0, P 1` contains at least two of them,
    -- hence has value ≥ 12, leaving ≤ 9 for the other bundle!
    have hmem : ∀ x ∈ ({0, 1, 2} : Set (Fin 8)), x ∈ P 0 ∨ x ∈ P 1 := by
      intro x hx
      have hxU : x ∈ A ∪ B := by
        rcases hx with rfl | rfl | rfl <;> simp [A, B]
      rw [← hP.iUnion_eq] at hxU
      rcases Set.mem_iUnion.mp hxU with ⟨s, hs⟩
      fin_cases s
      · exact Or.inl hs
      · exact Or.inr hs
    have hge12 : ∀ s : Fin 2,
        ((0 : Fin 8) ∈ P s ∧ (1 : Fin 8) ∈ P s) ∨
        ((0 : Fin 8) ∈ P s ∧ (2 : Fin 8) ∈ P s) ∨
        ((1 : Fin 8) ∈ P s ∧ (2 : Fin 8) ∈ P s) → 12 ≤ v (P s) := by
      intro s hpair
      have hmono : ∀ T : Set (Fin 8), T ⊆ P s → v T ≤ v (P s) := fun T hT ↦
        hv.mono_of_isNonnegOn hnn hT (Set.subset_univ _)
          (Set.finite_univ.subset (Set.subset_univ _))
      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · have h12 : v ({0, 1} : Set (Fin 8)) = 12 := by
          simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
        linarith [hmono {0, 1} (by intro x hx; rcases hx with rfl | rfl <;> assumption)]
      · have h13 : v ({0, 2} : Set (Fin 8)) = 13 := by
          simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
        linarith [hmono {0, 2} (by intro x hx; rcases hx with rfl | rfl <;> assumption)]
      · have h13 : v ({1, 2} : Set (Fin 8)) = 13 := by
          simp [v, wVal, Fin.sum_univ_eight, w]; norm_num
        linarith [hmono {1, 2} (by intro x hx; rcases hx with rfl | rfl <;> assumption)]
    have h0 := hmem 0 (by simp); have h1 := hmem 1 (by simp); have h2 := hmem 2 (by simp)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals first
      | (have := hge12 0 (Or.inl ⟨h0, h1⟩); linarith [min_le_right (v (P 0)) (v (P 1))])
      | (have := hge12 0 (Or.inr (Or.inl ⟨h0, h2⟩)); linarith [min_le_right (v (P 0)) (v (P 1))])
      | (have := hge12 0 (Or.inr (Or.inr ⟨h1, h2⟩)); linarith [min_le_right (v (P 0)) (v (P 1))])
      | (have := hge12 1 (Or.inl ⟨h0, h1⟩); linarith [min_le_left (v (P 0)) (v (P 1))])
      | (have := hge12 1 (Or.inr (Or.inl ⟨h0, h2⟩)); linarith [min_le_left (v (P 0)) (v (P 1))])
      | (have := hge12 1 (Or.inr (Or.inr ⟨h1, h2⟩)); linarith [min_le_left (v (P 0)) (v (P 1))])
  have hmmsAC_le : mmsVal (A ∪ C) 2 v ≤ 9 := by
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition (hM.subset (Set.subset_univ _)) 2 v
    rw [hEq]
    have hbm : GameTheory.bundleMin P v ≤ min (v (P 0)) (v (P 1)) :=
      le_min (GameTheory.bundleMin_le P v 0) (GameTheory.bundleMin_le P v 1)
    have hsum : v (P 0) + v (P 1) = 21 := by
      have hs := ((hv.mono (Set.subset_univ _)).sum_of_isAllocationOn hP
        (hM.subset (Set.subset_univ _))).symm
      have hvAC : v (A ∪ C) = 21 := by simp [v, wVal, A, C, Fin.sum_univ_eight, w]; norm_num
      simpa [Fin.sum_univ_two, hvAC] using hs
    -- Every item in `A ∪ C = {0, 1, 5, 6, 7}` has weight a multiple of 3, so `v (P 0)` and
    -- `v (P 1)` are integer multiples of 3 summing to 21, hence `min ≤ 9`.
    have hmul3 : ∀ s : Fin 2, ∃ z : ℤ, v (P s) = 3 * (z : ℝ) := by
      intro s
      have hsub : P s ⊆ A ∪ C := hP.subset s
      have h2 : (2 : Fin 8) ∉ P s := fun h ↦ by have := hsub h; simp [A, C] at this
      have h3 : (3 : Fin 8) ∉ P s := fun h ↦ by have := hsub h; simp [A, C] at this
      have h4 : (4 : Fin 8) ∉ P s := fun h ↦ by have := hsub h; simp [A, C] at this
      classical
      refine ⟨(if (0 : Fin 8) ∈ P s then 2 else 0) + (if (1 : Fin 8) ∈ P s then 2 else 0) +
        (if (5 : Fin 8) ∈ P s then 1 else 0) + (if (6 : Fin 8) ∈ P s then 1 else 0) +
        (if (7 : Fin 8) ∈ P s then 1 else 0), ?_⟩
      simp only [v, wVal, Fin.sum_univ_eight, w, h2, h3, h4, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Int.cast_add, Int.cast_ite, Int.cast_ofNat,
        Int.cast_zero, Int.cast_one]
      split_ifs <;> norm_num
    obtain ⟨z0, hz0⟩ := hmul3 0
    obtain ⟨z1, hz1⟩ := hmul3 1
    have hsum_z : z0 + z1 = 7 := by
      have h3 : ((z0 + z1 : ℤ) : ℝ) = (7 : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hmin_z : min z0 z1 ≤ 3 := by omega
    have hmin_r : min (v (P 0)) (v (P 1)) ≤ 9 := by
      rw [hz0, hz1]
      rcases le_total z0 z1 with h | h
      · rw [min_eq_left h] at hmin_z
        rw [min_eq_left (by exact_mod_cast (by omega : 3 * z0 ≤ 3 * z1))]
        have : (z0 : ℝ) ≤ 3 := by exact_mod_cast hmin_z
        linarith
      · rw [min_eq_right h] at hmin_z
        rw [min_eq_right (by exact_mod_cast (by omega : 3 * z1 ≤ 3 * z0))]
        have : (z1 : ℝ) ≤ 3 := by exact_mod_cast hmin_z
        linarith
    linarith
  exact ⟨hv, hnn, hABC, hmms3, by linarith, by linarith,
    by rw [hmms3]; linarith [max_le hmmsAB_le hmmsAC_le]⟩

/-- Appendix E.2 (`subsec:approx-ptas-fail`):
On the 5-good identical-valuation instance `(4, 2, 6, 5, 1)` (`PROP = 6, MMS = 6`), with
`ε = 1 / 4`, agents 0 and 1 can use the exact MMS partition `({0, 1}, {2}, {3, 4})` (min 6) while
agent 2 uses the `(1 - ε)`-MMS partition `({1, 3}, {2}, {0, 4})` (values `7, 6, 5`, min `5 ≥ 4.5`).
Under the 6-allocation lottery, agent 2 receives value `5` in her own two allocations and `6` in
the other four, yielding expected value `(5 + 5 + 6 + 6 + 6 + 6) / 6 = 17 / 3 < 6 = PROP`. -/
theorem theorem_three_agents_approx_identical_failure :
    let w : Fin 5 → ℝ := ![4, 2, 6, 5, 1]
    let v : Set (Fin 5) → ℝ := wVal w
    let Pexact := tripleAlloc ({0, 1} : Set (Fin 5)) {2} {3, 4}
    let Papprox := tripleAlloc ({1, 3} : Set (Fin 5)) {2} {0, 4}
    GameTheory.IsAdditiveOn Set.univ v ∧
    GameTheory.IsNonnegOn Set.univ v ∧
    mmsVal (Set.univ : Set (Fin 5)) 3 v = 6 ∧
    propShare (Set.univ : Set (Fin 5)) 3 v = 6 ∧
    GameTheory.IsAllocationOn Set.univ Pexact ∧
    GameTheory.IsAllocationOn Set.univ Papprox ∧
    (3 / 4 : ℝ) * mmsVal (Set.univ : Set (Fin 5)) 3 v ≤ GameTheory.bundleMin Papprox v ∧
    (v (Papprox 2) + v (Papprox 2) + v (Pexact 0) +
      v (Pexact 1) + v (Pexact 2) + v (Pexact 0)) / 6 <
      propShare (Set.univ : Set (Fin 5)) 3 v := by
  intro w v Pexact Papprox
  have hv : GameTheory.IsAdditiveOn Set.univ v := wVal_isAdditive w
  have hnn : GameTheory.IsNonnegOn Set.univ v := wVal_isNonneg fun g ↦ by
    fin_cases g <;> simp [w]
  have hM : (Set.univ : Set (Fin 5)).Finite := Set.finite_univ
  have hvM : v Set.univ = 18 := by simp [v, wVal, Fin.sum_univ_five, w]; norm_num
  have hprop : propShare (Set.univ : Set (Fin 5)) 3 v = 6 := by
    rw [propShare_def, hvM]; norm_num
  have hPe : GameTheory.IsAllocationOn Set.univ Pexact := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
  have hPa : GameTheory.IsAllocationOn Set.univ Papprox := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
  have he0 : v (Pexact 0) = 6 := by simp [v, wVal, Pexact, Fin.sum_univ_five, w]; norm_num
  have he1 : v (Pexact 1) = 6 := by simp [v, wVal, Pexact, w]
  have he2 : v (Pexact 2) = 6 := by simp [v, wVal, Pexact, Fin.sum_univ_five, w]; norm_num
  have ha0 : v (Papprox 0) = 7 := by simp [v, wVal, Papprox, Fin.sum_univ_five, w]; norm_num
  have ha1 : v (Papprox 1) = 6 := by simp [v, wVal, Papprox, w]
  have ha2 : v (Papprox 2) = 5 := by simp [v, wVal, Papprox, Fin.sum_univ_five, w]; norm_num
  have hmms : mmsVal (Set.univ : Set (Fin 5)) 3 v = 6 := by
    apply le_antisymm
    · have hle := mmsVal_le_propShare hM 3 hv; linarith
    · refine le_trans ?_ (bundleMin_le_mmsVal hM hPe)
      rw [GameTheory.le_bundleMin_iff]
      intro j; fin_cases j <;> simp [he0, he1, he2]
  refine ⟨hv, hnn, hmms, hprop, hPe, hPa, ?_, ?_⟩
  · rw [hmms, GameTheory.le_bundleMin_iff]
    intro j; fin_cases j <;> simp [ha0, ha1, ha2] <;> norm_num
  · rw [hprop, he0, he1, he2, ha2]; norm_num

/-- Appendix F (Feige–Norkin 2025): `MXS(v, n) ≤ RMMS(v, n)` for any additive nonnegative
valuation `v` on finite `M` and `n ≥ 1`. -/
theorem mxsVal_le_rmmsVal {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (i : Fin n) :
    mxsVal M n v i ≤ rmmsVal M n v := by
  refine le_rmmsVal_of_isResidualSelfFeasible hM ?_
  rw [isResidualSelfFeasible_iff]
  intro k hk B hBM hBdisj hBlt
  let R : Set α := M \ ⋃ r, B r
  have hRM : R ⊆ M := Set.sdiff_subset
  have hRfin : R.Finite := hM.subset hRM
  have hvR : GameTheory.IsAdditiveOn R v := hv.mono hRM
  have hnnR : GameTheory.IsNonnegOn R v :=
    GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn g (hRM hg)
  have : NeZero (n - k) := ⟨Nat.sub_ne_zero_of_lt hk⟩
  obtain ⟨Q0, hQ0⟩ := allocs_nonempty (ι := Fin (n - k)) R
  have hQ0' : GameTheory.IsAllocationOn R Q0 := mem_allocs_iff.mp hQ0
  let Q : Fin (n - k) → Set α := realloc hRfin v Q0
  have hQ_alloc : GameTheory.IsAllocationOn R Q := realloc_isAllocationOn hRfin v hQ0'
  have hQ_efx : ∀ s, IsEFXSatisfied v Q s := realloc_isEFXSatisfied hRfin hvR hnnR hQ0'
  refine ⟨Q, hQ_alloc, fun s ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  -- Combine `B` (on indices `< k`) and `Q` (on indices `≥ k`) into an `n`-allocation `Z` of `M`.
  let Z : Fin n → Set α := fun j ↦
    if hj : j.val < k then B ⟨j.val, hj⟩ else Q ⟨j.val - k, by omega⟩
  have hZ_alloc : GameTheory.IsAllocationOn M Z := by
    rw [GameTheory.isAllocationOn_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      dsimp only [Z]
      split_ifs with hj
      · exact hBM _
      · exact (hQ_alloc.subset _).trans hRM
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hjx⟩
        dsimp only [Z] at hjx
        split_ifs at hjx with hj
        · exact hBM _ hjx
        · exact hRM (hQ_alloc.subset _ hjx)
      · intro hxM
        by_cases hxU : x ∈ ⋃ r, B r
        · rcases Set.mem_iUnion.mp hxU with ⟨r, hrx⟩
          refine ⟨⟨r.val, r.isLt.trans hk⟩, ?_⟩
          simp [Z, r.isLt, hrx]
        · have hxR : x ∈ R := ⟨hxM, hxU⟩
          rw [← hQ_alloc.iUnion_eq] at hxR
          rcases Set.mem_iUnion.mp hxR with ⟨t, htx⟩
          refine ⟨⟨k + t.val, by omega⟩, ?_⟩
          have hnot : ¬ (k + t.val < k) := by omega
          simp only [Z, hnot, ↓reduceDIte]
          have hsub : k + t.val - k = t.val := by omega
          simpa [hsub] using htx
    · intro a b hab
      dsimp only [Function.onFun, Z]
      split_ifs with ha hb hb
      · exact hBdisj (fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
      · refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
        have hxR : x ∈ R := hQ_alloc.subset _ hxb
        exact hxR.2 (Set.mem_iUnion.mpr ⟨⟨a.val, ha⟩, hxa⟩)
      · refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
        have hxR : x ∈ R := hQ_alloc.subset _ hxa
        exact hxR.2 (Set.mem_iUnion.mpr ⟨⟨b.val, hb⟩, hxb⟩)
      · refine hQ_alloc.disjoint ?_
        intro h; exact hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  -- Take `j*` maximizing `v (Z j)` over `I = {j | j.val < k ∨ j.val = k + s.val}`.
  let jS : Fin n := ⟨k + s.val, by omega⟩
  have hjS_eq : Z jS = Q s := by
    have hnot : ¬ (k + s.val < k) := by omega
    simp only [Z, jS, hnot, ↓reduceDIte]
    have hsub : k + s.val - k = s.val := by omega
    congr 1; exact Fin.ext hsub
  let I : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val < k ∨ j = jS
  have hjS_mem : jS ∈ I := by simp [I]
  obtain ⟨jStar, hjStar_mem, hjStar_max⟩ :=
    Finset.exists_max_image I (fun j ↦ v (Z j)) ⟨jS, hjS_mem⟩
  have hI_lt : ∀ j ∈ I, v (Z j) < mxsVal M n v i := by
    intro j hj
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with hjk | rfl
    · simp only [Z, hjk, ↓reduceDIte]; exact hBlt _
    · rw [hjS_eq]; exact hlt
  have hjStar_efx : IsEFXSatisfied v Z jStar := by
    rw [isEFXSatisfied_iff]
    intro j' hj'
    by_cases hj'I : j' ∈ I
    · exact efxDominates_of_le hM hv hnn (hZ_alloc.subset j') (hjStar_max j' hj'I)
    · have hj'_not_lt : ¬ j'.val < k := fun h ↦ hj'I (by simp [I, h])
      have hj'_ne_jS : j' ≠ jS := fun h ↦ hj'I (by simp [I, h])
      let s' : Fin (n - k) := ⟨j'.val - k, by omega⟩
      have hZj' : Z j' = Q s' := by simp [Z, hj'_not_lt, s']
      have hs'_ne : s' ≠ s := by
        intro h
        apply hj'_ne_jS
        apply Fin.ext
        have := congrArg Fin.val h
        dsimp [s', jS] at this ⊢
        omega
      have hdom_s : EFXDominates v (Q s) (Q s') :=
        (isEFXSatisfied_iff.mp (hQ_efx s)) s' hs'_ne
      have hle_star : v (Q s) ≤ v (Z jStar) := by
        rw [← hjS_eq]; exact hjStar_max jS hjS_mem
      rw [efxDominates_iff] at hdom_s ⊢
      intro g hg
      rw [hZj'] at hg ⊢
      exact (hdom_s g hg).trans hle_star
  -- Permute `Z` so `jStar` lands at slot `i`, contradicting `mxsVal M n v i`.
  let e : Fin n ≃ Fin n := Equiv.swap i jStar
  have hZe_alloc : GameTheory.IsAllocationOn M (Z ∘ e) := isAllocationOn_comp_equiv hZ_alloc e
  have hZe_efx : IsEFXSatisfied v (Z ∘ e) i := by
    rw [isEFXSatisfied_iff]
    intro r hr
    have hne : e r ≠ jStar := by
      intro h; exact hr (e.injective (by simp [e, h]))
    simpa [e] using (isEFXSatisfied_iff.mp hjStar_efx) (e r) hne
  have hmxs_le : mxsVal M n v i ≤ v ((Z ∘ e) i) := mxsVal_le_of_efx hM hZe_alloc hZe_efx
  have hZei : (Z ∘ e) i = Z jStar := by simp [e]
  rw [hZei] at hmxs_le
  linarith [hI_lt jStar hjStar_mem]

/-- Appendix F (`L3328`): Complete share hierarchy `MXS ≤ RMMS ≤ MMS ≤ PROP`. -/
theorem rmms_share_hierarchy {M : Set α} (hM : M.Finite) (n : ℕ) [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (i : Fin n) :
    mxsVal M n v i ≤ rmmsVal M n v ∧
    rmmsVal M n v ≤ mmsVal M n v ∧
    mmsVal M n v ≤ propShare M n v :=
  ⟨mxsVal_le_rmmsVal hM hv hnn i, rmmsVal_le_mmsVal hM n hv hnn, mmsVal_le_propShare hM n hv⟩

/-- Lemma F.1: Every allocation produced by Algorithm 1 (`alg:three-agent-construction`) guarantees
every agent any residual self-feasible threshold `t` (in particular, her RMMS — also wired
directly into `theorem_three_agents_main` and `theorem_three_agents_fptas_approx`). -/
theorem lemma_alg1_guarantees_rmms {M A B C P1 P2 : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    (hmaxBC : max (v B) (v C) ≤ min (v P1) (v P2))
    (hmaxMMS : max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v P1) (v P2))
    {t : ℝ} (ht : IsResidualSelfFeasible M 3 v t) :
    t ≤ min (v P1) (v P2) := by
  by_cases hC : t ≤ v C
  · exact hC.trans ((le_max_right (v B) (v C)).trans hmaxBC)
  · push Not at hC
    obtain ⟨hU, _, hdisjAC, hdisjBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
    have hCM : C ⊆ M := by simpa using hABC.subset 2
    have h1 := (isResidualSelfFeasible_iff.mp ht) 1 (by decide) (fun _ ↦ C) (fun _ ↦ hCM)
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (fun _ ↦ hC)
    obtain ⟨Q, hQ, hQt⟩ := h1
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
    have hbm : t ≤ GameTheory.bundleMin Q v := by
      rw [GameTheory.le_bundleMin_iff]; intro s; exact hQt s
    have hABfin : (A ∪ B).Finite :=
      hM.subset (Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 1))
    exact (hbm.trans (bundleMin_le_mmsVal hABfin hQ)).trans ((le_max_left _ _).trans hmaxMMS)

/-- Appendix F.2 (`sec:RMMS-910MMS`), Part 1:
With 3 agents and 3 items of values `(1, 1, 1)`, `RMMS = MMS = 1 > 9 / 10 = (9 / 10) * MMS`. -/
theorem theorem_rmms_gt_nine_tenths_mms :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let v : Set (Fin 3) → ℝ := wVal w
    mmsVal (Set.univ : Set (Fin 3)) 3 v = 1 ∧
    rmmsVal (Set.univ : Set (Fin 3)) 3 v = 1 ∧
    (9 / 10 : ℝ) * mmsVal (Set.univ : Set (Fin 3)) 3 v <
      rmmsVal (Set.univ : Set (Fin 3)) 3 v := by
  intro w v
  have hv : GameTheory.IsAdditiveOn Set.univ v := wVal_isAdditive w
  have hnn : GameTheory.IsNonnegOn Set.univ v :=
    wVal_isNonneg fun g ↦ by fin_cases g <;> simp [w]
  have hvM : v Set.univ = 3 := by simp [v, wVal, Fin.sum_univ_three, w]; norm_num
  have hsingle : ∀ g : Fin 3, v {g} = 1 := fun g ↦ by
    fin_cases g <;> simp [v, wVal, w]
  have hmms : mmsVal (Set.univ : Set (Fin 3)) 3 v = 1 := by
    apply le_antisymm
    · have hle := mmsVal_le_propShare Set.finite_univ 3 hv
      rw [propShare_def, hvM] at hle; linarith
    · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 3)) (fun i ↦ {i}) := by
        rw [GameTheory.isAllocationOn_iff]
        exact ⟨fun _ ↦ Set.subset_univ _, by ext x; simp,
          fun a b hab ↦ Set.disjoint_singleton.mpr hab⟩
      refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
      rw [GameTheory.le_bundleMin_iff]; intro i; rw [hsingle i]
  have hrmms_feas : IsResidualSelfFeasible (Set.univ : Set (Fin 3)) 3 v 1 := by
    rw [isResidualSelfFeasible_iff]
    intro k hk B _ _ hBlt
    have hBempty : ∀ r : Fin k, B r = ∅ := by
      intro r
      by_contra hne
      obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hge : 1 ≤ v (B r) := by
        have := hv.mono_of_isNonnegOn hnn (Set.singleton_subset_iff.mpr hg) (Set.subset_univ _)
          (Set.toFinite (B r))
        rw [hsingle g] at this; exact this
      linarith [hBlt r]
    have hdiff : (Set.univ : Set (Fin 3)) \ ⋃ r, B r = Set.univ := by
      simp [hBempty]
    rw [hdiff]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · refine ⟨fun s : Fin 3 ↦ {s}, ?_, fun s ↦ by rw [hsingle s]⟩
      rw [GameTheory.isAllocationOn_iff]
      exact ⟨fun _ ↦ Set.subset_univ _, by ext x; simp,
        fun a b hab ↦ Set.disjoint_singleton.mpr hab⟩
    · refine ⟨pairAlloc {0} {1, 2}, ?_, fun s ↦ ?_⟩
      · rw [isAllocationOn_pairAlloc_iff]
        exact ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
      · fin_cases s
        · simp [hsingle 0]
        · have : v ({1, 2} : Set (Fin 3)) = 2 := by simp [v, wVal, Fin.sum_univ_three, w]; norm_num
          simp [this]
    · refine ⟨fun _ : Fin 1 ↦ Set.univ, ?_, fun _ ↦ by rw [hvM]; norm_num⟩
      rw [GameTheory.isAllocationOn_iff]
      refine ⟨fun _ ↦ Set.Subset.rfl, ?_, fun a b hab ↦ (hab (Fin.ext (by omega))).elim⟩
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨0, by decide⟩, trivial⟩
  have hrmms_eq : rmmsVal (Set.univ : Set (Fin 3)) 3 v = 1 :=
    le_antisymm (hmms ▸ rmmsVal_le_mmsVal Set.finite_univ 3 hv hnn)
      (le_rmmsVal_of_isResidualSelfFeasible Set.finite_univ hrmms_feas)
  exact ⟨hmms, hrmms_eq, by rw [hmms, hrmms_eq]; norm_num⟩

/-- Appendix F.2 (`sec:RMMS-910MMS`), Part 2:
On the 11-good instance `(7, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1)`, `MMS(v, 3) = 10`, yet
`RMMS(v, 3) < 9 = (9 / 10) * MMS(v, 3)` (removing `{3, ..., 10}` of value `8 < 9` leaves
`{0, 1, 2}` of values `(7, 7, 8)`, which has no 2-partition with both bundles `≥ 9`). -/
theorem theorem_rmms_lt_nine_tenths_mms :
    let w : Fin 11 → ℝ := ![7, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1]
    let v : Set (Fin 11) → ℝ := wVal w
    mmsVal (Set.univ : Set (Fin 11)) 3 v = 10 ∧
    rmmsVal (Set.univ : Set (Fin 11)) 3 v <
      (9 / 10 : ℝ) * mmsVal (Set.univ : Set (Fin 11)) 3 v := by
  intro w v
  have hv : GameTheory.IsAdditiveOn Set.univ v := wVal_isAdditive w
  have hnn : GameTheory.IsNonnegOn Set.univ v := wVal_isNonneg fun g ↦ by
    fin_cases g <;> simp [w]
  have hsum11 : ∀ f : Fin 11 → ℝ, ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f ↦ by
    simp [Fin.sum_univ_succ, add_assoc]
  have hvM : v Set.univ = 30 := by
    simp [v, wVal, hsum11, w]; norm_num
  have hmms : mmsVal (Set.univ : Set (Fin 11)) 3 v = 10 := by
    apply le_antisymm
    · have hle := mmsVal_le_propShare Set.finite_univ 3 hv
      rw [propShare_def, hvM] at hle; linarith
    · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 11))
          (tripleAlloc {0, 3, 4, 5} {1, 6, 7, 8} {2, 9, 10}) := by
        rw [isAllocationOn_tripleAlloc_iff]
        refine ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
      refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
      rw [bundleMin_tripleAlloc]
      have h0 : v ({0, 3, 4, 5} : Set (Fin 11)) = 10 := by
        simp [v, wVal, hsum11, w]; norm_num
      have h1 : v ({1, 6, 7, 8} : Set (Fin 11)) = 10 := by
        simp [v, wVal, hsum11, w]; norm_num
      have h2 : v ({2, 9, 10} : Set (Fin 11)) = 10 := by
        simp [v, wVal, hsum11, w]; norm_num
      rw [h0, h1, h2]; norm_num
  refine ⟨hmms, rmmsVal_lt_of_not_isResidualSelfFeasible Set.finite_univ 3 hv hnn ?_⟩
  rw [hmms]
  intro hrmms
  let B : Set (Fin 11) := {3, 4, 5, 6, 7, 8, 9, 10}
  have hvB : v B = 8 := by simp [v, wVal, B, hsum11, w]; norm_num
  have h1 := (isResidualSelfFeasible_iff.mp hrmms) 1 (by decide) (fun _ ↦ B)
    (fun _ ↦ Set.subset_univ _) (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
    (fun _ ↦ by rw [hvB]; norm_num)
  obtain ⟨Q, hQ, hQ9⟩ := h1
  have hrem : (Set.univ : Set (Fin 11)) \ ⋃ _ : Fin 1, B = {0, 1, 2} := by
    ext x; fin_cases x <;> simp [B]
  rw [hrem] at hQ
  -- Any 2-partition of `{0, 1, 2}` has one bundle of size ≤ 1, hence value ≤ 8 < 9.
  have hmem : ∀ x ∈ ({0, 1, 2} : Set (Fin 11)), x ∈ Q 0 ∨ x ∈ Q 1 := by
    intro x hx
    rw [← hQ.iUnion_eq] at hx
    rcases Set.mem_iUnion.mp hx with ⟨s, hs⟩
    fin_cases s
    · exact Or.inl hs
    · exact Or.inr hs
  have hle8 : ∀ s : Fin 2, ∀ x ∈ ({0, 1, 2} : Set (Fin 11)), Q s ⊆ {x} → v (Q s) ≤ 8 := by
    intro s x hx hsub
    have hle := hv.mono_of_isNonnegOn hnn hsub (Set.subset_univ _) (Set.finite_singleton x)
    rcases hx with rfl | rfl | rfl
    · have : v ({0} : Set (Fin 11)) = 7 := by simp [v, wVal, w]
      linarith
    · have : v ({1} : Set (Fin 11)) = 7 := by simp [v, wVal, w]
      linarith
    · have : v ({2} : Set (Fin 11)) = 8 := by simp [v, wVal, w]
      linarith
  have h0 := hmem 0 (by simp); have h1 := hmem 1 (by simp); have h2 := hmem 2 (by simp)
  have hQ0_9 : (9 : ℝ) ≤ v (Q 0) := by linarith [hQ9 0]
  have hQ1_9 : (9 : ℝ) ≤ v (Q 1) := by linarith [hQ9 1]
  have hdisj := hQ.disjoint (by decide : (0 : Fin 2) ≠ 1)
  have hnot0 : ∀ x, x ∈ Q 0 → x ∉ Q 1 := fun x hx0 hx1 ↦ Set.disjoint_left.mp hdisj hx0 hx1
  have hnot1 : ∀ x, x ∈ Q 1 → x ∉ Q 0 := fun x hx1 hx0 ↦ Set.disjoint_left.mp hdisj hx0 hx1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : Q 1 ⊆ {0} := fun y hy ↦ by
      have hy3 := hQ.subset 1 hy
      rcases hy3 with rfl | rfl | rfl
      · exact (hnot0 0 h0 hy).elim
      · exact (hnot0 1 h1 hy).elim
      · exact (hnot0 2 h2 hy).elim
    linarith [hle8 1 0 (by simp) this]
  · have : Q 1 ⊆ {2} := fun y hy ↦ by
      have hy3 := hQ.subset 1 hy
      rcases hy3 with rfl | rfl | rfl
      · exact (hnot0 0 h0 hy).elim
      · exact (hnot0 1 h1 hy).elim
      · simp
    linarith [hle8 1 2 (by simp) this]
  · have : Q 1 ⊆ {1} := fun y hy ↦ by
      have hy3 := hQ.subset 1 hy
      rcases hy3 with rfl | rfl | rfl
      · exact (hnot0 0 h0 hy).elim
      · simp
      · exact (hnot0 2 h2 hy).elim
    linarith [hle8 1 1 (by simp) this]
  · have : Q 0 ⊆ {0} := fun y hy ↦ by
      have hy3 := hQ.subset 0 hy
      rcases hy3 with rfl | rfl | rfl
      · simp
      · exact (hnot1 1 h1 hy).elim
      · exact (hnot1 2 h2 hy).elim
    linarith [hle8 0 0 (by simp) this]
  · have : Q 1 ⊆ {0} := fun y hy ↦ by
      have hy3 := hQ.subset 1 hy
      rcases hy3 with rfl | rfl | rfl
      · simp
      · exact (hnot0 1 h1 hy).elim
      · exact (hnot0 2 h2 hy).elim
    linarith [hle8 1 0 (by simp) this]
  · have : Q 0 ⊆ {1} := fun y hy ↦ by
      have hy3 := hQ.subset 0 hy
      rcases hy3 with rfl | rfl | rfl
      · exact (hnot1 0 h0 hy).elim
      · simp
      · exact (hnot1 2 h2 hy).elim
    linarith [hle8 0 1 (by simp) this]
  · have : Q 0 ⊆ {2} := fun y hy ↦ by
      have hy3 := hQ.subset 0 hy
      rcases hy3 with rfl | rfl | rfl
      · exact (hnot1 0 h0 hy).elim
      · exact (hnot1 1 h1 hy).elim
      · simp
    linarith [hle8 0 2 (by simp) this]
  · have : Q 0 ⊆ {0} := fun y hy ↦ by
      have hy3 := hQ.subset 0 hy
      rcases hy3 with rfl | rfl | rfl
      · exact (hnot1 0 h0 hy).elim
      · exact (hnot1 1 h1 hy).elim
      · exact (hnot1 2 h2 hy).elim
    linarith [hle8 0 0 (by simp) this]

end TightnessAndRMMS

end Papers.arxiv_2602_14668
