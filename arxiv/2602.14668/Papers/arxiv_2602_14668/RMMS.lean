/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Mathlib.Data.Fin.VecNotation

import Papers.arxiv_2602_14668.Realloc
import Papers.arxiv_2602_14668.CoarseAtomic910
import Papers.arxiv_2602_14668.ThreeAgentsCore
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

private lemma tight_mms3_eq :
    let w : Fin 8 → ℝ := ![6, 6, 7, 1, 1, 3, 3, 3]
    mmsVal (Set.univ : Set (Fin 8)) 3 (finWeightVal w) = 10 := by
  intro w
  set v := finWeightVal w
  have hv : GameTheory.IsAdditiveOn Set.univ v := finWeightVal_isAdditive w
  have hvM : v Set.univ = 30 := by
    simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_eight, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  apply le_antisymm
  · have hle := mmsVal_le_propShare Set.finite_univ 3 hv
    rw [propShare_def, hvM] at hle; linarith
  · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
        (tripleAlloc {0, 3, 5} {1, 4, 6} {2, 7}) := by
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
    refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
    rw [bundleMin_tripleAlloc]
    have h0 : v ({0, 3, 5} : Set (Fin 8)) = 10 := by
      simp only [v, finWeightVal_eq_sum, Fin.sum_univ_eight, w, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val]
      norm_num
    have h1 : v ({1, 4, 6} : Set (Fin 8)) = 10 := by
      simp only [v, finWeightVal_eq_sum, Fin.sum_univ_eight, w, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have h2 : v ({2, 7} : Set (Fin 8)) = 10 := by
      simp only [v, finWeightVal_eq_sum, Fin.sum_univ_eight, w, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val]
      norm_num
    rw [h0, h1, h2]; norm_num

private lemma tight_mmsAB_le :
    let w : Fin 8 → ℝ := ![6, 6, 7, 1, 1, 3, 3, 3]
    mmsVal (({0, 1} : Set (Fin 8)) ∪ {2, 3, 4}) 2 (finWeightVal w) ≤ 9 := by
  intro w
  set v := finWeightVal w
  let A : Set (Fin 8) := {0, 1}
  let B : Set (Fin 8) := {2, 3, 4}
  have hv : GameTheory.IsAdditiveOn Set.univ v := finWeightVal_isAdditive w
  have hnn : GameTheory.IsNonnegOn Set.univ v :=
    finWeightVal_isNonneg (w := w) fun g ↦ by fin_cases g <;> simp [w]
  obtain ⟨P, hP, hEq⟩ := exists_mms_partition (Set.finite_univ.subset (Set.subset_univ _)) 2 v
  rw [hEq]
  have hbm := le_min (GameTheory.bundleMin_le P v 0) (GameTheory.bundleMin_le P v 1)
  have hsum : v (P 0) + v (P 1) = 21 := by
    have hvAB : v (A ∪ B) = 21 := by
      simp only [v, finWeightVal_eq_sum, A, B, Fin.sum_univ_eight, w, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hs := ((hv.mono (Set.subset_univ _)).sum_of_isAllocationOn hP
      (Set.finite_univ.subset (Set.subset_univ _))).symm
    rw [Fin.sum_univ_two] at hs
    exact hs.trans hvAB
  have hmem : ∀ x ∈ ({0, 1, 2} : Set (Fin 8)), x ∈ P 0 ∨ x ∈ P 1 := fun x hx ↦ by
    have hxU : x ∈ A ∪ B := by rcases hx with rfl | rfl | rfl <;> simp [A, B]
    rw [← hP.iUnion_eq] at hxU
    rcases Set.mem_iUnion.mp hxU with ⟨s, hs⟩
    fin_cases s; exacts [Or.inl hs, Or.inr hs]
  have hpair_ge : ∀ s : Fin 2, ∀ a b : Fin 8, a ≠ b → a ∈ ({0, 1, 2} : Set (Fin 8)) →
      b ∈ ({0, 1, 2} : Set (Fin 8)) → a ∈ P s → b ∈ P s → 12 ≤ v (P s) := by
    intro s a b hab ha hb haP hbP
    have hsub : ({a, b} : Set (Fin 8)) ⊆ P s := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    have hle := hv.mono_of_isNonnegOn hnn hsub (Set.subset_univ _) (Set.toFinite _)
    have hval : v ({a, b} : Set (Fin 8)) = w a + w b := by
      have hne : a ∉ ({b} : Set (Fin 8)) := by simpa using hab
      rw [hv.insert_of_notMem (Set.subset_univ _) (Set.finite_singleton b) (Set.mem_univ a) hne]
      simp only [v, finWeightVal_singleton]
    have hwa : 6 ≤ w a := by rcases ha with rfl | rfl | rfl <;> norm_num [w]
    have hwb : 6 ≤ w b := by rcases hb with rfl | rfl | rfl <;> norm_num [w]
    linarith
  have h0 := hmem 0 (by simp); have h1 := hmem 1 (by simp); have h2 := hmem 2 (by simp)
  have hmin : min (v (P 0)) (v (P 1)) ≤ 9 := by
    have hml := min_le_left (v (P 0)) (v (P 1))
    have hmr := min_le_right (v (P 0)) (v (P 1))
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · linarith [hpair_ge 0 0 1 (by decide) (by simp) (by simp) h0 h1]
    · linarith [hpair_ge 0 0 1 (by decide) (by simp) (by simp) h0 h1]
    · linarith [hpair_ge 0 0 2 (by decide) (by simp) (by simp) h0 h2]
    · linarith [hpair_ge 1 1 2 (by decide) (by simp) (by simp) h1 h2]
    · linarith [hpair_ge 0 1 2 (by decide) (by simp) (by simp) h1 h2]
    · linarith [hpair_ge 1 0 2 (by decide) (by simp) (by simp) h0 h2]
    · linarith [hpair_ge 1 0 1 (by decide) (by simp) (by simp) h0 h1]
    · linarith [hpair_ge 1 0 1 (by decide) (by simp) (by simp) h0 h1]
  exact hbm.trans hmin

private lemma tight_mmsAC_le :
    let w : Fin 8 → ℝ := ![6, 6, 7, 1, 1, 3, 3, 3]
    mmsVal (({0, 1} : Set (Fin 8)) ∪ {5, 6, 7}) 2 (finWeightVal w) ≤ 9 := by
  intro w
  set v := finWeightVal w
  let A : Set (Fin 8) := {0, 1}
  let C : Set (Fin 8) := {5, 6, 7}
  have hv : GameTheory.IsAdditiveOn Set.univ v := finWeightVal_isAdditive w
  obtain ⟨P, hP, hEq⟩ := exists_mms_partition (Set.finite_univ.subset (Set.subset_univ _)) 2 v
  rw [hEq]
  have hbm := le_min (GameTheory.bundleMin_le P v 0) (GameTheory.bundleMin_le P v 1)
  have hsum : v (P 0) + v (P 1) = 21 := by
    have hvAC : v (A ∪ C) = 21 := by
      simp only [v, finWeightVal_eq_sum, A, C, Fin.sum_univ_eight, w, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hs := ((hv.mono (Set.subset_univ _)).sum_of_isAllocationOn hP
      (Set.finite_univ.subset (Set.subset_univ _))).symm
    rw [Fin.sum_univ_two] at hs
    exact hs.trans hvAC
  have hmul3 : ∀ s : Fin 2, ∃ z : ℤ, v (P s) = 3 * (z : ℝ) := fun s ↦ by
    have hsub : P s ⊆ A ∪ C := hP.subset s
    have h2 : (2 : Fin 8) ∉ P s := fun h ↦ by have := hsub h; simp [A, C] at this
    have h3 : (3 : Fin 8) ∉ P s := fun h ↦ by have := hsub h; simp [A, C] at this
    have h4 : (4 : Fin 8) ∉ P s := fun h ↦ by have := hsub h; simp [A, C] at this
    classical
    refine ⟨(if (0 : Fin 8) ∈ P s then 2 else 0) + (if (1 : Fin 8) ∈ P s then 2 else 0) +
      (if (5 : Fin 8) ∈ P s then 1 else 0) + (if (6 : Fin 8) ∈ P s then 1 else 0) +
      (if (7 : Fin 8) ∈ P s then 1 else 0), ?_⟩
    simp only [v, finWeightVal_eq_sum, Fin.sum_univ_eight, w, h2, h3, h4, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_add, Int.cast_ite,
      Int.cast_ofNat, Int.cast_zero, Int.cast_one]
    split_ifs <;> norm_num
  obtain ⟨z0, hz0⟩ := hmul3 0
  obtain ⟨z1, hz1⟩ := hmul3 1
  have hsum_z : z0 + z1 = 7 := by
    exact_mod_cast (by push_cast; linarith : ((z0 + z1 : ℤ) : ℝ) = (7 : ℝ))
  have hmin_z : min z0 z1 ≤ 3 := by omega
  have hmin_r : min (v (P 0)) (v (P 1)) ≤ 9 := by
    rw [hz0, hz1, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    have hcast : min (z0 : ℝ) (z1 : ℝ) ≤ 3 := by
      simpa [Int.cast_min] using (by exact_mod_cast hmin_z : ((min z0 z1 : ℤ) : ℝ) ≤ 3)
    linarith
  exact hbm.trans hmin_r

/-- Remark B.1 (`tightmms`): Tightness of the `(9 / 10)`-MMS analysis of Algorithm 1.
On the 8-good instance `(6, 6, 7, 1, 1, 3, 3, 3)`, `MMS(v, 3) = 10` (witnessed by
`({0, 3, 5}, {1, 4, 6}, {2, 7})`), while for the partition `A = {0, 1}` (12), `B = {2, 3, 4}` (9),
`C = {5, 6, 7}` (9), `A` is the unique top bundle and `max(MMS_2(A ∪ B), MMS_2(A ∪ C)) = 9 =
(9 / 10) * MMS(v, 3)`. -/
theorem remark_nine_tenths_tight :
    let w : Fin 8 → ℝ := ![6, 6, 7, 1, 1, 3, 3, 3]
    let v : Set (Fin 8) → ℝ := finWeightVal w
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
  have hv := finWeightVal_isAdditive w
  have hnn := finWeightVal_isNonneg (w := w) fun g ↦ by fin_cases g <;> simp [w]
  have hABC : GameTheory.IsAllocationOn Set.univ (tripleAlloc A B C) := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp [A, B, C],
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all [A, B],
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all [A, C],
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all [B, C]⟩
  have hvA : v A = 12 := by
    simp only [v, finWeightVal_eq_sum, A, Fin.sum_univ_eight, w, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hvB : v B = 9 := by
    simp only [v, finWeightVal_eq_sum, B, Fin.sum_univ_eight, w, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val]
    norm_num
  have hvC : v C = 9 := by
    simp only [v, finWeightVal_eq_sum, C, Fin.sum_univ_eight, w, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val]
    norm_num
  have hmms3 : mmsVal (Set.univ : Set (Fin 8)) 3 v = 10 := tight_mms3_eq
  have hmms_ge : (9 : ℝ) ≤ max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) := by
    have h := max_mms2_union_ge_nine_tenths_mms3 Set.finite_univ hv hnn hABC
      (by linarith) (by linarith)
    rw [hmms3] at h; linarith
  exact ⟨hv, hnn, hABC, hmms3, by linarith, by linarith,
    by rw [hmms3]; linarith [max_le tight_mmsAB_le tight_mmsAC_le]⟩

/-- Appendix E.2 (`subsec:approx-ptas-fail`):
On the 5-good identical-valuation instance `(4, 2, 6, 5, 1)` (`PROP = 6, MMS = 6`), with
`ε = 1 / 4`, agents 0 and 1 can use the exact MMS partition `({0, 1}, {2}, {3, 4})` (min 6) while
agent 2 uses the `(1 - ε)`-MMS partition `({1, 3}, {2}, {0, 4})` (values `7, 6, 5`, min `5 ≥ 4.5`).
Under the 6-allocation lottery, agent 2 receives value `5` in her own two allocations and `6` in
the other four, yielding expected value `(5 + 5 + 6 + 6 + 6 + 6) / 6 = 17 / 3 < 6 = PROP`. -/
theorem theorem_three_agents_approx_identical_failure :
    let w : Fin 5 → ℝ := ![4, 2, 6, 5, 1]
    let v : Set (Fin 5) → ℝ := finWeightVal w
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
  have hv := finWeightVal_isAdditive w
  have hnn := finWeightVal_isNonneg (w := w) fun g ↦ by fin_cases g <;> simp [w]
  have hvM : v Set.univ = 18 := by
    simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_five, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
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
  have he0 : v (Pexact 0) = 6 := by
    simp only [v, finWeightVal_eq_sum, Pexact, tripleAlloc_zero, Fin.sum_univ_five, w,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have he1 : v (Pexact 1) = 6 := by
    simp only [v, Pexact, tripleAlloc_one, finWeightVal_singleton, w, Matrix.cons_val]
  have he2 : v (Pexact 2) = 6 := by
    simp only [v, finWeightVal_eq_sum, Pexact, tripleAlloc_two, Fin.sum_univ_five, w,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val]
    norm_num
  have ha0 : v (Papprox 0) = 7 := by
    simp only [v, finWeightVal_eq_sum, Papprox, tripleAlloc_zero, Fin.sum_univ_five, w,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have ha1 : v (Papprox 1) = 6 := by
    simp only [v, Papprox, tripleAlloc_one, finWeightVal_singleton, w, Matrix.cons_val]
  have ha2 : v (Papprox 2) = 5 := by
    simp only [v, finWeightVal_eq_sum, Papprox, tripleAlloc_two, Fin.sum_univ_five, w,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have hmms : mmsVal (Set.univ : Set (Fin 5)) 3 v = 6 := by
    apply le_antisymm
    · linarith [mmsVal_le_propShare Set.finite_univ 3 hv]
    · refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hPe)
      rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j <;> simp [he0, he1, he2]
  refine ⟨hv, hnn, hmms, hprop, hPe, hPa, ?_, by rw [hprop, he0, he1, he2, ha2]; norm_num⟩
  rw [hmms, GameTheory.le_bundleMin_iff]
  intro j; fin_cases j
  · simp only [Fin.zero_eta, ha0]; norm_num
  · simp only [Fin.mk_one, ha1]; norm_num
  · simp only [Fin.reduceFinMk, ha2]; norm_num

private lemma mxs_combine_alloc {M : Set α} {n k : ℕ} (hk : k < n)
    {B : Fin k → Set α} (hBM : ∀ r, B r ⊆ M) (hBdisj : Pairwise (Function.onFun Disjoint B))
    {Q : Fin (n - k) → Set α} (hQ_alloc : GameTheory.IsAllocationOn (M \ ⋃ r, B r) Q) :
    GameTheory.IsAllocationOn M (fun j : Fin n ↦
      if hj : j.val < k then B ⟨j.val, hj⟩ else Q ⟨j.val - k, by omega⟩) := by
  rw [GameTheory.isAllocationOn_iff]
  refine ⟨fun j ↦ by split_ifs with hj; exacts [hBM _, (hQ_alloc.subset _).trans Set.sdiff_subset],
    ?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hjx⟩
      split_ifs at hjx with hj
      · exact hBM _ hjx
      · exact (hQ_alloc.subset _ hjx).1
    · intro hxM
      by_cases hxU : x ∈ ⋃ r, B r
      · rcases Set.mem_iUnion.mp hxU with ⟨r, hrx⟩
        exact ⟨⟨r.val, r.isLt.trans hk⟩, by simp [r.isLt, hrx]⟩
      · have hxR : x ∈ M \ ⋃ r, B r := ⟨hxM, hxU⟩
        rw [← hQ_alloc.iUnion_eq] at hxR
        rcases Set.mem_iUnion.mp hxR with ⟨t, htx⟩
        refine ⟨⟨k + t.val, by omega⟩, ?_⟩
        have hnot : ¬ (k + t.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : k + t.val - k = t.val := by omega
        simpa [hsub] using htx
  · intro a b hab; dsimp only [Function.onFun]
    split_ifs with ha hb hb
    · exact hBdisj fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
    · exact Set.disjoint_left.mpr fun x hxa hxb ↦
        (hQ_alloc.subset _ hxb).2 (Set.mem_iUnion.mpr ⟨⟨a.val, ha⟩, hxa⟩)
    · exact Set.disjoint_left.mpr fun x hxa hxb ↦
        (hQ_alloc.subset _ hxa).2 (Set.mem_iUnion.mpr ⟨⟨b.val, hb⟩, hxb⟩)
    · exact hQ_alloc.disjoint fun h ↦
        hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))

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
  have hRfin : R.Finite := hM.subset Set.sdiff_subset
  have hnnR : GameTheory.IsNonnegOn R v :=
    GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn g hg.1
  have : NeZero (n - k) := ⟨Nat.sub_ne_zero_of_lt hk⟩
  obtain ⟨Q0, hQ0⟩ := allocs_nonempty (ι := Fin (n - k)) R
  let Q := realloc hRfin v Q0
  have hQ_alloc := realloc_isAllocationOn hRfin v (mem_allocs_iff.mp hQ0)
  have hQ_efx :=
    realloc_isEFXSatisfied hRfin (hv.mono Set.sdiff_subset) hnnR (mem_allocs_iff.mp hQ0)
  refine ⟨Q, hQ_alloc, fun s ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let Z : Fin n → Set α := fun j ↦
    if hj : j.val < k then B ⟨j.val, hj⟩ else Q ⟨j.val - k, by omega⟩
  have hZ_alloc : GameTheory.IsAllocationOn M Z := mxs_combine_alloc hk hBM hBdisj hQ_alloc
  let jS : Fin n := ⟨k + s.val, by omega⟩
  have hjS_eq : Z jS = Q s := by
    have hnot : ¬ (k + s.val < k) := by omega
    simp only [Z, jS, hnot, ↓reduceDIte]
    exact congrArg Q (Fin.ext (by dsimp only []; omega))
  let I : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val < k ∨ j = jS
  have hjS_mem : jS ∈ I := by simp [I]
  obtain ⟨jStar, hjStar_mem, hjStar_max⟩ :=
    Finset.exists_max_image I (fun j ↦ v (Z j)) ⟨jS, hjS_mem⟩
  have hI_lt : ∀ j ∈ I, v (Z j) < mxsVal M n v i := fun j hj ↦ by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with hjk | rfl
    · simp only [Z, hjk, ↓reduceDIte]; exact hBlt _
    · rw [hjS_eq]; exact hlt
  have hjStar_efx : IsEFXSatisfied v Z jStar := by
    rw [isEFXSatisfied_iff]; intro j' hj'
    by_cases hj'I : j' ∈ I
    · exact efxDominates_of_le hM hv hnn (hZ_alloc.subset j') (hjStar_max j' hj'I)
    · have hj'_not_lt : ¬ j'.val < k := fun h ↦ hj'I (by simp [I, h])
      have hj'_ne_jS : j' ≠ jS := fun h ↦ hj'I (by simp [I, h])
      let s' : Fin (n - k) := ⟨j'.val - k, by omega⟩
      have hZj' : Z j' = Q s' := by simp [Z, hj'_not_lt, s']
      have hs'_ne : s' ≠ s := fun h ↦ hj'_ne_jS (Fin.ext (by
        have := congrArg Fin.val h; dsimp [s', jS] at this ⊢; omega))
      have hdom_s := (isEFXSatisfied_iff.mp (hQ_efx s)) s' hs'_ne
      have hle_star : v (Q s) ≤ v (Z jStar) := by rw [← hjS_eq]; exact hjStar_max jS hjS_mem
      rw [efxDominates_iff] at hdom_s ⊢
      intro g hg; rw [hZj'] at hg ⊢; exact (hdom_s g hg).trans hle_star
  let e : Fin n ≃ Fin n := Equiv.swap i jStar
  have hZe_efx : IsEFXSatisfied v (Z ∘ e) i := by
    rw [isEFXSatisfied_iff]; intro r hr
    simpa [e] using (isEFXSatisfied_iff.mp hjStar_efx) (e r)
      (fun h ↦ hr (e.injective (by simp [e, h])))
  have hmxs_le := mxsVal_le_of_efx hM (isAllocationOn_comp_equiv hZ_alloc e) hZe_efx
  have hZei : (Z ∘ e) i = Z jStar := by simp [e]
  rw [hZei] at hmxs_le; linarith [hI_lt jStar hjStar_mem]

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
  simpa using residualSelfFeasible_le_of_repartition hM hABC (δ := 0) (by norm_num)
    (by simp) ht hmaxBC (by simpa using hmaxMMS)

private lemma rmms_gt_feasible :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    IsResidualSelfFeasible (Set.univ : Set (Fin 3)) 3 (finWeightVal w) 1 := by
  intro w
  set v := finWeightVal w
  have hv : GameTheory.IsAdditiveOn Set.univ v := finWeightVal_isAdditive w
  have hnn : GameTheory.IsNonnegOn Set.univ v :=
    finWeightVal_isNonneg (w := w) fun g ↦ by fin_cases g <;> simp [w]
  have hvM : v Set.univ = 3 := by
    simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_three, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsingle : ∀ g : Fin 3, v {g} = 1 := fun g ↦ by
    simp only [v, finWeightVal_singleton]; fin_cases g <;> simp [w]
  rw [isResidualSelfFeasible_iff]
  intro k hk B _ _ hBlt
  have hBempty : ∀ r : Fin k, B r = ∅ := fun r ↦ by
    by_contra hne
    obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hge := hv.mono_of_isNonnegOn hnn (Set.singleton_subset_iff.mpr hg) (Set.subset_univ _)
      (Set.toFinite (B r))
    rw [hsingle g] at hge; linarith [hBlt r]
  have hdiff : (Set.univ : Set (Fin 3)) \ ⋃ r, B r = Set.univ := by simp [hBempty]
  rw [hdiff]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨fun s : Fin 3 ↦ {s}, ?_, fun s ↦ by dsimp only []; rw [hsingle s]⟩
    rw [GameTheory.isAllocationOn_iff]
    exact ⟨fun _ ↦ Set.subset_univ _, by ext x; simp, fun _ _ hab ↦ Set.disjoint_singleton.mpr hab⟩
  · refine ⟨pairAlloc {0} {1, 2}, ?_, fun s ↦ ?_⟩
    · rw [isAllocationOn_pairAlloc_iff]
      exact ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
    · fin_cases s
      · simp only [Fin.zero_eta, pairAlloc_zero, hsingle 0]; norm_num
      · have h12 : v ({1, 2} : Set (Fin 3)) = 2 := by
          simp only [v, finWeightVal_eq_sum, Fin.sum_univ_three, w, Set.mem_insert_iff,
            Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
            Matrix.cons_val_one, Matrix.cons_val]
          norm_num
        simp only [Fin.mk_one, pairAlloc_one, h12]; norm_num
  · refine ⟨fun _ : Fin 1 ↦ Set.univ, ?_, fun _ ↦ by dsimp only []; rw [hvM]; norm_num⟩
    rw [GameTheory.isAllocationOn_iff]
    exact ⟨fun _ ↦ Set.Subset.rfl, by ext x; simp,
      fun a b hab ↦ (hab (Fin.ext (by omega))).elim⟩

/-- Appendix F.2 (`sec:RMMS-910MMS`), Part 1:
With 3 agents and 3 items of values `(1, 1, 1)`, `RMMS = MMS = 1 > 9 / 10 = (9 / 10) * MMS`. -/
theorem theorem_rmms_gt_nine_tenths_mms :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let v : Set (Fin 3) → ℝ := finWeightVal w
    mmsVal (Set.univ : Set (Fin 3)) 3 v = 1 ∧
    rmmsVal (Set.univ : Set (Fin 3)) 3 v = 1 ∧
    (9 / 10 : ℝ) * mmsVal (Set.univ : Set (Fin 3)) 3 v <
      rmmsVal (Set.univ : Set (Fin 3)) 3 v := by
  intro w v
  have hv := finWeightVal_isAdditive w
  have hnn := finWeightVal_isNonneg (w := w) fun g ↦ by fin_cases g <;> simp [w]
  have hvM : v Set.univ = 3 := by
    simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_three, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsingle : ∀ g : Fin 3, v {g} = 1 := fun g ↦ by
    simp only [v, finWeightVal_singleton]; fin_cases g <;> simp [w]
  have hmms : mmsVal (Set.univ : Set (Fin 3)) 3 v = 1 := by
    apply le_antisymm
    · have hle : mmsVal (Set.univ : Set (Fin 3)) 3 v ≤ propShare (Set.univ : Set (Fin 3)) 3 v :=
        mmsVal_le_propShare Set.finite_univ 3 hv
      rw [propShare_def, hvM] at hle; linarith
    · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 3)) (fun i ↦ {i}) := by
        rw [GameTheory.isAllocationOn_iff]
        exact ⟨fun _ ↦ Set.subset_univ _, by ext x; simp,
          fun _ _ hab ↦ Set.disjoint_singleton.mpr hab⟩
      refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
      rw [GameTheory.le_bundleMin_iff]; intro i; rw [hsingle i]
  have hrmms_eq : rmmsVal (Set.univ : Set (Fin 3)) 3 v = 1 :=
    le_antisymm (hmms ▸ rmmsVal_le_mmsVal Set.finite_univ 3 hv hnn)
      (le_rmmsVal_of_isResidualSelfFeasible Set.finite_univ rmms_gt_feasible)
  exact ⟨hmms, hrmms_eq, by rw [hmms, hrmms_eq]; norm_num⟩

private lemma rmms_lt_mms_eq :
    let w : Fin 11 → ℝ := ![7, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1]
    mmsVal (Set.univ : Set (Fin 11)) 3 (finWeightVal w) = 10 := by
  intro w
  set v := finWeightVal w
  have hv : GameTheory.IsAdditiveOn Set.univ v := finWeightVal_isAdditive w
  have hsum11 : ∀ f : Fin 11 → ℝ, ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f ↦ by
    simp [Fin.sum_univ_succ, add_assoc]
  have hvM : v Set.univ = 30 := by
    simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, hsum11, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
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
      simp only [v, finWeightVal_eq_sum, hsum11, w, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val]
      norm_num
    have h1 : v ({1, 6, 7, 8} : Set (Fin 11)) = 10 := by
      simp only [v, finWeightVal_eq_sum, hsum11, w, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have h2 : v ({2, 9, 10} : Set (Fin 11)) = 10 := by
      simp only [v, finWeightVal_eq_sum, hsum11, w, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, Matrix.cons_val]
      norm_num
    rw [h0, h1, h2]; norm_num

private lemma two_part_of_three_has_small_bundle {Q : Fin 2 → Set (Fin 11)}
    (hQ : GameTheory.IsAllocationOn ({0, 1, 2} : Set (Fin 11)) Q) :
    ∃ (s : Fin 2) (x : Fin 11), x ∈ ({0, 1, 2} : Set (Fin 11)) ∧ Q s ⊆ {x} := by
  classical
  have hfin : ∀ s, (Q s).Finite := fun s ↦ Set.toFinite _
  have hsum : (hfin 0).toFinset.card + (hfin 1).toFinset.card = 3 := by
    have hdisj : Disjoint (hfin 0).toFinset (hfin 1).toFinset :=
      Finset.disjoint_left.mpr fun x h0 h1 ↦ Set.disjoint_left.mp (hQ.disjoint (by decide))
        ((Set.Finite.mem_toFinset _).mp h0) ((Set.Finite.mem_toFinset _).mp h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : (hfin 0).toFinset ∪ (hfin 1).toFinset = ({0, 1, 2} : Finset (Fin 11)) := by
      ext x
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have h : x ∈ ({0, 1, 2} : Set (Fin 11)) :=
          hx.elim (fun h0 ↦ hQ.subset 0 h0) (fun h1 ↦ hQ.subset 1 h1)
        simpa using h
      · intro hx
        have hx' : x ∈ ({0, 1, 2} : Set (Fin 11)) := by simpa using hx
        rw [← hQ.iUnion_eq] at hx'
        rcases Set.mem_iUnion.mp hx' with ⟨s, hs⟩
        fin_cases s; exacts [Or.inl hs, Or.inr hs]
    rw [hu]; decide
  have hex : ∃ s : Fin 2, (hfin s).toFinset.card ≤ 1 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; omega
  obtain ⟨s, hs⟩ := hex
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
  · refine ⟨s, 0, by simp, fun y hy ↦ ?_⟩
    have hemp := Finset.card_eq_zero.mp h0
    have hy' : y ∈ (hfin s).toFinset := (Set.Finite.mem_toFinset _).mpr hy
    rw [hemp] at hy'; exact (Finset.notMem_empty y hy').elim
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxQ : x ∈ Q s :=
      (Set.Finite.mem_toFinset _).mp (by rw [hx]; exact Finset.mem_singleton_self x)
    refine ⟨s, x, hQ.subset s hxQ, fun y hy ↦ ?_⟩
    have hy' : y ∈ (hfin s).toFinset := (Set.Finite.mem_toFinset _).mpr hy
    rw [hx, Finset.mem_singleton] at hy'; exact hy'

/-- Appendix F.2 (`sec:RMMS-910MMS`), Part 2:
On the 11-good instance `(7, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1)`, `MMS(v, 3) = 10`, yet
`RMMS(v, 3) < 9 = (9 / 10) * MMS(v, 3)` (removing `{3, ..., 10}` of value `8 < 9` leaves
`{0, 1, 2}` of values `(7, 7, 8)`, which has no 2-partition with both bundles `≥ 9`). -/
theorem theorem_rmms_lt_nine_tenths_mms :
    let w : Fin 11 → ℝ := ![7, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1]
    let v : Set (Fin 11) → ℝ := finWeightVal w
    mmsVal (Set.univ : Set (Fin 11)) 3 v = 10 ∧
    rmmsVal (Set.univ : Set (Fin 11)) 3 v <
      (9 / 10 : ℝ) * mmsVal (Set.univ : Set (Fin 11)) 3 v := by
  intro w v
  have hv := finWeightVal_isAdditive w
  have hnn := finWeightVal_isNonneg (w := w) fun g ↦ by fin_cases g <;> simp [w]
  have hmms : mmsVal (Set.univ : Set (Fin 11)) 3 v = 10 := rmms_lt_mms_eq
  refine ⟨hmms, rmmsVal_lt_of_not_isResidualSelfFeasible Set.finite_univ 3 hv hnn ?_⟩
  rw [hmms]; intro hrmms
  let B : Set (Fin 11) := {3, 4, 5, 6, 7, 8, 9, 10}
  have hsum11 : ∀ f : Fin 11 → ℝ, ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f ↦ by
    simp [Fin.sum_univ_succ, add_assoc]
  have hvB : finWeightVal w B = 8 := by
    simp only [finWeightVal_eq_sum, B, hsum11, w, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, Matrix.cons_val]
    norm_num
  obtain ⟨Q, hQ, hQ9⟩ := (isResidualSelfFeasible_iff.mp hrmms) 1 (by decide) (fun _ ↦ B)
    (fun _ ↦ Set.subset_univ _) (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
    (fun _ ↦ by rw [hvB]; norm_num)
  have hrem : (Set.univ : Set (Fin 11)) \ ⋃ _ : Fin 1, B = {0, 1, 2} := by
    ext x; fin_cases x <;> simp [B]
  rw [hrem] at hQ
  obtain ⟨s, x, hx, hsub⟩ := two_part_of_three_has_small_bundle hQ
  have hle := hv.mono_of_isNonnegOn hnn hsub (Set.subset_univ _) (Set.finite_singleton x)
  rw [finWeightVal_singleton] at hle
  have hwx : w x ≤ 8 := by rcases hx with rfl | rfl | rfl <;> norm_num [w]
  linarith [hQ9 s]

end TightnessAndRMMS

end Papers.arxiv_2602_14668
