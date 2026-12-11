/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import PaperLib.Optimization.GameTheory.FairDivision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The 9/10-MMS Bound via Coarse Atomic 2-Repartitions

Proves the combinatorial core of Lemma 3.6 (`lem:val-910-mms`) from
*Near-Optimal Best-of-Both-Worlds Fairness for Few Agents* (arXiv:2602.14668v2)
directly from first principles (following the coarse atomic partial search analysis
of Feige–Norkin 2022): for any 3-partition `(A, B, C)` of `M` with `v(A) ≥ v(B), v(C)`,
at least one of `A ∪ B` and `A ∪ C` admits a 2-partition with minimum bundle value at least
`(9 / 10) * MMS(v, 3)`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

section CoarseAtomicCore

private lemma split6_or {x0 x1 x2 x3 x4 x5 t : ℝ}
    (h : ∀ f : Fin 6 → Bool,
      (∑ i : Fin 6, if f i then (![x0, x1, x2, x3, x4, x5] : Fin 6 → ℝ) i else 0) < t ∨
      (∑ i : Fin 6, if !f i then (![x0, x1, x2, x3, x4, x5] : Fin 6 → ℝ) i else 0) < t)
    (b0 b1 b2 b3 b4 b5 : Bool) :
    ((if b0 then x0 else 0) + (if b1 then x1 else 0) + (if b2 then x2 else 0) +
     (if b3 then x3 else 0) + (if b4 then x4 else 0) + (if b5 then x5 else 0) < t) ∨
    ((if !b0 then x0 else 0) + (if !b1 then x1 else 0) + (if !b2 then x2 else 0) +
     (if !b3 then x3 else 0) + (if !b4 then x4 else 0) + (if !b5 then x5 else 0) < t) := by
  have h0 := h ![b0, b1, b2, b3, b4, b5]
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
  exact h0

/-- Pure linear-algebraic core of the 9/10-MMS bound over a `3 × 3` matrix of nonnegative
intersection values `a_i, b_i, c_i` with `a_i + b_i + c_i ≥ m` and `a_0 ≥ a_1 ≥ a_2`. -/
private lemma coarse_atomic_nine_tenths_ordered
    {a0 a1 a2 b0 b1 b2 c0 c1 c2 m : ℝ}
    (ha0 : 0 ≤ a0) (_ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hm0 : m ≤ a0 + b0 + c0) (hm1 : m ≤ a1 + b1 + c1) (hm2 : m ≤ a2 + b2 + c2)
    (hA01 : a1 ≤ a0) (hA12 : a2 ≤ a1)
    (hBsum : b0 + b1 + b2 < (9 / 10 : ℝ) * m)
    (hCsum : c0 + c1 + c2 < (9 / 10 : ℝ) * m)
    (hB : ∀ f : Fin 6 → Bool,
      (∑ i : Fin 6, if f i then (![a0, a1, a2, b0, b1, b2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m ∨
      (∑ i : Fin 6, if !f i then (![a0, a1, a2, b0, b1, b2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m)
    (hC : ∀ f : Fin 6 → Bool,
      (∑ i : Fin 6, if f i then (![a0, a1, a2, c0, c1, c2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m ∨
      (∑ i : Fin 6, if !f i then (![a0, a1, a2, c0, c1, c2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m) :
    False := by
  -- Helper shorthand for instantiating a coarse 2-split of `A ∪ B` or `A ∪ C`.
  have sB := fun b0 b1 b2 b3 b4 b5 ↦ split6_or hB b0 b1 b2 b3 b4 b5
  have sC := fun b0 b1 b2 b3 b4 b5 ↦ split6_or hC b0 b1 b2 b3 b4 b5
  -- Split 1: AB:[0] => [a0] vs [a1 + a2 + b0 + b1 + b2]
  have h1 := sB true false false false false false
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
    add_zero, zero_add] at h1
  rcases h1 with h1L | h1R
  · -- Split 2: AB:[0,1,3,4] => [a0 + a1 + b0 + b1] vs [a2 + b2]
    have h2 := sB true true false true true false
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
      add_zero, zero_add] at h2
    rcases h2 with h2L | h2R
    · linarith
    · -- Split 3: AC:[0,1,6,7] => [a0 + a1 + c0 + c1] vs [a2 + c2]
      have h3 := sC true true false true true false
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
        add_zero, zero_add] at h3
      rcases h3 with h3L | h3R
      · linarith
      · -- Split 4: AC:[1,7] => [a1 + c1] vs [a0 + a2 + c0 + c2]
        have h4 := sC false true false false true false
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
          add_zero, zero_add] at h4
        rcases h4 with h4L | h4R
        · -- Split 5: AC:[0,6] => [a0 + c0] vs [a1 + a2 + c1 + c2]
          have h5 := sC true false false true false false
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
            add_zero, zero_add] at h5
          rcases h5 with h5L | h5R
          · -- Split 6: AB:[1,2] => [a1 + a2] vs [a0 + b0 + b1 + b2]
            have h6 := sB false true true false false false
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
              add_zero, zero_add] at h6
            rcases h6 with h6L | h6R
            · -- Split 7: AB:[0,3] => [a0 + b0] vs [a1 + a2 + b1 + b2]
              have h7 := sB true false false true false false
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                add_zero, zero_add] at h7
              rcases h7 with h7L | h7R
              · -- Split 8: AB:[1,4] => [a1 + b1] vs [a0 + a2 + b0 + b2]
                have h8 := sB false true false false true false
                simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                  add_zero, zero_add] at h8
                rcases h8 with h8L | h8R
                · -- Split 9: AC:[2,6,7] => [a2 + c0 + c1] vs [a0 + a1 + c2]
                  have h9 := sC false false true true true false
                  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                    add_zero, zero_add] at h9
                  rcases h9 with h9L | h9R
                  · -- Split 10: AC:[1,2,6] => [a1 + a2 + c0] vs [a0 + c1 + c2]
                    have h10 := sC false true true true false false
                    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                      add_zero, zero_add] at h10
                    rcases h10 with h10L | h10R
                    · -- Split 11: AB:[0,1,3] => [a0 + a1 + b0] vs [a2 + b1 + b2]
                      have h11 := sB true true false true false false
                      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                        add_zero, zero_add] at h11
                      rcases h11 with h11L | h11R
                      · linarith
                      · -- Split 12: AC:[0,2,6] => [a0 + a2 + c0] vs [a1 + c1 + c2]
                        have h12 := sC true false true true false false
                        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                          add_zero, zero_add] at h12
                        rcases h12 with h12L | h12R
                        · -- Split 13: AC:[1,6,7] => [a1 + c0 + c1] vs [a0 + a2 + c2]
                          have h13 := sC false true false true true false
                          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                            add_zero, zero_add] at h13
                          rcases h13 with h13L | h13R
                          · -- Split 14: AB:[0,3,4] => [a0 + b0 + b1] vs [a1 + a2 + b2]
                            have h14 := sB true false false true true false
                            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
                              Bool.not_false, add_zero, zero_add] at h14
                            rcases h14 with h14L | h14R
                            · linarith
                            · -- Split 15: AB:[0,2,4] => [a0 + a2 + b1] vs [a1 + b0 + b2]
                              have h15 := sB true false true false true false
                              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
                                Bool.not_false, add_zero, zero_add] at h15
                              rcases h15 with h15L | h15R
                              · linarith
                              · -- Split 16: AC:[0,2,6,7] => [a0 + a2 + c0 + c1] vs [a1 + c2]
                                have h16 := sC true false true true true false
                                simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
                                  Bool.not_false, add_zero, zero_add] at h16
                                rcases h16 with h16L | h16R
                                · linarith
                                · linarith
                          · linarith
                        · linarith
                    · -- Split 17: AB:[0,1,3] => [a0 + a1 + b0] vs [a2 + b1 + b2]
                      have h17 := sB true true false true false false
                      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.not_false,
                        add_zero, zero_add] at h17
                      rcases h17 with h17L | h17R
                      · linarith
                      · linarith
                  · linarith
                · linarith
              · linarith
            · linarith
          · linarith
        · linarith
  · linarith

/-- Helper: given 6 pairwise disjoint subsets `U : Fin 6 → Set α` whose union is `S`, any Boolean
mask `f : Fin 6 → Bool` induces a 2-allocation of `S` whose bundle values are the masked sums. -/
private lemma exists_pairAlloc_of_six_blocks {α : Type*} {S : Set α} (hS : S.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn S v)
    {U : Fin 6 → Set α} (hU : GameTheory.IsAllocationOn S U) (f : Fin 6 → Bool) :
    ∃ (X Y : Set α), GameTheory.IsAllocationOn S (pairAlloc X Y) ∧
      v X = ∑ i : Fin 6, (if f i then v (U i) else 0) ∧
      v Y = ∑ i : Fin 6, (if !f i then v (U i) else 0) := by
  let X : Set α := ⋃ i : Fin 6, if f i then U i else ∅
  let Y : Set α := ⋃ i : Fin 6, if !f i then U i else ∅
  have hXsub : ∀ i : Fin 6, (if f i then U i else ∅) ⊆ S := by
    intro i; split_ifs
    · exact hU.subset i
    · exact Set.empty_subset _
  have hYsub : ∀ i : Fin 6, (if !f i then U i else ∅) ⊆ S := by
    intro i; split_ifs
    · exact hU.subset i
    · exact Set.empty_subset _
  have hXfin : ∀ i : Fin 6, (if f i then U i else ∅).Finite := by
    intro i; split_ifs
    · exact hU.finite hS i
    · exact Set.finite_empty
  have hYfin : ∀ i : Fin 6, (if !f i then U i else ∅).Finite := by
    intro i; split_ifs
    · exact hU.finite hS i
    · exact Set.finite_empty
  have hXdisj : Pairwise (Function.onFun Disjoint fun i : Fin 6 ↦ if f i then U i else ∅) := by
    intro i j hij
    dsimp only [Function.onFun]
    split_ifs <;> simp [hU.disjoint hij]
  have hYdisj : Pairwise (Function.onFun Disjoint fun i : Fin 6 ↦ if !f i then U i else ∅) := by
    intro i j hij
    dsimp only [Function.onFun]
    split_ifs <;> simp [hU.disjoint hij]
  have hXY_union : X ∪ Y = S := by
    rw [← hU.iUnion_eq]
    ext x
    simp only [X, Y, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · split_ifs at hi
        · exact ⟨i, hi⟩
        · exact hi.elim
      · split_ifs at hi
        · exact ⟨i, hi⟩
        · exact hi.elim
    · rintro ⟨i, hi⟩
      cases hfi : f i
      · exact Or.inr ⟨i, by simp [hfi, hi]⟩
      · exact Or.inl ⟨i, by simp [hfi, hi]⟩
  have hXY_disj : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      cases hfi : f i <;> simp [hfi] at hi hj
    · split_ifs at hi hj
      · exact Set.disjoint_left.mp (hU.disjoint hij) hi hj
      · exact hj.elim
      · exact hi.elim
      · exact hi.elim
  refine ⟨X, Y, isAllocationOn_pairAlloc_iff.mpr ⟨hXY_union, hXY_disj⟩, ?_, ?_⟩
  · rw [hv.sum_partition hXsub hXfin hXdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hv.empty]
  · rw [hv.sum_partition hYsub hYfin hYdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hv.empty]

/-- Helper: intersections of a 3-allocation `Q` with `A ∪ B` form a 6-allocation of `A ∪ B`. -/
private lemma six_blocks_alloc {α : Type*} {M A B : Set α}
    {Q : Fin 3 → Set α} (hQ : GameTheory.IsAllocationOn M Q)
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : Disjoint A B) :
    GameTheory.IsAllocationOn (A ∪ B)
      (![Q 0 ∩ A, Q 1 ∩ A, Q 2 ∩ A, Q 0 ∩ B, Q 1 ∩ B, Q 2 ∩ B] : Fin 6 → Set α) := by
  rw [GameTheory.isAllocationOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Set.inter_subset_right.trans Set.subset_union_left
    · exact Set.inter_subset_right.trans Set.subset_union_left
    · exact Set.inter_subset_right.trans Set.subset_union_left
    · exact Set.inter_subset_right.trans Set.subset_union_right
    · exact Set.inter_subset_right.trans Set.subset_union_right
    · exact Set.inter_subset_right.trans Set.subset_union_right
  · ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi.2
      · exact Or.inl hi.2
      · exact Or.inl hi.2
      · exact Or.inr hi.2
      · exact Or.inr hi.2
      · exact Or.inr hi.2
    · intro hx
      have hxM : x ∈ M := hx.elim (fun h ↦ hAM h) (fun h ↦ hBM h)
      have hxQ : x ∈ ⋃ i, Q i := hQ.iUnion_eq.symm ▸ hxM
      rcases Set.mem_iUnion.mp hxQ with ⟨i, hi⟩
      rcases hx with hA | hB
      · fin_cases i
        · exact ⟨0, hi, hA⟩
        · exact ⟨1, hi, hA⟩
        · exact ⟨2, hi, hA⟩
      · fin_cases i
        · exact ⟨3, hi, hB⟩
        · exact ⟨4, hi, hB⟩
        · exact ⟨5, hi, hB⟩
  · intro i j hij
    have h01 := hQ.disjoint (by decide : (0 : Fin 3) ≠ 1)
    have h02 := hQ.disjoint (by decide : (0 : Fin 3) ≠ 2)
    have h12 := hQ.disjoint (by decide : (1 : Fin 3) ≠ 2)
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      dsimp [Function.onFun]
    all_goals first
      | exact h01.mono Set.inter_subset_left Set.inter_subset_left
      | exact h01.symm.mono Set.inter_subset_left Set.inter_subset_left
      | exact h02.mono Set.inter_subset_left Set.inter_subset_left
      | exact h02.symm.mono Set.inter_subset_left Set.inter_subset_left
      | exact h12.mono Set.inter_subset_left Set.inter_subset_left
      | exact h12.symm.mono Set.inter_subset_left Set.inter_subset_left
      | exact hAB.mono Set.inter_subset_right Set.inter_subset_right
      | exact hAB.symm.mono Set.inter_subset_right Set.inter_subset_right

/-- Core 9/10-MMS theorem (Feige–Norkin 2022, used in Lemma 3.6 `lem:val-910-mms`):
for any 3-partition `(A, B, C)` of finite `M` with `v(A) ≥ v(B), v(C)`, at least one of
`A ∪ B` and `A ∪ C` has 2-agent MMS at least `(9 / 10) * MMS(v, 3)`. -/
theorem max_mms2_union_ge_nine_tenths_mms3 {α : Type*} {M : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {A B C : Set α} (hP : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    (hAB_le : v B ≤ v A) (hAC_le : v C ≤ v A) :
    (9 / 10 : ℝ) * mmsVal M 3 v ≤ max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) := by
  by_contra hlt
  push Not at hlt
  rw [max_lt_iff] at hlt
  rcases hlt with ⟨hAB_lt, hAC_lt⟩
  obtain ⟨hU, hdisjAB, hdisjAC, hdisjBC⟩ := isAllocationOn_tripleAlloc_iff.mp hP
  have hAM : A ⊆ M := by simpa using hP.subset 0
  have hBM : B ⊆ M := by simpa using hP.subset 1
  have hCM : C ⊆ M := by simpa using hP.subset 2
  have hABM : A ∪ B ⊆ M := Set.union_subset hAM hBM
  have hACM : A ∪ C ⊆ M := Set.union_subset hAM hCM
  have hABfin : (A ∪ B).Finite := hM.subset hABM
  have hACfin : (A ∪ C).Finite := hM.subset hACM
  -- Extract an exact MMS 3-partition `Q₀` of `M`, and sort its 3 bundles by `v (Q_i ∩ A)`.
  obtain ⟨Q₀, hQ₀, hmEq⟩ := exists_mms_partition hM 3 v
  set m := mmsVal M 3 v
  have exists_sorted_Q : ∃ Q : Fin 3 → Set α, GameTheory.IsAllocationOn M Q ∧
      (∀ i, m ≤ v (Q i)) ∧ v (Q 1 ∩ A) ≤ v (Q 0 ∩ A) ∧ v (Q 2 ∩ A) ≤ v (Q 1 ∩ A) := by
    have hQm : ∀ i, m ≤ v (Q₀ i) := fun i ↦ hmEq ▸ GameTheory.bundleMin_le Q₀ v i
    let f : Fin 3 → ℝ := fun i ↦ v (Q₀ i ∩ A)
    have hperm : ∃ e : Fin 3 ≃ Fin 3, f (e 1) ≤ f (e 0) ∧ f (e 2) ≤ f (e 1) := by
      rcases le_total (f 0) (f 1) with h01 | h10
      · rcases le_total (f 1) (f 2) with h12 | h21
        · exact ⟨Equiv.swap 0 2,
            by simpa [Equiv.swap_apply_def] using h12,
            by simpa [Equiv.swap_apply_def] using h01⟩
        · rcases le_total (f 0) (f 2) with h02 | h20
          · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1),
              by simpa [Equiv.swap_apply_def] using h21,
              by simpa [Equiv.swap_apply_def] using h02⟩
          · exact ⟨Equiv.swap 0 1,
              by simpa [Equiv.swap_apply_def] using h01,
              by simpa [Equiv.swap_apply_def] using h20⟩
      · rcases le_total (f 0) (f 2) with h02 | h20
        · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2),
            by simpa [Equiv.swap_apply_def] using h02,
            by simpa [Equiv.swap_apply_def] using h10⟩
        · rcases le_total (f 1) (f 2) with h12 | h21
          · exact ⟨Equiv.swap 1 2,
              by simpa [Equiv.swap_apply_def] using h20,
              by simpa [Equiv.swap_apply_def] using h12⟩
          · exact ⟨Equiv.refl _, by simpa using h10, by simpa using h21⟩
    rcases hperm with ⟨e, he1, he2⟩
    exact ⟨Q₀ ∘ e, isAllocationOn_comp_equiv hQ₀ e, fun i ↦ hQm (e i), he1, he2⟩
  obtain ⟨Q, hQ, hQm, hA01, hA12⟩ := exists_sorted_Q
  let a0 := v (Q 0 ∩ A); let a1 := v (Q 1 ∩ A); let a2 := v (Q 2 ∩ A)
  let b0 := v (Q 0 ∩ B); let b1 := v (Q 1 ∩ B); let b2 := v (Q 2 ∩ B)
  let c0 := v (Q 0 ∩ C); let c1 := v (Q 1 ∩ C); let c2 := v (Q 2 ∩ C)
  have hnn_inter : ∀ (i : Fin 3) (S : Set α), S ⊆ M → 0 ≤ v (Q i ∩ S) := fun i S hSM ↦
    hv.nonneg_of_isNonnegOn hnn (Set.inter_subset_right.trans hSM)
      (hM.subset (Set.inter_subset_right.trans hSM))
  have hrow : ∀ i : Fin 3, v (Q i) = v (Q i ∩ A) + v (Q i ∩ B) + v (Q i ∩ C) := by
    intro i
    have hQi : GameTheory.IsAllocationOn (Q i) (tripleAlloc (Q i ∩ A) (Q i ∩ B) (Q i ∩ C)) := by
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨?_, hdisjAB.mono Set.inter_subset_right Set.inter_subset_right,
        hdisjAC.mono Set.inter_subset_right Set.inter_subset_right,
        hdisjBC.mono Set.inter_subset_right Set.inter_subset_right⟩
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hxM : x ∈ A ∪ B ∪ C := hU ▸ hQ.subset i hx
        rcases hxM with (hA | hB) | hC
        · exact Or.inl (Or.inl ⟨hx, hA⟩)
        · exact Or.inl (Or.inr ⟨hx, hB⟩)
        · exact Or.inr ⟨hx, hC⟩
    have hsum := (hv.mono (hQ.subset i)).sum_of_isAllocationOn hQi (hQ.finite hM i)
    simpa [Fin.sum_univ_three, tripleAlloc_zero, tripleAlloc_one, tripleAlloc_two, add_assoc]
      using hsum
  have hcol : ∀ S : Set α, S ⊆ M → v S = v (Q 0 ∩ S) + v (Q 1 ∩ S) + v (Q 2 ∩ S) := by
    intro S hSM
    have hSalloc : GameTheory.IsAllocationOn S (tripleAlloc (Q 0 ∩ S) (Q 1 ∩ S) (Q 2 ∩ S)) := by
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨?_,
        (hQ.disjoint (by decide : (0 : Fin 3) ≠ 1)).mono
          Set.inter_subset_left Set.inter_subset_left,
        (hQ.disjoint (by decide : (0 : Fin 3) ≠ 2)).mono
          Set.inter_subset_left Set.inter_subset_left,
        (hQ.disjoint (by decide : (1 : Fin 3) ≠ 2)).mono
          Set.inter_subset_left Set.inter_subset_left⟩
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
      · intro hx
        have hxQ : x ∈ ⋃ i, Q i := hQ.iUnion_eq.symm ▸ hSM hx
        rcases Set.mem_iUnion.mp hxQ with ⟨i, hi⟩
        fin_cases i
        · exact Or.inl (Or.inl ⟨hi, hx⟩)
        · exact Or.inl (Or.inr ⟨hi, hx⟩)
        · exact Or.inr ⟨hi, hx⟩
    have hsum := (hv.mono hSM).sum_of_isAllocationOn hSalloc (hM.subset hSM)
    simpa [Fin.sum_univ_three, tripleAlloc_zero, tripleAlloc_one, tripleAlloc_two, add_assoc]
      using hsum
  have hBsum : b0 + b1 + b2 < (9 / 10 : ℝ) * m := by
    have hvB : v B = b0 + b1 + b2 := hcol B hBM
    have hmin : min (v A) (v B) ≤ mmsVal (A ∪ B) 2 v := mmsVal_pair_ge_min hABfin rfl hdisjAB
    rw [min_eq_right hAB_le] at hmin
    linarith
  have hCsum : c0 + c1 + c2 < (9 / 10 : ℝ) * m := by
    have hvC : v C = c0 + c1 + c2 := hcol C hCM
    have hmin : min (v A) (v C) ≤ mmsVal (A ∪ C) 2 v := mmsVal_pair_ge_min hACfin rfl hdisjAC
    rw [min_eq_right hAC_le] at hmin
    linarith
  have hBsplit : ∀ f : Fin 6 → Bool,
      (∑ i : Fin 6, if f i then (![a0, a1, a2, b0, b1, b2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m ∨
      (∑ i : Fin 6, if !f i then (![a0, a1, a2, b0, b1, b2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m := by
    intro f
    have h6 := six_blocks_alloc hQ hAM hBM hdisjAB
    obtain ⟨X, Y, hXY, hXeq, hYeq⟩ := exists_pairAlloc_of_six_blocks hABfin (hv.mono hABM) h6 f
    have hmin : min (v X) (v Y) ≤ mmsVal (A ∪ B) 2 v := by
      rw [← bundleMin_pairAlloc]
      exact bundleMin_le_mmsVal hABfin hXY
    have hlt' : min (v X) (v Y) < (9 / 10 : ℝ) * m := lt_of_le_of_lt hmin hAB_lt
    have hvec : ∀ i : Fin 6,
        v ((![Q 0 ∩ A, Q 1 ∩ A, Q 2 ∩ A, Q 0 ∩ B, Q 1 ∩ B, Q 2 ∩ B] : Fin 6 → Set α) i) =
          (![a0, a1, a2, b0, b1, b2] : Fin 6 → ℝ) i := by
      intro i; fin_cases i <;> rfl
    simp_rw [hvec] at hXeq hYeq
    rw [← hXeq, ← hYeq]
    exact min_lt_iff.mp hlt'
  have hCsplit : ∀ f : Fin 6 → Bool,
      (∑ i : Fin 6, if f i then (![a0, a1, a2, c0, c1, c2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m ∨
      (∑ i : Fin 6, if !f i then (![a0, a1, a2, c0, c1, c2] : Fin 6 → ℝ) i else 0) <
        (9 / 10 : ℝ) * m := by
    intro f
    have h6 := six_blocks_alloc hQ hAM hCM hdisjAC
    obtain ⟨X, Y, hXY, hXeq, hYeq⟩ := exists_pairAlloc_of_six_blocks hACfin (hv.mono hACM) h6 f
    have hmin : min (v X) (v Y) ≤ mmsVal (A ∪ C) 2 v := by
      rw [← bundleMin_pairAlloc]
      exact bundleMin_le_mmsVal hACfin hXY
    have hlt' : min (v X) (v Y) < (9 / 10 : ℝ) * m := lt_of_le_of_lt hmin hAC_lt
    have hvec : ∀ i : Fin 6,
        v ((![Q 0 ∩ A, Q 1 ∩ A, Q 2 ∩ A, Q 0 ∩ C, Q 1 ∩ C, Q 2 ∩ C] : Fin 6 → Set α) i) =
          (![a0, a1, a2, c0, c1, c2] : Fin 6 → ℝ) i := by
      intro i; fin_cases i <;> rfl
    simp_rw [hvec] at hXeq hYeq
    rw [← hXeq, ← hYeq]
    exact min_lt_iff.mp hlt'
  exact coarse_atomic_nine_tenths_ordered
    (hnn_inter 0 A hAM) (hnn_inter 1 A hAM) (hnn_inter 2 A hAM)
    (hnn_inter 0 B hBM) (hnn_inter 1 B hBM) (hnn_inter 2 B hBM)
    (hnn_inter 0 C hCM) (hnn_inter 1 C hCM) (hnn_inter 2 C hCM)
    (by have := hQm 0; linarith [hrow 0])
    (by have := hQm 1; linarith [hrow 1])
    (by have := hQm 2; linarith [hrow 2])
    hA01 hA12 hBsum hCsum hBsplit hCsplit

end CoarseAtomicCore

end Papers.arxiv_2602_14668
