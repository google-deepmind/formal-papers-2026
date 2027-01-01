/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.InitHeaps

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Main-loop subroutines for `GLDAGPartition`

This file implements and verifies the three subroutines called by the contraction loop of
`GLDAGPartition`:
1. `advanceActiveTermCode`: advances the monotone terminal pointer `rCurTerm` (and `rHBase`)
   past all terminals with `remCap[i] = 0`, in `10 * (i₁ - i₀) + 12` instructions.
2. `extractUnusedCode`: pops stale entries from heap `rCurTerm` via `heapPopCode` until either an
   unused vertex `p` is found (`rJ = 1`, `rP = p`) or the heap is empty (`rJ = 0`), in
   `(36 * (Nat.log 2 n + 1) + 28) * (sz₀ - sz₁) + 10` instructions.
3. `contractStepCode`: assigns `part[p] ← t`, marks `used[p] ← 1`, subtracts `weights[p]` from
   `remCap[i]`, decrements `rRem`, and pushes all non-terminal in-neighbours of `p` into heap `i`
   via `pushRevNeighborsCode`, in `(20 * Nat.log 2 n + 24) * revDegOf p + 19` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Subroutine 1: `advanceActiveTermCode` -/

/-- Advance `rCurTerm` (and `rHBase` by `rStride`) until `rCurTerm = k` or
`remCap[rCurTerm] > 0`. -/
@[expose] def advanceActiveTermLoop : Code .standard 40 :=
  ram[
    while rPos = cZero do [
      if rCurTerm < rK then [
        rVal1 ← rRemCapB + rCurTerm;
        rVal2 ← *rVal1;
        if rVal2 = cZero then [
          rCurTerm ← rCurTerm + cOne;
          rHBase ← rHBase + rStride
        ] else [
          rPos ← cOne
        ]
      ] else [
        rPos ← cOne
      ]
    ]
  ]

/-- Wrapper initializing the loop stop flag `rPos ← 0` and running `advanceActiveTermLoop`. -/
@[expose] def advanceActiveTermCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    ⟪advanceActiveTermLoop⟫
  ]

/-- `advanceActiveTermCode` is `rand`-free. -/
theorem isRandFree_advanceActiveTermCode : advanceActiveTermCode.IsRandFree := by decide +kernel

/-- Postcondition of `advanceActiveTermLoop` starting at terminal index `i`. -/
private def AdvanceActiveTermPost (I : WeightedInstance) (w : ℕ) (remCap : List ℕ)
    (i : ℕ) (x : Data 40) : Prop :=
  ∃ (i₁ : ℕ) (y : Data 40),
    i ≤ i₁ ∧ i₁ ≤ I.terminals.length ∧
    ExecWithin w advanceActiveTermLoop x y (10 * (i₁ - i) + 11) ∧
    y.regs rCurTerm = i₁ ∧
    y.regs rHBase = heapDataBase I.n I.terminals.length I.m + i₁ * (I.n + 1) ∧
    (∀ j, j < i₁ → remCap.getD j 0 = 0) ∧
    (i₁ < I.terminals.length → 0 < remCap.getD i₁ 0) ∧
    y.mem = x.mem ∧
    (∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → y.regs r = x.regs r)

/-- Exit case of `advanceActiveTermLoop` when `i = I.terminals.length`. -/
private theorem advanceActiveTerm_exit_end {I : WeightedInstance} {w : ℕ} {remCap : List ℕ}
    {x : Data 40} (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hpre : ∀ j, j < I.terminals.length → remCap.getD j 0 = 0)
    (hpos : x.regs rPos = 0) (hcur : x.regs rCurTerm = I.terminals.length)
    (hhb : x.regs rHBase =
      heapDataBase I.n I.terminals.length I.m + I.terminals.length * (I.n + 1)) :
    AdvanceActiveTermPost I w remCap I.terminals.length x := by
  have hcond : (Cond.eq rPos cZero).Holds x := by
    simp only [Cond.Holds]; rw [hpos, hL.regs_cZero_eq]
  have hres : ∃ y, ExecWithin w advanceActiveTermLoop x y
        (10 * (I.terminals.length - I.terminals.length) + 11) ∧
      y.regs rCurTerm = I.terminals.length ∧
      y.regs rHBase = heapDataBase I.n I.terminals.length I.m + I.terminals.length * (I.n + 1) ∧
      (∀ j, j < I.terminals.length → remCap.getD j 0 = 0) ∧
      (I.terminals.length < I.terminals.length → 0 < remCap.getD I.terminals.length 0) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → y.regs r = x.regs r) := by
    apply WP.exists_execWithin; unfold advanceActiveTermLoop; apply WP.loop_iter hcond
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rK_eq, hcur]
    apply WP.name; intro s₁ hs₁
    have hcond1 : ¬ (Cond.eq rPos cZero).Holds s₁ := by
      simp only [Cond.Holds]; subst hs₁; wram_simp [hL.regs_cZero_eq]
    apply WP.loop_exit hcond1
    refine ⟨by omega, by subst hs₁; wram_simp [hcur], by subst hs₁; wram_simp [hhb],
      hpre, fun hlt => by omega, by subst hs₁; rfl, fun r hr _ _ => by
        have hne : r ≠ rPos := fun h => by rw [h] at hr; exact absurd hr (by decide)
        subst hs₁; simp only [Data.set_regs, Function.update_of_ne hne]⟩
  obtain ⟨y, hy⟩ := hres
  exact ⟨I.terminals.length, y, le_rfl, le_rfl, hy⟩

/-- Advance step of `advanceActiveTermLoop` when `i < k` and `remCap[i] = 0`. -/
private theorem advanceActiveTerm_advance_step {I : WeightedInstance} {w i : ℕ} {remCap : List ℕ}
    {x : Data 40} (hfit : FitsEnvelope I w) (hlt : i < I.terminals.length)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrc : ∀ j, j < I.terminals.length →
      x.mem (remCapBase I.n I.terminals.length I.m + j) = remCap.getD j 0)
    (hpre : ∀ j, j < i → remCap.getD j 0 = 0) (hzero : remCap.getD i 0 = 0)
    (hpos : x.regs rPos = 0) (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hih : ∀ s₁ : Data 40,
      LayoutRegs I.n I.terminals.length I.m s₁ →
      (∀ j, j < I.terminals.length →
        s₁.mem (remCapBase I.n I.terminals.length I.m + j) = remCap.getD j 0) →
      (∀ j, j < i + 1 → remCap.getD j 0 = 0) →
      s₁.regs rPos = 0 → s₁.regs rCurTerm = i + 1 →
      s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + (i + 1) * (I.n + 1) →
      AdvanceActiveTermPost I w remCap (i + 1) s₁) :
    AdvanceActiveTermPost I w remCap i x := by
  have hcond : (Cond.eq rPos cZero).Holds x := by
    simp only [Cond.Holds]; rw [hpos, hL.regs_cZero_eq]
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hf_rc : Fits w (remCapBase I.n I.terminals.length I.m + i) :=
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase]; omega)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by omega)
  have hmul_next : (i + 1) * (I.n + 1) ≤ I.terminals.length * (I.n + 1) :=
    Nat.mul_le_mul_right (I.n + 1) (by omega)
  have hf_hb : Fits w (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) + (I.n + 1)) :=
    hfit.of_le (by have : i * (I.n + 1) + (I.n + 1) = (i + 1) * (I.n + 1) := by ring
                   simp only [topAddr]; omega)
  have hs₁_def : ∃ s₁, ExecWithin w
      (ram[
        if rCurTerm < rK then [
          rVal1 ← rRemCapB + rCurTerm; rVal2 ← *rVal1;
          if rVal2 = cZero then [rCurTerm ← rCurTerm + cOne; rHBase ← rHBase + rStride]
          else [rPos ← cOne]
        ] else [rPos ← cOne]
      ]) x s₁ 7 ∧
      s₁.regs rCurTerm = i + 1 ∧
      s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + (i + 1) * (I.n + 1) ∧
      s₁.regs rPos = 0 ∧ s₁.mem = x.mem ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → s₁.regs r = x.regs r) := by
    apply WP.exists_execWithin
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rK_eq, hL.regs_rRemCapB_eq,
      hL.regs_rStride_eq,
      hcur, hhb, hrc i hlt, hzero]
    refine ⟨by wram_simp, by wram_simp; ring, by wram_simp [hpos], rfl,
      fun r hr hne1 hne2 => by
        have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneV2 : r ≠ rVal2 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        simp only [Data.set_regs, Function.update_of_ne hne2, Function.update_of_ne hne1,
          Function.update_of_ne hneV2, Function.update_of_ne hneV1]⟩
  obtain ⟨s₁, hs₁_ex, hs₁_cur, hs₁_hb, hs₁_pos, hs₁_mem, hs₁_reg⟩ := hs₁_def
  have hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁ := hL.of_eq fun r hr => hs₁_reg r (by omega)
    (fun h => by rw [h] at hr; exact absurd hr (by decide))
    (fun h => by rw [h] at hr; exact absurd hr (by decide))
  have hpre1 : ∀ j, j < i + 1 → remCap.getD j 0 = 0 := fun j hj => by
    by_cases hji : j = i
    · subst hji; exact hzero
    · exact hpre j (by omega)
  obtain ⟨i₁, y, hi1_ge, hi1_le, hy_ex, hy_cur, hy_hb, hy_pre, hy_pos, hy_mem, hy_reg⟩ :=
    hih s₁ hs₁_L (hs₁_mem.symm ▸ hrc) hpre1 hs₁_pos hs₁_cur hs₁_hb
  have hloop : ∃ z, ExecWithin w advanceActiveTermLoop x z (10 * (i₁ - i) + 11) ∧ z = y := by
    apply WP.exists_execWithin; unfold advanceActiveTermLoop; apply WP.loop_iter hcond
    apply WP.of_execWithin hs₁_ex; apply WP.of_execWithin hy_ex; exact ⟨by omega, rfl⟩
  obtain ⟨z, hz_ex, rfl⟩ := hloop
  exact ⟨i₁, z, by omega, hi1_le, hz_ex, hy_cur, hy_hb, hy_pre, hy_pos, hy_mem.trans hs₁_mem,
    fun r hr hne1 hne2 => (hy_reg r hr hne1 hne2).trans (hs₁_reg r hr hne1 hne2)⟩

/-- Stop step of `advanceActiveTermLoop` when `i < k` and `remCap[i] > 0`. -/
private theorem advanceActiveTerm_stop_step {I : WeightedInstance} {w i : ℕ} {remCap : List ℕ}
    {x : Data 40} (hfit : FitsEnvelope I w) (hlt : i < I.terminals.length)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrc : ∀ j, j < I.terminals.length →
      x.mem (remCapBase I.n I.terminals.length I.m + j) = remCap.getD j 0)
    (hpre : ∀ j, j < i → remCap.getD j 0 = 0) (hzero : remCap.getD i 0 ≠ 0)
    (hpos : x.regs rPos = 0) (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1)) :
    AdvanceActiveTermPost I w remCap i x := by
  have hcond : (Cond.eq rPos cZero).Holds x := by
    simp only [Cond.Holds]; rw [hpos, hL.regs_cZero_eq]
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hf_rc : Fits w (remCapBase I.n I.terminals.length I.m + i) :=
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase]; omega)
  have hres : ∃ y, ExecWithin w advanceActiveTermLoop x y (10 * (i - i) + 11) ∧
      y.regs rCurTerm = i ∧
      y.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) ∧
      (∀ j, j < i → remCap.getD j 0 = 0) ∧
      (i < I.terminals.length → 0 < remCap.getD i 0) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → y.regs r = x.regs r) := by
    apply WP.exists_execWithin; unfold advanceActiveTermLoop; apply WP.loop_iter hcond
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rK_eq, hL.regs_rRemCapB_eq, hcur,
      hrc i hlt, hzero]
    apply WP.name; intro s₁ hs₁
    have hcond1 : ¬ (Cond.eq rPos cZero).Holds s₁ := by
      simp only [Cond.Holds]; subst hs₁; wram_simp [hL.regs_cZero_eq]
    apply WP.loop_exit hcond1
    refine ⟨by omega, by subst hs₁; wram_simp [hcur], by subst hs₁; wram_simp [hhb],
      hpre, fun _ => by omega, by subst hs₁; rfl, fun r hr _ _ => by
        have hneP : r ≠ rPos := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneV2 : r ≠ rVal2 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        subst hs₁; simp only [Data.set_regs, Function.update_of_ne hneP,
          Function.update_of_ne hneV2, Function.update_of_ne hneV1]⟩
  obtain ⟨y, hy⟩ := hres
  exact ⟨i, y, le_rfl, Nat.le_of_lt hlt, hy⟩

private theorem advanceActiveTermLoop_spec {I : WeightedInstance} {w : ℕ}
    {remCap : List ℕ} (hfit : FitsEnvelope I w)
    (cnt i : ℕ) (x : Data 40)
    (hcnt : I.terminals.length - i ≤ cnt) (hi_le : i ≤ I.terminals.length)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrc : ∀ j, j < I.terminals.length →
      x.mem (remCapBase I.n I.terminals.length I.m + j) = remCap.getD j 0)
    (hpre : ∀ j, j < i → remCap.getD j 0 = 0)
    (hpos : x.regs rPos = 0)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1)) :
    AdvanceActiveTermPost I w remCap i x := by
  induction cnt generalizing i x with
  | zero =>
    have heq : i = I.terminals.length := by omega
    subst heq; exact advanceActiveTerm_exit_end hL hpre hpos hcur hhb
  | succ cnt ih =>
    by_cases hlt : i < I.terminals.length
    · by_cases hzero : remCap.getD i 0 = 0
      · exact advanceActiveTerm_advance_step hfit hlt hL hrc hpre hzero hpos hcur hhb
          fun s₁ => ih (i + 1) s₁ (by omega) (by omega)
      · exact advanceActiveTerm_stop_step hfit hlt hL hrc hpre hzero hpos hcur hhb
    · have heq : i = I.terminals.length := by omega
      subst heq; exact advanceActiveTerm_exit_end hL hpre hpos hcur hhb

/-- Specification of `advanceActiveTermCode` in `10 * (i₁ - i) + 12` instructions. -/
theorem advanceActiveTermCode_spec {I : WeightedInstance} {w : ℕ}
    {remCap : List ℕ} (hfit : FitsEnvelope I w)
    {i : ℕ} (hi_le : i ≤ I.terminals.length)
    {x : Data 40} (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrc : ∀ j, j < I.terminals.length →
      x.mem (remCapBase I.n I.terminals.length I.m + j) = remCap.getD j 0)
    (hpre : ∀ j, j < i → remCap.getD j 0 = 0)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1)) :
    ∃ (i₁ : ℕ) (y : Data 40),
      i ≤ i₁ ∧ i₁ ≤ I.terminals.length ∧
      ExecWithin w advanceActiveTermCode x y (10 * (i₁ - i) + 12) ∧
      y.regs rCurTerm = i₁ ∧
      y.regs rHBase = heapDataBase I.n I.terminals.length I.m + i₁ * (I.n + 1) ∧
      (∀ j, j < i₁ → remCap.getD j 0 = 0) ∧
      (i₁ < I.terminals.length → 0 < remCap.getD i₁ 0) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → y.regs r = x.regs r) := by
  obtain ⟨i₁, y, hge, hle, hy_ex, hy_cur, hy_hb, hy_pre, hy_pos, hy_mem, hy_reg⟩ :=
    advanceActiveTermLoop_spec hfit (I.terminals.length - i) i (x.set rPos 0) le_rfl hi_le
      (hL.of_eq fun r hr => by wram_simp) hrc hpre (by rw [Data.set_regs_self])
      (by wram_simp [hcur]) (by wram_simp [hhb])
  have hwp : ∃ z, ExecWithin w advanceActiveTermCode x z (10 * (i₁ - i) + 12) ∧ z = y := by
    apply WP.exists_execWithin
    unfold advanceActiveTermCode
    wram_exec [hL.regs_cZero_eq]
    apply WP.of_execWithin hy_ex
    exact ⟨by omega, rfl⟩
  obtain ⟨z, hz_ex, hz_eq⟩ := hwp
  subst hz_eq
  exact ⟨i₁, z, hge, hle, hz_ex, hy_cur, hy_hb, hy_pre, hy_pos, hy_mem,
    fun r hr hne1 hne2 => (hy_reg r hr hne1 hne2).trans (by
      have hneP : r ≠ rPos := fun h => by rw [h] at hr; exact absurd hr (by decide)
      simp only [Data.set_regs, Function.update_of_ne hneP])⟩

/-! ### Subroutine 2: `extractUnusedCode` -/

/-- Pop stale entries from heap `rCurTerm` until either an unused vertex is found (`rJ = 1`,
`rP = p`) or the heap becomes empty (`rJ = 0`). -/
@[expose] def extractUnusedLoop : Code .standard 40 :=
  ram[
    while rJEnd = cZero do [
      rVal1 ← rHeapSzB + rCurTerm;
      rSz ← *rVal1;
      if rSz = cZero then [
        rJEnd ← cOne
      ] else [
        ⟪heapPopCode⟫;
        rVal1 ← rUsedB + rP;
        rVal2 ← *rVal1;
        if rVal2 = cZero then [
          rJ ← cOne;
          rJEnd ← cOne
        ] else [
          rJEnd ← rJEnd
        ]
      ]
    ]
  ]

/-- Wrapper setting `rJ ← 0`, `rJEnd ← 0` and running `extractUnusedLoop`. -/
@[expose] def extractUnusedCode : Code .standard 40 :=
  ram[
    rJ ← cZero;
    rJEnd ← cZero;
    ⟪extractUnusedLoop⟫
  ]

/-- `extractUnusedCode` is `rand`-free. -/
theorem isRandFree_extractUnusedCode : extractUnusedCode.IsRandFree := by decide +kernel

/-- Postcondition of `extractUnusedLoop` starting from heap size `sz`. -/
private def ExtractUnusedPost (I : WeightedInstance) (w i : ℕ)
    (rank : ℕ → ℕ) (used : List Bool) (hSpec : List ℕ) (sz : ℕ) (x : Data 40) : Prop :=
  ∃ (sz₁ : ℕ) (y : Data 40),
    sz₁ ≤ sz ∧
    ExecWithin w extractUnusedLoop x y
      ((36 * (Nat.log 2 I.n + 1) + 28) * (sz - sz₁) + 9) ∧
    y.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz₁ ∧
    totalHeapSize I.n I.terminals.length I.m y.mem + (sz - sz₁) =
      totalHeapSize I.n I.terminals.length I.m x.mem ∧
    (y.regs rJ = 0 ∨ y.regs rJ = 1) ∧
    (y.regs rJ = 0 →
      extractMinUnused rank used hSpec = none ∧
      HeapInv I.n I.terminals.length I.m rank used i hSpec y.mem) ∧
    (y.regs rJ = 1 →
      let p := y.regs rP
      p < I.n ∧ used.getD p true = false ∧
      extractMinUnused rank used hSpec = some p ∧
      HeapInv I.n I.terminals.length I.m rank (used.set p true) i hSpec y.mem) ∧
    (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → y.regs r = x.regs r)

/-- Base case of `extractUnusedLoop` when heap `i` is empty (`sz = 0`). -/
private theorem extractUnused_empty_step {I : WeightedInstance} {w i : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ} {x : Data 40}
    (hfit : FitsEnvelope I w) (hi : i < I.terminals.length)
    (hsz_mem : x.mem (heapSizeBase I.n I.terminals.length I.m + i) = 0)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hheap : HeapInv I.n I.terminals.length I.m rank used i hSpec x.mem)
    (hcur : x.regs rCurTerm = i) (hj0 : x.regs rJ = 0) (hje0 : x.regs rJEnd = 0) :
    ExtractUnusedPost I w i rank used hSpec 0 x := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hf_sz : Fits w (heapSizeBase I.n I.terminals.length I.m + i) :=
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase]; omega)
  have hcond : (Cond.eq rJEnd cZero).Holds x := by
    simp only [Cond.Holds]; rw [hje0, hL.regs_cZero_eq]
  have hres : ∃ y, ExecWithin w extractUnusedLoop x y
        ((36 * (Nat.log 2 I.n + 1) + 28) * (0 - 0) + 9) ∧
      y.mem (heapSizeBase I.n I.terminals.length I.m + i) = 0 ∧
      totalHeapSize I.n I.terminals.length I.m y.mem + (0 - 0) =
        totalHeapSize I.n I.terminals.length I.m x.mem ∧
      (y.regs rJ = 0 ∨ y.regs rJ = 1) ∧
      (y.regs rJ = 0 →
        extractMinUnused rank used hSpec = none ∧
        HeapInv I.n I.terminals.length I.m rank used i hSpec y.mem) ∧
      (y.regs rJ = 1 →
        let p := y.regs rP
        p < I.n ∧ used.getD p true = false ∧
        extractMinUnused rank used hSpec = some p ∧
        HeapInv I.n I.terminals.length I.m rank (used.set p true) i hSpec y.mem) ∧
      (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → y.regs r = x.regs r) := by
    apply WP.exists_execWithin; unfold extractUnusedLoop; apply WP.loop_iter hcond
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rHeapSzB_eq, hcur, hsz_mem]
    apply WP.name; intro s₁ hs₁
    have hcond1 : ¬ (Cond.eq rJEnd cZero).Holds s₁ := by
      simp only [Cond.Holds]; subst hs₁; wram_simp [hL.regs_cZero_eq]
    apply WP.loop_exit hcond1
    refine ⟨by omega, by subst hs₁; exact hsz_mem,
      by subst hs₁; simp only [Data.set_mem, Nat.sub_self, Nat.add_zero],
      .inl (by subst hs₁; wram_simp [hj0]),
      fun _ => ⟨hheap.empty_extractMinUnused hsz_mem, by subst hs₁; exact hheap⟩,
      fun h1 => by
        have h0 : s₁.regs rJ = 0 := by subst hs₁; wram_simp [hj0]
        omega,
      fun _ _ => by subst hs₁; rfl, fun r hr _ hneJE _ => by
        have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneSz : r ≠ rSz := fun h => by rw [h] at hr; exact absurd hr (by decide)
        subst hs₁; simp only [Data.set_regs, Function.update_of_ne hneJE,
          Function.update_of_ne hneSz, Function.update_of_ne hneV1]⟩
  obtain ⟨y, hy⟩ := hres
  exact ⟨0, y, le_rfl, hy⟩

/-- Found-unused branch of `extractUnusedLoop` after popping an unused root `p`. -/
private theorem extractUnused_found_step {I : WeightedInstance} {w i sz p : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ} {x s₂ : Data 40}
    (hf_sz : Fits w (heapSizeBase I.n I.terminals.length I.m + i))
    (hf_u : Fits w (usedBase I.n I.terminals.length I.m + p))
    (hp_lt : p < I.n) (hup : used.getD p true = false)
    (hsz_mem : x.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz + 1)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hcur : x.regs rCurTerm = i) (hje0 : x.regs rJEnd = 0)
    (hs₂_ex : ExecWithin w heapPopCode
      ((x.set rVal1 (heapSizeBase I.n I.terminals.length I.m + i)).set rSz (sz + 1)) s₂
      (36 * (Nat.log 2 I.n + 1) + 16))
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂)
    (hs₂_p : s₂.regs rP = p) (hs₂_sz : s₂.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz)
    (hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem + 1 =
      totalHeapSize I.n I.terminals.length I.m x.mem)
    (hup_mem : s₂.mem (usedBase I.n I.terminals.length I.m + p) = 0)
    (hpop_min : extractMinUnused rank used hSpec = some p)
    (hpop_heap : HeapInv I.n I.terminals.length I.m rank (used.set p true) i hSpec s₂.mem)
    (hs₂_out_reg : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → s₂.mem a = x.mem a)
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rP → s₂.regs r =
      ((x.set rVal1 (heapSizeBase I.n I.terminals.length I.m + i)).set rSz (sz + 1)).regs r) :
    ExtractUnusedPost I w i rank used hSpec (sz + 1) x := by
  have hcond : (Cond.eq rJEnd cZero).Holds x := by
    simp only [Cond.Holds]; rw [hje0, hL.regs_cZero_eq]
  have hres : ∃ y, ExecWithin w extractUnusedLoop x y
        ((36 * (Nat.log 2 I.n + 1) + 28) * (sz + 1 - sz) + 9) ∧
      y.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz ∧
      totalHeapSize I.n I.terminals.length I.m y.mem + (sz + 1 - sz) =
        totalHeapSize I.n I.terminals.length I.m x.mem ∧
      (y.regs rJ = 0 ∨ y.regs rJ = 1) ∧
      (y.regs rJ = 0 →
        extractMinUnused rank used hSpec = none ∧
        HeapInv I.n I.terminals.length I.m rank used i hSpec y.mem) ∧
      (y.regs rJ = 1 →
        let p := y.regs rP
        p < I.n ∧ used.getD p true = false ∧
        extractMinUnused rank used hSpec = some p ∧
        HeapInv I.n I.terminals.length I.m rank (used.set p true) i hSpec y.mem) ∧
      (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → y.regs r = x.regs r) := by
    apply WP.exists_execWithin; unfold extractUnusedLoop; apply WP.loop_iter hcond
    wram_exec [hL.regs_cZero_eq, hL.regs_rHeapSzB_eq, hcur, hsz_mem]
    apply WP.of_execWithin hs₂_ex
    wram_exec [hs₂_L.regs_cZero_eq, hs₂_L.regs_cOne_eq, hs₂_L.regs_rUsedB_eq, hs₂_p, hup_mem]
    apply WP.name; intro s₃ hs₃
    have hcond3 : ¬ (Cond.eq rJEnd cZero).Holds s₃ := by
      simp only [Cond.Holds]; subst hs₃; wram_simp [hs₂_L.regs_cZero_eq]
    apply WP.loop_exit hcond3
    refine ⟨by rw [show sz + 1 - sz = 1 by omega, Nat.mul_one]; omega,
      by subst hs₃; simp only [Data.set_mem, hs₂_sz],
      by subst hs₃; simp only [Data.set_mem]; omega, .inr (by subst hs₃; wram_simp),
      fun h0 => by
        have h1 : s₃.regs rJ = 1 := by subst hs₃; wram_simp
        omega,
      fun _ => by
        have hp_eq : s₃.regs rP = p := by subst hs₃; wram_simp [hs₂_p]
        have hm_eq : s₃.mem = s₂.mem := by subst hs₃; rfl
        rw [hp_eq, hm_eq]; exact ⟨hp_lt, hup, hpop_min, hpop_heap⟩,
      fun a ha => by subst hs₃; exact hs₂_out_reg a ha,
      fun r hr hneJ hneJE hneP => by
        have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneV2 : r ≠ rVal2 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneSz : r ≠ rSz := fun h => by rw [h] at hr; exact absurd hr (by decide)
        subst hs₃; simp only [Data.set_regs, Function.update_of_ne hneJE,
          Function.update_of_ne hneJ, Function.update_of_ne hneV2, Function.update_of_ne hneV1,
          hs₂_reg r hr hneP, Function.update_of_ne hneSz]⟩
  obtain ⟨y, hy⟩ := hres
  exact ⟨sz, y, by omega, hy⟩

/-- Checks `used[p] = 1` in `extractUnusedLoop`, leaving memory and registers `< 33` unchanged. -/
private theorem extractUnused_stale_check {I : WeightedInstance} {w p : ℕ} {s₂ : Data 40}
    (hf_u : Fits w (usedBase I.n I.terminals.length I.m + p))
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂) (hs₂_p : s₂.regs rP = p)
    (hup_mem : s₂.mem (usedBase I.n I.terminals.length I.m + p) = 1) :
    ∃ s₃, ExecWithin w
      (ram[
        rVal1 ← rUsedB + rP; rVal2 ← *rVal1;
        if rVal2 = cZero then [rJ ← cOne; rJEnd ← cOne] else [rJEnd ← rJEnd]
      ]) s₂ s₃ 5 ∧ s₃.mem = s₂.mem ∧ (∀ r : Fin 40, r.val < 33 → s₃.regs r = s₂.regs r) := by
  apply WP.exists_execWithin
  wram_exec [hs₂_L.regs_cZero_eq, hs₂_L.regs_rUsedB_eq, hs₂_p, hup_mem]
  refine ⟨rfl, fun r hr => by
    have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have hneV2 : r ≠ rVal2 := fun h => by rw [h] at hr; exact absurd hr (by decide)
    by_cases hje : r = rJEnd
    · subst hje; simp only [Data.set_regs, Function.update_self]
    · simp only [Data.set_regs, Function.update_of_ne hje,
        Function.update_of_ne hneV2, Function.update_of_ne hneV1]⟩

/-- Stale-root branch of `extractUnusedLoop` after popping an already-used vertex `p`. -/
private theorem extractUnused_stale_step {I : WeightedInstance} {w i sz p : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ} {x s₂ : Data 40}
    (hf_sz : Fits w (heapSizeBase I.n I.terminals.length I.m + i))
    (hf_u : Fits w (usedBase I.n I.terminals.length I.m + p))
    (hsz_mem : x.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz + 1)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) = rank v)
    (hused_mem : ∀ v, v < I.n →
      x.mem (usedBase I.n I.terminals.length I.m + v) = if used.getD v true then 1 else 0)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hj0 : x.regs rJ = 0) (hje0 : x.regs rJEnd = 0)
    (hs₂_ex : ExecWithin w heapPopCode
      ((x.set rVal1 (heapSizeBase I.n I.terminals.length I.m + i)).set rSz (sz + 1)) s₂
      (36 * (Nat.log 2 I.n + 1) + 16))
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂)
    (hs₂_p : s₂.regs rP = p) (hs₂_sz : s₂.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz)
    (hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem + 1 =
      totalHeapSize I.n I.terminals.length I.m x.mem)
    (hup_mem : s₂.mem (usedBase I.n I.terminals.length I.m + p) = 1)
    (hpop_st : HeapInv I.n I.terminals.length I.m rank used i hSpec s₂.mem)
    (hs₂_out_reg : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → s₂.mem a = x.mem a)
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rP → s₂.regs r =
      ((x.set rVal1 (heapSizeBase I.n I.terminals.length I.m + i)).set rSz (sz + 1)).regs r)
    (hih : ∀ s₃ : Data 40,
      s₃.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz →
      LayoutRegs I.n I.terminals.length I.m s₃ →
      (∀ v, v < I.n → s₃.mem (rankBase I.n I.terminals.length I.m + v) = rank v) →
      (∀ v, v < I.n →
        s₃.mem (usedBase I.n I.terminals.length I.m + v) = if used.getD v true then 1 else 0) →
      HeapInv I.n I.terminals.length I.m rank used i hSpec s₃.mem →
      s₃.regs rCurTerm = i →
      s₃.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) →
      s₃.regs rJ = 0 → s₃.regs rJEnd = 0 →
      ExtractUnusedPost I w i rank used hSpec sz s₃) :
    ExtractUnusedPost I w i rank used hSpec (sz + 1) x := by
  have hcond : (Cond.eq rJEnd cZero).Holds x := by
    simp only [Cond.Holds]; rw [hje0, hL.regs_cZero_eq]
  obtain ⟨s₃, hs₃_ex, hs₃_mem, hs₃_reg⟩ := extractUnused_stale_check hf_u hs₂_L hs₂_p hup_mem
  obtain ⟨sz₁, y, hsz1_le, hy_ex, hy_sz, hy_tot, hy_j, hy_j0, hy_j1, hy_out, hy_reg⟩ :=
    hih s₃ (by rw [hs₃_mem, hs₂_sz]) (hs₂_L.of_eq fun r hr => hs₃_reg r (by omega))
      (fun v hv => by
        rw [hs₃_mem, hs₂_out_reg _ (not_inHeapRegion_of_lt (by
          simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
          omega))]; exact hrank v hv)
      (fun v hv => by
        rw [hs₃_mem, hs₂_out_reg _ (not_inHeapRegion_of_lt (by
          simp only [heapSizeBase, remCapBase]; omega))]; exact hused_mem v hv)
      (hs₃_mem.symm ▸ hpop_st)
      ((hs₃_reg rCurTerm (by decide)).trans ((hs₂_reg rCurTerm (by decide) (by decide)).trans
        (by wram_simp [hcur])))
      ((hs₃_reg rHBase (by decide)).trans ((hs₂_reg rHBase (by decide) (by decide)).trans
        (by wram_simp [hhb])))
      ((hs₃_reg rJ (by decide)).trans ((hs₂_reg rJ (by decide) (by decide)).trans
        (by wram_simp [hj0])))
      ((hs₃_reg rJEnd (by decide)).trans ((hs₂_reg rJEnd (by decide) (by decide)).trans
        (by wram_simp [hje0])))
  have hmul_sub : (36 * (Nat.log 2 I.n + 1) + 28) * (sz + 1 - sz₁) =
      (36 * (Nat.log 2 I.n + 1) + 28) * (sz - sz₁) + (36 * (Nat.log 2 I.n + 1) + 28) := by
    rw [show sz + 1 - sz₁ = (sz - sz₁) + 1 by omega, Nat.mul_succ]
  have hloop : ∃ z, ExecWithin w extractUnusedLoop x z
      ((36 * (Nat.log 2 I.n + 1) + 28) * (sz + 1 - sz₁) + 9) ∧ z = y := by
    apply WP.exists_execWithin; unfold extractUnusedLoop; apply WP.loop_iter hcond
    wram_exec [hL.regs_cZero_eq, hL.regs_rHeapSzB_eq, hcur, hsz_mem]
    apply WP.of_execWithin hs₂_ex; apply WP.of_execWithin hs₃_ex; apply WP.of_execWithin hy_ex
    exact ⟨by omega, rfl⟩
  obtain ⟨z, hz_ex, rfl⟩ := hloop
  exact ⟨sz₁, z, by omega, hz_ex, hy_sz, by rw [hs₃_mem] at hy_tot; omega, hy_j, hy_j0, hy_j1,
    fun a ha => (hy_out a ha).trans (hs₃_mem.symm ▸ hs₂_out_reg a ha),
    fun r hr hneJ hneJE hneP => (hy_reg r hr hneJ hneJE hneP).trans
      ((hs₃_reg r hr).trans ((hs₂_reg r hr hneP).trans (by
        have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hneSz : r ≠ rSz := fun h => by rw [h] at hr; exact absurd hr (by decide)
        simp only [Data.set_regs, Function.update_of_ne hneSz, Function.update_of_ne hneV1])))⟩

private theorem extractUnusedLoop_spec {I : WeightedInstance} {w i : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ}
    (hfit : FitsEnvelope I w) (hi : i < I.terminals.length)
    (hused_len : used.length = I.n)
    (hspec_lt : ∀ v ∈ hSpec, v < I.n)
    (hrank_inj : ∀ a b, a < I.n → b < I.n → rank a = rank b → a = b)
    (sz : ℕ) (x : Data 40)
    (hsz_mem : x.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) = rank v)
    (hused_mem : ∀ v, v < I.n →
      x.mem (usedBase I.n I.terminals.length I.m + v) = if used.getD v true then 1 else 0)
    (hheap : HeapInv I.n I.terminals.length I.m rank used i hSpec x.mem)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hj0 : x.regs rJ = 0) (hje0 : x.regs rJEnd = 0) :
    ExtractUnusedPost I w i rank used hSpec sz x := by
  induction sz generalizing x with
  | zero => exact extractUnused_empty_step hfit hi hsz_mem hL hheap hcur hj0 hje0
  | succ sz ih =>
    have htop := topAddr_eq I.n I.terminals.length I.m
    have hf_sz : Fits w (heapSizeBase I.n I.terminals.length I.m + i) :=
      hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase]; omega)
    set p := x.mem (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) + 1)
    set s₁ := (x.set rVal1 (heapSizeBase I.n I.terminals.length I.m + i)).set rSz (sz + 1)
    have hs₁_mem : s₁.mem = x.mem := rfl
    have hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁ :=
      hL.of_eq fun r hr => by simp only [s₁]; wram_simp
    obtain ⟨s₂, hs₂_ex, hs₂_p, hp_lt, hp_min, hs₂_sz, hs₂_heap, hs₂_perm, hs₂_out, hs₂_reg⟩ :=
      heapPopCode_spec (n := I.n) (k := I.terminals.length) (m := I.m) (sz := sz + 1)
        hfit hi (Nat.succ_pos sz) hs₁_L (by simp only [s₁]; wram_simp [hcur])
        (by simp only [s₁]; wram_simp [hhb]) (by rw [hs₁_mem]; exact hsz_mem)
        (by rw [hs₁_mem, ← hsz_mem]; exact hheap.heap) (by rw [hs₁_mem]; exact hrank)
    rw [hs₁_mem] at hp_lt
    have hs₂_out_reg : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → s₂.mem a = x.mem a :=
      fun a ha => hs₂_out a (fun heq => ha (.inl heq)) (fun hrange => ha (.inr (.inr hrange)))
    have hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem + 1 =
        totalHeapSize I.n I.terminals.length I.m x.mem :=
      totalHeapSize_dec hi (by omega) (by rw [hs₂_sz, hsz_mem])
        fun j hj hne => hs₂_out_reg _ (not_inHeapRegion_size_of_ne hj hne)
    have hf_u : Fits w (usedBase I.n I.terminals.length I.m + p) :=
      hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase]; omega)
    have hs₂_used_p : s₂.mem (usedBase I.n I.terminals.length I.m + p) =
        if used.getD p true then 1 else 0 := by
      rw [hs₂_out_reg _ (not_inHeapRegion_of_lt (by simp only [heapSizeBase, remCapBase]; omega))]
      exact hused_mem p hp_lt
    have hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂ := hs₁_L.of_eq fun r hr =>
      hs₂_reg r (by omega) (fun h => by rw [h] at hr; exact absurd hr (by decide))
    cases hup : used.getD p true with
    | false =>
      obtain ⟨hpop_min, hpop_heap⟩ := hheap.pop_unused hi hused_len (by omega) (by rw [hup])
        hspec_lt hrank_inj (hsz_mem.symm ▸ hp_min) (by rw [hs₂_sz, hsz_mem])
        (by rw [hsz_mem]; exact hs₂_heap) (by rw [hsz_mem]; exact hs₂_perm) hs₂_out
      exact extractUnused_found_step hf_sz hf_u hp_lt hup hsz_mem hL hcur hje0 hs₂_ex hs₂_L
        hs₂_p (by rw [hs₂_sz, Nat.add_sub_cancel]) hs₂_tot (by rw [hs₂_used_p, hup]; rfl)
        hpop_min hpop_heap hs₂_out_reg hs₂_reg
    | true =>
      have hpop_st := hheap.pop_stale hi (by rw [hup]) (by rw [hs₂_sz, hsz_mem])
        (by rw [hsz_mem]; exact hs₂_heap) (by rw [hsz_mem]; exact hs₂_perm) hs₂_out
      exact extractUnused_stale_step hf_sz hf_u hsz_mem hL hrank hused_mem hcur hhb hj0 hje0
        hs₂_ex hs₂_L hs₂_p (by rw [hs₂_sz, Nat.add_sub_cancel]) hs₂_tot
        (by rw [hs₂_used_p, hup]; rfl) hpop_st hs₂_out_reg hs₂_reg ih

/-- Specification of `extractUnusedCode` in
`(36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) + 11` instructions. -/
theorem extractUnusedCode_spec {I : WeightedInstance} {w i : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ}
    (hfit : FitsEnvelope I w) (hi : i < I.terminals.length)
    (hused_len : used.length = I.n)
    (hspec_lt : ∀ v ∈ hSpec, v < I.n)
    (hrank_inj : ∀ a b, a < I.n → b < I.n → rank a = rank b → a = b)
    {x : Data 40} (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) = rank v)
    (hused_mem : ∀ v, v < I.n →
      x.mem (usedBase I.n I.terminals.length I.m + v) = if used.getD v true then 1 else 0)
    (hheap : HeapInv I.n I.terminals.length I.m rank used i hSpec x.mem)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1)) :
    let sz₀ := x.mem (heapSizeBase I.n I.terminals.length I.m + i)
    ∃ (sz₁ : ℕ) (y : Data 40),
      sz₁ ≤ sz₀ ∧
      ExecWithin w extractUnusedCode x y
        ((36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) + 11) ∧
      y.mem (heapSizeBase I.n I.terminals.length I.m + i) = sz₁ ∧
      totalHeapSize I.n I.terminals.length I.m y.mem + (sz₀ - sz₁) =
        totalHeapSize I.n I.terminals.length I.m x.mem ∧
      (y.regs rJ = 0 ∨ y.regs rJ = 1) ∧
      (y.regs rJ = 0 →
        extractMinUnused rank used hSpec = none ∧
        HeapInv I.n I.terminals.length I.m rank used i hSpec y.mem) ∧
      (y.regs rJ = 1 →
        let p := y.regs rP
        p < I.n ∧ used.getD p true = false ∧
        extractMinUnused rank used hSpec = some p ∧
        HeapInv I.n I.terminals.length I.m rank (used.set p true) i hSpec y.mem) ∧
      (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → y.regs r = x.regs r) := by
  intro sz₀
  obtain ⟨sz₁, y, hle, hy_ex, hy_sz, hy_tot, hy_j, hy_j0, hy_j1, hy_out, hy_reg⟩ :=
    extractUnusedLoop_spec hfit hi hused_len hspec_lt hrank_inj sz₀ ((x.set rJ 0).set rJEnd 0) rfl
      (hL.of_eq fun r hr => by wram_simp) hrank hused_mem hheap
      (by wram_simp [hcur]) (by wram_simp [hhb]) (by wram_simp) (by rw [Data.set_regs_self])
  refine ⟨sz₁, y, hle, ?_, hy_sz, hy_tot, hy_j, hy_j0, hy_j1,
    hy_out, fun r hr hneJ hneJE hneP => (hy_reg r hr hneJ hneJE hneP).trans (by
      simp only [Data.set_regs, Function.update_of_ne hneJE, Function.update_of_ne hneJ])⟩
  have hwp : ∃ z, ExecWithin w extractUnusedCode x z
      ((36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) + 11) ∧ z = y := by
    apply WP.exists_execWithin
    unfold extractUnusedCode
    wram_exec [hL.regs_cZero_eq]
    apply WP.of_execWithin hy_ex
    exact ⟨by omega, rfl⟩
  obtain ⟨z, hz_ex, rfl⟩ := hwp
  exact hz_ex

/-! ### Subroutine 3: `contractStepCode` -/

/-- Contract unused vertex `rP` into active terminal `rCurTerm` and push its non-terminal
in-neighbours into heap `rCurTerm`. -/
@[expose] def contractStepCode : Code .standard 40 :=
  ram[
    rVal1 ← rTermB + rCurTerm;
    rVal2 ← *rVal1;
    rVal1 ← rPartB + rP;
    *rVal1 ← rVal2;
    rVal1 ← rUsedB + rP;
    *rVal1 ← cOne;
    rVal1 ← rWtB + rP;
    rVal2 ← *rVal1;
    rVal1 ← rRemCapB + rCurTerm;
    rKey1 ← *rVal1;
    rKey1 ← rKey1 - rVal2;
    *rVal1 ← rKey1;
    rRem ← rRem - cOne;
    rVal1 ← rRevOffB + rP;
    rJ ← *rVal1;
    rVal1 ← rVal1 + cOne;
    rJEnd ← *rVal1;
    ⟪pushRevNeighborsCode⟫
  ]

/-- `contractStepCode` is `rand`-free. -/
theorem isRandFree_contractStepCode : contractStepCode.IsRandFree := by decide +kernel

/-- Address-disjointness facts for the three writes of `contractStepCode`. -/
private structure ContractStepAddrs (n k m i p : ℕ) : Prop where
  wt_part : wtBase n k m + p ≠ partBase n k m + p
  wt_used : wtBase n k m + p ≠ usedBase n k m + p
  rc_part : remCapBase n k m + i ≠ partBase n k m + p
  rc_used : remCapBase n k m + i ≠ usedBase n k m + p
  ro_part : revOffBase n k m + p ≠ partBase n k m + p
  ro_used : revOffBase n k m + p ≠ usedBase n k m + p
  ro_rc : revOffBase n k m + p ≠ remCapBase n k m + i
  ro1_part : revOffBase n k m + p + 1 ≠ partBase n k m + p
  ro1_used : revOffBase n k m + p + 1 ≠ usedBase n k m + p
  ro1_rc : revOffBase n k m + p + 1 ≠ remCapBase n k m + i
  part_lt : partBase n k m + p < heapSizeBase n k m
  used_lt : usedBase n k m + p < heapSizeBase n k m
  rc_lt : remCapBase n k m + i < heapSizeBase n k m
  part_used : partBase n k m + p ≠ usedBase n k m + p

/-- Proves all address disjointness and region bounds for `contractStepCode`. -/
private theorem contractStepAddrs_mk {n k m i p : ℕ} (hi : i < k) (hp : p < n) :
    ContractStepAddrs n k m i p :=
  ⟨by simp only [partBase, outBase, wtBase]; omega,
   by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase, inDegBase,
     fwdOffBase, isTermBase, partBase, outBase, wtBase]; omega,
   by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
     inDegBase, fwdOffBase, isTermBase]; omega,
   by simp only [remCapBase]; omega,
   by simp only [revOffBase, rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega,
   by simp only [usedBase, revEdgeBase, revCurBase]; omega,
   by simp only [remCapBase, usedBase, revEdgeBase, revCurBase]; omega,
   by simp only [revOffBase, rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega,
   by simp only [usedBase, revEdgeBase, revCurBase]; omega,
   by simp only [remCapBase, usedBase, revEdgeBase, revCurBase]; omega,
   by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
     rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega,
   by simp only [heapSizeBase, remCapBase]; omega,
   by simp only [heapSizeBase]; omega,
   by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase, inDegBase,
     fwdOffBase, isTermBase]; omega⟩

/-- Preserves `rank`, `revEdge`, `HeapInv`, and `totalHeapSize` across the three scalar writes of
`contractStepCode`. -/
private theorem contractStep_mid_inv {I : WeightedInstance} {i p t newRc : ℕ}
    {rank : ℕ → ℕ} {used' : List Bool} {hSpec : List ℕ} {x s₁ : Data 40}
    (hi : i < I.terminals.length) (hp : p < I.n)
    (hs₁_mem : s₁.mem = Function.update (Function.update (Function.update x.mem
      (partBase I.n I.terminals.length I.m + p) t)
      (usedBase I.n I.terminals.length I.m + p) 1)
      (remCapBase I.n I.terminals.length I.m + i) newRc)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) = rank v)
    (hrevEdge : ∀ v, v < I.n → ∀ pos (hpos : pos < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + pos) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[pos]'(by
          rw [List.length_reverse]; exact hpos))
    (hheap : HeapInv I.n I.terminals.length I.m rank used' i hSpec x.mem) :
    (∀ a, a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + i → s₁.mem a = x.mem a) ∧
    (∀ v, v < I.n → s₁.mem (rankBase I.n I.terminals.length I.m + v) = rank v) ∧
    (∀ pos (hpos : pos < revDegOf I.adj I.terminals p),
      s₁.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals p + pos) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD p []).reverse[pos]'(by
          rw [List.length_reverse]; exact hpos)) ∧
    HeapInv I.n I.terminals.length I.m rank used' i hSpec s₁.mem ∧
    totalHeapSize I.n I.terminals.length I.m s₁.mem =
      totalHeapSize I.n I.terminals.length I.m x.mem := by
  have haddr := contractStepAddrs_mk (n := I.n) (k := I.terminals.length) (m := I.m) hi hp
  have hs₁_eq : ∀ a, a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + i → s₁.mem a = x.mem a := fun a h1 h2 h3 => by
    rw [hs₁_mem, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hs₁_ge : ∀ a, heapSizeBase I.n I.terminals.length I.m ≤ a → s₁.mem a = x.mem a :=
    fun a ha => hs₁_eq a (by have := haddr.part_lt; omega) (by have := haddr.used_lt; omega)
      (by have := haddr.rc_lt; omega)
  refine ⟨hs₁_eq, fun v hv => by
      rw [hs₁_eq _
        (by simp only [rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega)
        (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase]; omega)
        (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]; omega)]
      exact hrank v hv,
    fun pos hpos => by
      have h1 := revOffset_mono I.adj I.terminals (by omega : p + 1 ≤ I.n)
      rw [revOffset_succ] at h1
      have h2 : revOffset I.adj I.terminals I.n ≤ I.m := revOffset_n_le_m I.adj I.terminals
      rw [hs₁_eq _ (by simp only [revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
          inDegBase, fwdOffBase, isTermBase]; omega)
        (by simp only [usedBase]; omega) (by simp only [remCapBase, usedBase]; omega)]
      exact hrevEdge p hp pos hpos,
    hheap.congr (hs₁_ge _ (by omega))
      (fun u _ => hs₁_ge _ (by simp only [inHeapBase]; omega))
      (fun pos _ _ => hs₁_ge _ (by simp only [heapDataBase, inHeapBase]; omega))
      (fun _ => Iff.rfl) (fun _ _ hun => hun),
    totalHeapSize_congr fun j _ => hs₁_ge _ (by omega)⟩

/-- Address-fit bounds for `contractStepCode`. -/
private structure ContractStepFits (I : WeightedInstance) (w i p rem rc : ℕ) : Prop where
  term : Fits w (termBase I.n I.terminals.length I.m + i)
  part : Fits w (partBase I.n I.terminals.length I.m + p)
  used : Fits w (usedBase I.n I.terminals.length I.m + p)
  wt : Fits w (wtBase I.n I.terminals.length I.m + p)
  rc_addr : Fits w (remCapBase I.n I.terminals.length I.m + i)
  new_rc : Fits w (rc - I.weights.getD p 0)
  rem_pred : Fits w (rem - 1)
  ro : Fits w (revOffBase I.n I.terminals.length I.m + p)
  ro1 : Fits w (revOffBase I.n I.terminals.length I.m + p + 1)

/-- Proves `ContractStepFits` from `FitsEnvelope` and `hrc_fit`. -/
private theorem contractStepFits_mk {I : WeightedInstance} {w i p rem rc : ℕ}
    (hfit : FitsEnvelope I w) (hi : i < I.terminals.length) (hp : p < I.n) (hrem_le : rem ≤ I.n)
    (hrc_fit : Fits w rc) : ContractStepFits I w i p rem rc := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  exact ⟨hfit.of_le (by simp only [termBase]; omega),
    hfit.of_le (by simp only [partBase, outBase]; omega),
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase]; omega),
    hfit.of_le (by simp only [wtBase]; omega),
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase]; omega),
    hrc_fit.of_le (Nat.sub_le _ _), hfit.of_le (by omega),
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase,
      usedBase, revEdgeBase, revCurBase]; omega),
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase,
      usedBase, revEdgeBase, revCurBase]; omega)⟩

/-- Specification of `contractStepCode`: performs the memory updates of one contraction step
followed by `pushRevNeighborsCode`, in `(20 * Nat.log 2 I.n + 24) * revDegOf p + 19`
instructions. -/
theorem contractStepCode_spec {I : WeightedInstance} {w i p rem : ℕ}
    {rank : ℕ → ℕ} {used' : List Bool} {hSpec : List ℕ} {rc : ℕ}
    (hfit : FitsEnvelope I w)
    (hi : i < I.terminals.length) (hp : p < I.n) (hrem_le : rem ≤ I.n)
    (hrc_fit : Fits w rc)
    {x : Data 40} (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hin : InputMem I x.mem)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) = rank v)
    (hrevOff : ∀ v, v ≤ I.n → x.mem (revOffBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v)
    (hrevEdge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hrc_mem : x.mem (remCapBase I.n I.terminals.length I.m + i) = rc)
    (hheap : HeapInv I.n I.terminals.length I.m rank used' i hSpec x.mem)
    (hcur : x.regs rCurTerm = i) (hp_reg : x.regs rP = p)
    (hrem_reg : x.regs rRem = rem)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1)) :
    let partA := partBase I.n I.terminals.length I.m + p
    let usedA := usedBase I.n I.terminals.length I.m + p
    let rcA := remCapBase I.n I.terminals.length I.m + i
    let newRc := rc - I.weights.getD p 0
    let t := I.terminals[i]'hi
    ∃ y, ExecWithin w contractStepCode x y
        ((20 * Nat.log 2 I.n + 24) * revDegOf I.adj I.terminals p + 19) ∧
      y.mem partA = t ∧ y.mem usedA = 1 ∧ y.mem rcA = newRc ∧
      y.regs rRem = rem - 1 ∧
      HeapInv I.n I.terminals.length I.m rank used' i
        ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++ hSpec) y.mem ∧
      totalHeapSize I.n I.terminals.length I.m y.mem ≤
        totalHeapSize I.n I.terminals.length I.m x.mem + revDegOf I.adj I.terminals p ∧
      (∀ a, a ≠ partA → a ≠ usedA → a ≠ rcA →
        ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
      (∀ r : Fin 40,
        r.val < 33 → r ≠ rRem → r ≠ rJ → r ≠ rJEnd → r ≠ rP → y.regs r = x.regs r) := by
  intro partA usedA rcA newRc t
  obtain ⟨hwp, hwu, hrcp, hrcu, hrop, hrou, hrorc, hro1p, hro1u, hro1rc,
    hpart_lt, hused_lt, hrc_lt, hpart_used⟩ :=
    contractStepAddrs_mk (n := I.n) (k := I.terminals.length) (m := I.m) hi hp
  obtain ⟨hf_term, hf_part, hf_used, hf_wt, hf_rcA, hf_newRc, hf_rem1, hf_ro, hf_ro1⟩ :=
    contractStepFits_mk hfit hi hp hrem_le hrc_fit
  have hro1 : x.mem (revOffBase I.n I.terminals.length I.m + p + 1) =
      revOffset I.adj I.terminals p + revDegOf I.adj I.terminals p := by
    rw [Nat.add_assoc, hrevOff (p + 1) (by omega), revOffset_succ]
  apply WP.exists_execWithin; unfold contractStepCode
  wram_exec [hL.regs_cOne_eq, hL.regs_rTermB_eq, hL.regs_rPartB_eq, hL.regs_rUsedB_eq,
    hL.regs_rWtB_eq, hL.regs_rRemCapB_eq, hL.regs_rRevOffB_eq,
    hcur, hp_reg, hrem_reg, hin.term i hi, hin.wt p hp, hrc_mem, hrevOff p (by omega), hro1,
    hwp, hwu, hrcp, hrcu, hrop, hrou, hrorc, hro1p, hro1u, hro1rc]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem =
      Function.update (Function.update (Function.update x.mem partA t) usedA 1) rcA newRc := by
    subst hs₁; simp only [Data.set_mem, Data.write_mem]; rfl
  obtain ⟨hs₁_eq, hs₁_rk, hs₁_re, hs₁_heap, hs₁_tot⟩ :=
    contractStep_mid_inv hi hp hs₁_mem hrank hrevEdge hheap
  obtain ⟨y, hy_ex, hy_heap, hy_tot, hy_out, hy_reg⟩ :=
    pushRevNeighborsCode_spec hfit hi hp (revDegOf I.adj I.terminals p) 0 hSpec s₁
      (by omega) (Nat.zero_le _) (hL.of_eq fun r hr => by subst hs₁; wram_simp) hs₁_rk hs₁_re
      hs₁_heap (by subst hs₁; wram_simp [hcur]) (by subst hs₁; wram_simp [hhb])
      (by subst hs₁; wram_simp) (by rw [hs₁, Data.set_regs_self])
  apply WP.of_execWithin hy_ex
  refine ⟨by simp only [Nat.sub_zero]; omega,
    by rw [hy_out _ (not_inHeapRegion_of_lt hpart_lt), hs₁_mem,
        Function.update_of_ne hrcp.symm, Function.update_of_ne hpart_used, Function.update_self],
    by rw [hy_out _ (not_inHeapRegion_of_lt hused_lt), hs₁_mem,
        Function.update_of_ne hrcu.symm, Function.update_self],
    by rw [hy_out _ (not_inHeapRegion_of_lt hrc_lt), hs₁_mem, Function.update_self],
    by rw [hy_reg rRem (by decide) (by decide) (by decide)]; subst hs₁; wram_simp [hrem_reg],
    by simpa only [List.drop_zero, List.reverse_reverse] using hy_heap,
    by rw [hs₁_tot, Nat.sub_zero] at hy_tot; exact hy_tot,
    fun a h1 h2 h3 h4 => by rw [hy_out a h4, hs₁_eq a h1 h2 h3],
    fun r hr hneRem hneJ hneJE hneP => by
      rw [hy_reg r hr hneJ hneP]
      have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
      have hneV2 : r ≠ rVal2 := fun h => by rw [h] at hr; exact absurd hr (by decide)
      have hneK1 : r ≠ rKey1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
      subst hs₁; simp only [Data.set_regs, Data.write_regs, Function.update_of_ne hneJE,
        Function.update_of_ne hneJ, Function.update_of_ne hneRem, Function.update_of_ne hneV1,
        Function.update_of_ne hneV2, Function.update_of_ne hneK1]⟩

end Papers.arxiv_2608_30945.DAGProgram

end

