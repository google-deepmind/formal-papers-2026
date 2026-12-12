/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.MainSubroutines
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Main contraction loop of `GLDAGPartition` (`mainLoopCode`)

This file implements and verifies `mainLoopCode`, the outer contraction loop of Algorithm 6
(`GLDAGPartition`). Using the amortized potential `mainPotential` over `(k - cur, rem,
totalHeapSize, unscannedEdges, 1 - done)`, we prove that starting from `InitHeapsState I x` on
any valid acyclic weighted instance `I` whose capacities fit in `w` bits, `mainLoopCode`
terminates within `60 * n + (56 * Nat.log 2 n + 108) * m + 66` instructions and leaves
`outputList y.mem (y.regs rOutB) = glDAGPartition I`.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Program definition -/

/-- One iteration of the outer contraction loop of `GLDAGPartition`. -/
@[expose] def mainLoopBody : Code .standard 40 :=
  ram[
    if rRem = cZero then [
      rOuterDone ← cOne
    ] else [
      ⟪advanceActiveTermCode⟫;
      if rCurTerm = rK then [
        rOuterDone ← cOne
      ] else [
        ⟪extractUnusedCode⟫;
        if rJ = cZero then [
          rOuterDone ← cOne
        ] else [
          ⟪contractStepCode⟫
        ]
      ]
    ]
  ]

/-- Outer while loop of `GLDAGPartition`. -/
@[expose] def mainLoopWhile : Code .standard 40 :=
  ram[
    while rOuterDone = cZero do [
      ⟪mainLoopBody⟫
    ]
  ]

/-- Complete Phase-2b contraction pass (`O(1 + n + m log n)`). -/
@[expose] def mainLoopCode : Code .standard 40 :=
  ram[
    rRem ← rN - rK;
    rCurTerm ← cZero;
    rOuterDone ← cZero;
    rHBase ← rHeapDatB;
    ⟪mainLoopWhile⟫
  ]

/-- `mainLoopCode` is `rand`-free. -/
theorem isRandFree_mainLoopCode : mainLoopCode.IsRandFree := by decide +kernel

/-! ### Amortized potential and loop invariant -/

/-- Amortized potential paying for all remaining outer iterations, active-terminal advances,
heap pops, and reverse-edge pushes. -/
@[expose] def mainPotential (I : WeightedInstance) (done cur : ℕ) (st : DAGState)
    (mem : ℕ → ℕ) : ℕ :=
  10 * (I.terminals.length - cur) +
  60 * st.rem +
  (36 * (Nat.log 2 I.n + 1) + 28) * totalHeapSize I.n I.terminals.length I.m mem +
  (56 * (Nat.log 2 I.n + 1) + 52) * unscannedEdges I st.used +
  60 * (1 - done)

/-- Loop invariant for `mainLoopWhile` relating word-RAM state `x` to `st : DAGState`. -/
structure MainInv (I : WeightedInstance) (done cur : ℕ) (st : DAGState) (x : Data 40) : Prop where
  /-- `st` satisfies the structural length and range invariant. -/
  valid : DAGValid I st
  /-- Band-0 registers match `(n, k, m)`. -/
  layout : LayoutRegs I.n I.terminals.length I.m x
  /-- Read-only input memory is preserved. -/
  input : InputMem I x.mem
  /-- Output header holds `n`. -/
  out_header : x.mem (outBase I.n I.terminals.length I.m) = I.n
  /-- `part[v] = st.part.getD v 0` for `0 ≤ v < n`. -/
  part : ∀ v, v < I.n → x.mem (partBase I.n I.terminals.length I.m + v) = st.part.getD v 0
  /-- `rank[v] = (canonicalTopoOrder I.adj I.terminals).idxOf v` for `0 ≤ v < n`. -/
  rank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) =
    (canonicalTopoOrder I.adj I.terminals).idxOf v
  /-- `revOff[v] = revOffset I.adj I.terminals v` for `0 ≤ v ≤ n`. -/
  rev_off : ∀ v, v ≤ I.n → x.mem (revOffBase I.n I.terminals.length I.m + v) =
    revOffset I.adj I.terminals v
  /-- `revEdge` holds the reverse of `nonTerminalInNeighbors I.adj I.terminals`. -/
  rev_edge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
    x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
      ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
        rw [List.length_reverse]; exact ht)
  /-- `used[v]` encodes `st.used.getD v true` as `0/1`. -/
  used : ∀ v, v < I.n → x.mem (usedBase I.n I.terminals.length I.m + v) =
    if st.used.getD v true then 1 else 0
  /-- `remCap[i] = st.remCap.getD i 0`. -/
  rem_cap : ∀ i, i < I.terminals.length →
    x.mem (remCapBase I.n I.terminals.length I.m + i) = st.remCap.getD i 0
  /-- Residual capacities never exceed initial capacities. -/
  rem_cap_le : ∀ i, i < I.terminals.length → st.remCap.getD i 0 ≤ I.capacities.getD i 0
  /-- All terminals strictly before `cur` already have `0` residual capacity. -/
  pre_zero : ∀ j, j < cur → st.remCap.getD j 0 = 0
  /-- Every heap `i < k` satisfies `HeapInv` for `st`. -/
  heaps : ∀ i, i < I.terminals.length →
    HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used i (st.heaps.getD i []) x.mem
  /-- `done` is `0` or `1`. -/
  done_bin : done = 0 ∨ done = 1
  /-- When `done = 1`, `st` is already a fixed point of `dagStep`. -/
  done_fixed : done = 1 →
    dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (nonTerminalInNeighbors I.adj I.terminals) st = st
  /-- `cur ≤ k`. -/
  cur_le : cur ≤ I.terminals.length
  /-- Register `rCurTerm = cur`. -/
  regs_rCurTerm_eq : x.regs rCurTerm = cur
  /-- Register `rRem = st.rem`. -/
  regs_rRem_eq : x.regs rRem = st.rem
  /-- Register `rOuterDone = done`. -/
  regs_rOuterDone_eq : x.regs rOuterDone = done
  /-- Register `rHBase = heapDataBase + cur * (n + 1)`. -/
  regs_rHBase_eq : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur * (I.n + 1)

private theorem rank_inj_of_acyclic {I : WeightedInstance}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) :
    ∀ a b, a < I.n → b < I.n →
      (canonicalTopoOrder I.adj I.terminals).idxOf a =
      (canonicalTopoOrder I.adj I.terminals).idxOf b → a = b := by
  have hspec := canonicalTopoOrder_nodup_and_mem hvalid.data.terminals_nodup
    hvalid.data.terminals_lt hacyc
  intro a b ha hb heq
  have ha_mem : a ∈ canonicalTopoOrder I.adj I.terminals := (hspec.right a).mpr ha
  have hb_mem : b ∈ canonicalTopoOrder I.adj I.terminals := (hspec.right b).mpr hb
  have ha_lt := List.idxOf_lt_length_iff.mpr ha_mem
  have hb_lt := List.idxOf_lt_length_iff.mpr hb_mem
  have h1 := List.getElem_idxOf ha_lt
  have h2 := List.getElem_idxOf hb_lt
  rw [← h1, ← h2]
  simp only [heq]

/-! ### Helper: single-step body specification -/

/-- Postcondition of one iteration of `mainLoopBody`. -/
private def MainLoopBodyPost (I : WeightedInstance) (w cur : ℕ) (st : DAGState)
    (x : Data 40) : Prop :=
  let rank := fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v
  let inAdj := nonTerminalInNeighbors I.adj I.terminals
  ∃ (done' cur' : ℕ) (st' : DAGState) (y : Data 40) (cost : ℕ),
    ExecWithin w mainLoopBody x y cost ∧
    MainInv I done' cur' st' y ∧
    cost + 2 + mainPotential I done' cur' st' y.mem ≤ mainPotential I 0 cur st x.mem ∧
    st'.rem + (1 - done') + 1 = st.rem + 1 ∧
    ((done' = 1 ∧ st' = st) ∨ (done' = 0 ∧ 0 < st.rem ∧ st' = dagStep I rank inAdj st))

/-- Case `st.rem = 0` of `mainLoopBody_spec`: sets `rOuterDone ← 1` immediately. -/
private theorem mainLoopBody_remZero {I : WeightedInstance} {w cur : ℕ} {st : DAGState}
    {x : Data 40} (hinv : MainInv I 0 cur st x) (hrem0 : st.rem = 0) :
    MainLoopBodyPost I w cur st x := by
  have hfix : dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (nonTerminalInNeighbors I.adj I.terminals) st = st := by
    unfold dagStep; simp only [hrem0, ↓reduceIte]
  have hstep : ∃ y, ExecWithin w mainLoopBody x y 3 ∧
      y.mem = x.mem ∧ y.regs rOuterDone = 1 ∧
      (∀ r : Fin 40, r ≠ rOuterDone → y.regs r = x.regs r) := by
    apply WP.exists_execWithin; unfold mainLoopBody
    wram_exec [hinv.layout.regs_cZero_eq, hinv.layout.regs_cOne_eq, hinv.regs_rRem_eq, hrem0]
    refine ⟨rfl, by rw [Data.set_regs_self],
      fun r hr => by simp only [Data.set_regs, Function.update_of_ne hr]⟩
  obtain ⟨y, hy_ex, hy_mem, hy_done, hy_reg⟩ := hstep
  refine ⟨1, cur, st, y, 3, hy_ex, ?_, by simp only [mainPotential, hy_mem]; omega, by omega,
    .inl ⟨rfl, rfl⟩⟩
  exact ⟨hinv.valid, hinv.layout.of_eq fun r hr => hy_reg r
      (fun h => by rw [h] at hr; exact absurd hr (by decide)),
    hy_mem.symm ▸ hinv.input, hy_mem.symm ▸ hinv.out_header, hy_mem.symm ▸ hinv.part,
    hy_mem.symm ▸ hinv.rank, hy_mem.symm ▸ hinv.rev_off, hy_mem.symm ▸ hinv.rev_edge,
    hy_mem.symm ▸ hinv.used, hy_mem.symm ▸ hinv.rem_cap, hinv.rem_cap_le, hinv.pre_zero,
    hy_mem.symm ▸ hinv.heaps, .inr rfl, fun _ => hfix, hinv.cur_le,
    (hy_reg rCurTerm (by decide)).trans hinv.regs_rCurTerm_eq,
    (hy_reg rRem (by decide)).trans hinv.regs_rRem_eq, hy_done,
    (hy_reg rHBase (by decide)).trans hinv.regs_rHBase_eq⟩

/-- Case `cur₁ = k` of `mainLoopBody_spec`: no active terminal remains, sets `rOuterDone ← 1`. -/
private theorem mainLoopBody_noActive {I : WeightedInstance} {w cur cur₁ : ℕ} {st : DAGState}
    {x s₁ : Data 40} (hinv : MainInv I 0 cur st x) (hrem0 : st.rem ≠ 0)
    (hcur_ge : cur ≤ cur₁) (hcur_le : cur₁ ≤ I.terminals.length)
    (hcur_end : cur₁ = I.terminals.length)
    (hs₁_ex : ExecWithin w advanceActiveTermCode x s₁ (10 * (cur₁ - cur) + 12))
    (hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁) (hs₁_cur : s₁.regs rCurTerm = cur₁)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1))
    (hs₁_pre : ∀ j, j < cur₁ → st.remCap.getD j 0 = 0) (hs₁_mem : s₁.mem = x.mem)
    (hs₁_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → s₁.regs r = x.regs r) :
    MainLoopBodyPost I w cur st x := by
  have hfix : dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (nonTerminalInNeighbors I.adj I.terminals) st = st := by
    have hnone : firstActiveTerminal st.remCap = none :=
      firstActiveTerminal_eq_none fun j hj =>
        hs₁_pre j (by rw [hinv.valid.remCap_len] at hj; omega)
    unfold dagStep; simp only [hrem0, ↓reduceIte, hnone]
  have hstep : ∃ y, ExecWithin w mainLoopBody x y (10 * (cur₁ - cur) + 16) ∧
      y.mem = x.mem ∧ y.regs rOuterDone = 1 ∧ y.regs rCurTerm = cur₁ ∧
      y.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1) ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rOuterDone → r ≠ rHBase →
        y.regs r = x.regs r) := by
    apply WP.exists_execWithin; unfold mainLoopBody
    wram_exec [hinv.layout.regs_cZero_eq, hinv.regs_rRem_eq, hrem0]
    apply WP.of_execWithin hs₁_ex
    wram_exec [hs₁_L.regs_cOne_eq, hs₁_L.regs_rK_eq, hs₁_cur, hcur_end]
    refine ⟨hs₁_mem, by rw [Data.set_regs_self], by wram_simp [hs₁_cur], by wram_simp [hs₁_hb],
      fun r hr hne1 hne2 hne3 => by
        simp only [Data.set_regs, Function.update_of_ne hne2]; exact hs₁_reg r hr hne1 hne3⟩
  obtain ⟨y, hy_ex, hy_mem, hy_done, hy_cur, hy_hb, hy_reg⟩ := hstep
  refine ⟨1, cur₁, st, y, 10 * (cur₁ - cur) + 16, hy_ex, ?_,
    by simp only [mainPotential, hy_mem]; omega, by omega, .inl ⟨rfl, rfl⟩⟩
  exact ⟨hinv.valid, hinv.layout.of_eq fun r hr => hy_reg r (by omega)
      (fun h => by rw [h] at hr; exact absurd hr (by decide))
      (fun h => by rw [h] at hr; exact absurd hr (by decide))
      (fun h => by rw [h] at hr; exact absurd hr (by decide)),
    hy_mem.symm ▸ hinv.input, hy_mem.symm ▸ hinv.out_header, hy_mem.symm ▸ hinv.part,
    hy_mem.symm ▸ hinv.rank, hy_mem.symm ▸ hinv.rev_off, hy_mem.symm ▸ hinv.rev_edge,
    hy_mem.symm ▸ hinv.used, hy_mem.symm ▸ hinv.rem_cap, hinv.rem_cap_le, hs₁_pre,
    hy_mem.symm ▸ hinv.heaps, .inr rfl, fun _ => hfix, hcur_le, hy_cur,
    (hy_reg rRem (by decide) (by decide) (by decide) (by decide)).trans hinv.regs_rRem_eq,
    hy_done, hy_hb⟩

/-- Rebuilds `MainInv` when `extractUnusedCode` finds an empty heap and sets `rOuterDone ← 1`. -/
private theorem mainLoopBody_emptyHeap_inv {I : WeightedInstance} {cur cur₁ : ℕ} {st : DAGState}
    {x s₁ s₂ y : Data 40} (hinv : MainInv I 0 cur st x)
    (hcur_lt : cur₁ < I.terminals.length)
    (hs₁_cur : s₁.regs rCurTerm = cur₁)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1))
    (hs₁_pre : ∀ j, j < cur₁ → st.remCap.getD j 0 = 0) (hs₁_mem : s₁.mem = x.mem)
    (hs₁_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → s₁.regs r = x.regs r)
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂)
    (hs₂_heap_cur : HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used cur₁ (st.heaps.getD cur₁ []) s₂.mem)
    (hs₂_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → s₂.mem a = s₁.mem a)
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → s₂.regs r = s₁.regs r)
    (hy_mem : y.mem = s₂.mem) (hy_done : y.regs rOuterDone = 1)
    (hy_reg : ∀ r : Fin 40, r ≠ rOuterDone → y.regs r = s₂.regs r)
    (hfix : dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (nonTerminalInNeighbors I.adj I.terminals) st = st) :
    MainInv I 1 cur₁ st y := by
  have hy_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → y.mem a = x.mem a :=
    fun a ha => hy_mem.symm ▸ (hs₂_out a (not_inHeapRegion_of_lt ha)).trans (congrFun hs₁_mem a)
  refine ⟨hinv.valid, hs₂_L.of_eq fun r hr => hy_reg r
      (fun h => by rw [h] at hr; exact absurd hr (by decide)),
    hinv.input.of_eq_below fun a ha => hy_below a (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
        rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega),
    (hy_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
        rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)).trans
      hinv.out_header,
    fun v hv => (hy_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
        rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega)).trans (hinv.part v hv),
    fun v hv => (hy_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
      omega)).trans (hinv.rank v hv),
    fun v hv => (hy_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase]; omega)).trans
      (hinv.rev_off v hv),
    fun v hv t ht => (hy_below _ (by
      have h1 := revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)
      rw [revOffset_succ] at h1
      have h2 : revOffset I.adj I.terminals I.n ≤ I.m := revOffset_n_le_m I.adj I.terminals
      simp only [heapSizeBase, remCapBase, usedBase]; omega)).trans (hinv.rev_edge v hv t ht),
    fun v hv => (hy_below _ (by simp only [heapSizeBase, remCapBase]; omega)).trans
      (hinv.used v hv),
    fun i hi => (hy_below _ (by simp only [heapSizeBase]; omega)).trans (hinv.rem_cap i hi),
    hinv.rem_cap_le, hs₁_pre, ?_, .inr rfl, fun _ => hfix, Nat.le_of_lt hcur_lt,
    (hy_reg rCurTerm (by decide)).trans
      ((hs₂_reg rCurTerm (by decide) (by decide) (by decide) (by decide)).trans hs₁_cur),
    (hy_reg rRem (by decide)).trans
      ((hs₂_reg rRem (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₁_reg rRem (by decide) (by decide) (by decide)).trans hinv.regs_rRem_eq)),
    hy_done,
    (hy_reg rHBase (by decide)).trans
      ((hs₂_reg rHBase (by decide) (by decide) (by decide) (by decide)).trans hs₁_hb)⟩
  intro j hj; rw [hy_mem]
  by_cases hji : j = cur₁
  · subst hji; exact hs₂_heap_cur
  · exact (hinv.heaps j hj).of_eq_outside_other hcur_lt hj hji
      (fun a ha => (hs₂_out a ha).trans (congrFun hs₁_mem a))

/-- Case `rJ = 0` of `mainLoopBody_spec`: active terminal's heap is exhausted. -/
private theorem mainLoopBody_emptyHeap {I : WeightedInstance} {w cur cur₁ sz₁ : ℕ} {st : DAGState}
    {x s₁ s₂ : Data 40} (hinv : MainInv I 0 cur st x) (hrem0 : st.rem ≠ 0)
    (hcur_ge : cur ≤ cur₁) (hcur_lt : cur₁ < I.terminals.length)
    (hact : firstActiveTerminal st.remCap = some cur₁)
    (hs₁_ex : ExecWithin w advanceActiveTermCode x s₁ (10 * (cur₁ - cur) + 12))
    (hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁) (hs₁_cur : s₁.regs rCurTerm = cur₁)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1))
    (hs₁_pre : ∀ j, j < cur₁ → st.remCap.getD j 0 = 0) (hs₁_mem : s₁.mem = x.mem)
    (hs₁_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → s₁.regs r = x.regs r)
    (hs₂_ex : ExecWithin w extractUnusedCode s₁ s₂
      ((36 * (Nat.log 2 I.n + 1) + 28) *
        (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) + 11))
    (hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem +
      (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) =
      totalHeapSize I.n I.terminals.length I.m s₁.mem)
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂) (hj0 : s₂.regs rJ = 0)
    (hnone : extractMinUnused (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used (st.heaps.getD cur₁ []) = none)
    (hs₂_heap_cur : HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used cur₁ (st.heaps.getD cur₁ []) s₂.mem)
    (hs₂_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → s₂.mem a = s₁.mem a)
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → s₂.regs r = s₁.regs r) :
    MainLoopBodyPost I w cur st x := by
  set sz₀ := s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁)
  have hcur_end : cur₁ ≠ I.terminals.length := by omega
  have hfix : dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (nonTerminalInNeighbors I.adj I.terminals) st = st := by
    unfold dagStep; simp only [hrem0, ↓reduceIte, hact]
    rw [show extractMinUnused (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used (st.heaps.getD cur₁ []) = none from hnone]
  have hstep : ∃ y, ExecWithin w mainLoopBody x y
        (10 * (cur₁ - cur) + (36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) + 30) ∧
      y.mem = s₂.mem ∧ y.regs rOuterDone = 1 ∧
      (∀ r : Fin 40, r ≠ rOuterDone → y.regs r = s₂.regs r) := by
    apply WP.exists_execWithin; unfold mainLoopBody
    wram_exec [hinv.layout.regs_cZero_eq, hinv.regs_rRem_eq, hrem0]
    apply WP.of_execWithin hs₁_ex
    wram_exec [hs₁_L.regs_rK_eq, hs₁_cur, hcur_end]
    apply WP.of_execWithin hs₂_ex
    wram_exec [hs₂_L.regs_cZero_eq, hs₂_L.regs_cOne_eq, hj0]
    refine ⟨rfl, by rw [Data.set_regs_self],
      fun r hr => by simp only [Data.set_regs, Function.update_of_ne hr]⟩
  obtain ⟨y, hy_ex, hy_mem, hy_done, hy_reg⟩ := hstep
  refine ⟨1, cur₁, st, y,
    10 * (cur₁ - cur) + (36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) + 30, hy_ex,
    mainLoopBody_emptyHeap_inv hinv hcur_lt hs₁_cur hs₁_hb hs₁_pre hs₁_mem hs₁_reg hs₂_L
      hs₂_heap_cur hs₂_out hs₂_reg hy_mem hy_done hy_reg hfix, ?_, by omega, .inl ⟨rfl, rfl⟩⟩
  simp only [mainPotential, hy_mem]
  have hsz0_eq : sz₀ = x.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) := congrFun hs₁_mem _
  rw [hs₁_mem] at hs₂_tot
  have hmul : (36 * (Nat.log 2 I.n + 1) + 28) *
        totalHeapSize I.n I.terminals.length I.m x.mem =
      (36 * (Nat.log 2 I.n + 1) + 28) * totalHeapSize I.n I.terminals.length I.m s₂.mem +
      (36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) := by
    rw [← hs₂_tot, hsz0_eq, Nat.mul_add]
  omega

/-- State properties after `extractUnusedCode` needed to invoke `contractStepCode_spec`. -/
private structure ContractMid (I : WeightedInstance) (cur₁ : ℕ) (st : DAGState)
    (s₂ : Data 40) : Prop where
  input : InputMem I s₂.mem
  rank : ∀ v, v < I.n → s₂.mem (rankBase I.n I.terminals.length I.m + v) =
    (canonicalTopoOrder I.adj I.terminals).idxOf v
  rev_off : ∀ v, v ≤ I.n → s₂.mem (revOffBase I.n I.terminals.length I.m + v) =
    revOffset I.adj I.terminals v
  rev_edge : ∀ v, v < I.n → ∀ pos (hpos : pos < revDegOf I.adj I.terminals v),
    s₂.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + pos) =
      ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[pos]'(by
        rw [List.length_reverse]; exact hpos)
  rc : s₂.mem (remCapBase I.n I.terminals.length I.m + cur₁) = st.remCap.getD cur₁ 0
  regs_rCurTerm_eq : s₂.regs rCurTerm = cur₁
  regs_rRem_eq : s₂.regs rRem = st.rem
  regs_rHBase_eq : s₂.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1)
  regs_rOuterDone_eq : s₂.regs rOuterDone = 0

/-- Extracts `ContractMid` for `s₂` from `MainInv` and the frame properties of `s₁`, `s₂`. -/
private theorem mainLoopBody_contract_mid {I : WeightedInstance} {cur cur₁ : ℕ} {st : DAGState}
    {x s₁ s₂ : Data 40} (hinv : MainInv I 0 cur st x) (hcur_lt : cur₁ < I.terminals.length)
    (hs₁_cur : s₁.regs rCurTerm = cur₁)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1))
    (hs₁_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → s₁.regs r = x.regs r)
    (hs₂_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → s₂.mem a = x.mem a)
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → s₂.regs r = s₁.regs r) :
    ContractMid I cur₁ st s₂ :=
  ⟨hinv.input.of_eq_below fun a ha => hs₂_below a (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
        rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega),
   fun v hv => (hs₂_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
      omega)).trans (hinv.rank v hv),
   fun v hv => (hs₂_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase]; omega)).trans
      (hinv.rev_off v hv),
   fun v hv pos hpos => by
      have h1 := revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)
      rw [revOffset_succ] at h1
      have h2 : revOffset I.adj I.terminals I.n ≤ I.m := revOffset_n_le_m I.adj I.terminals
      exact (hs₂_below _ (by simp only [heapSizeBase, remCapBase, usedBase]; omega)).trans
        (hinv.rev_edge v hv pos hpos),
   (hs₂_below _ (by simp only [heapSizeBase]; omega)).trans (hinv.rem_cap cur₁ hcur_lt),
   (hs₂_reg rCurTerm (by decide) (by decide) (by decide) (by decide)).trans hs₁_cur,
   (hs₂_reg rRem (by decide) (by decide) (by decide) (by decide)).trans
     ((hs₁_reg rRem (by decide) (by decide) (by decide)).trans hinv.regs_rRem_eq),
   (hs₂_reg rHBase (by decide) (by decide) (by decide) (by decide)).trans hs₁_hb,
   (hs₂_reg rOuterDone (by decide) (by decide) (by decide) (by decide)).trans
     ((hs₁_reg rOuterDone (by decide) (by decide) (by decide)).trans hinv.regs_rOuterDone_eq)⟩

/-- Static read-only fields preserved by `contractStepCode`. -/
private structure ContractStatic (I : WeightedInstance) (z : Data 40) : Prop where
  input : InputMem I z.mem
  out_header : z.mem (outBase I.n I.terminals.length I.m) = I.n
  rank : ∀ v, v < I.n → z.mem (rankBase I.n I.terminals.length I.m + v) =
    (canonicalTopoOrder I.adj I.terminals).idxOf v
  rev_off : ∀ v, v ≤ I.n → z.mem (revOffBase I.n I.terminals.length I.m + v) =
    revOffset I.adj I.terminals v
  rev_edge : ∀ v, v < I.n → ∀ pos (hpos : pos < revDegOf I.adj I.terminals v),
    z.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + pos) =
      ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[pos]'(by
        rw [List.length_reverse]; exact hpos)

/-- Proves `ContractStatic` for `z` from `hother_below`. -/
private theorem mainLoopBody_contract_static {I : WeightedInstance} {cur cur₁ p : ℕ}
    {st : DAGState} {x z : Data 40} (hinv : MainInv I 0 cur st x)
    (hcur_lt : cur₁ < I.terminals.length) (hp_lt : p < I.n)
    (hother_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m →
      a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + cur₁ → z.mem a = x.mem a) :
    ContractStatic I z :=
  ⟨hinv.input.of_eq_below fun a ha => hother_below a
      (by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
            rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)
      (by simp only [partBase]; omega)
      (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
            inDegBase, fwdOffBase, isTermBase, partBase]; omega)
      (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase, rankBase,
            queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega),
   (hother_below _
      (by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
            rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)
      (by simp only [partBase]; omega)
      (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
            inDegBase, fwdOffBase, isTermBase, partBase]; omega)
      (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase, rankBase,
            queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)).trans hinv.out_header,
   fun v hv => (hother_below _
      (by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
          omega)
      (by simp only [rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega)
      (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase]; omega)
      (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]; omega)).trans
      (hinv.rank v hv),
   fun v hv => (hother_below _
      (by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase]; omega)
      (by simp only [revOffBase, rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega)
      (by simp only [usedBase, revEdgeBase, revCurBase]; omega)
      (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase]; omega)).trans
      (hinv.rev_off v hv),
   fun v hv pos hpos => by
      have h1 := revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)
      rw [revOffset_succ] at h1
      have h2 : revOffset I.adj I.terminals I.n ≤ I.m := revOffset_n_le_m I.adj I.terminals
      exact (hother_below _
        (by simp only [heapSizeBase, remCapBase, usedBase]; omega)
        (by simp only [revEdgeBase, revCurBase, revOffBase, rankBase, queueBase, inDegBase,
              fwdOffBase, isTermBase]; omega)
        (by simp only [usedBase]; omega)
        (by simp only [remCapBase, usedBase]; omega)).trans (hinv.rev_edge v hv pos hpos)⟩

/-- Preserves `HeapInv` for every terminal `j < k` across one contraction step. -/
private theorem mainLoopBody_contract_heaps {I : WeightedInstance} {cur cur₁ p : ℕ}
    {st : DAGState} {x s₁ s₂ z : Data 40} (hinv : MainInv I 0 cur st x)
    (hcur_lt : cur₁ < I.terminals.length) (hp_lt : p < I.n)
    (hs₁_mem : s₁.mem = x.mem)
    (hs₂_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → s₂.mem a = s₁.mem a)
    (hz_heap_c : HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v) (st.used.set p true) cur₁
      ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++ st.heaps.getD cur₁ []) z.mem)
    (hz_out : ∀ a, a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + cur₁ →
      ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → z.mem a = s₂.mem a) :
    ∀ j, j < I.terminals.length →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v) (st.used.set p true) j
        ((st.heaps.set cur₁ ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++
          st.heaps.getD cur₁ [])).getD j []) z.mem := by
  intro j hj
  rw [getD_set_eq st.heaps (by rw [hinv.valid.heaps_len]; exact hcur_lt)
    (by rw [hinv.valid.heaps_len]; exact hj)]
  by_cases hjc : j = cur₁
  · subst hjc; simp only [↓reduceIte]; exact hz_heap_c
  · simp only [hjc, ↓reduceIte]
    have hge_eq : ∀ a, heapSizeBase I.n I.terminals.length I.m ≤ a →
        ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → z.mem a = x.mem a := by
      intro a ha hnot
      refine (hz_out a (by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase,
          revOffBase, rankBase, queueBase, inDegBase, fwdOffBase, isTermBase] at ha; omega)
        (by simp only [heapSizeBase, remCapBase] at ha; omega)
        (by simp only [heapSizeBase] at ha; omega) hnot).trans
        ((hs₂_out a hnot).trans (congrFun hs₁_mem a))
    refine (hinv.heaps j hj).congr
      (hge_eq _ (by omega) (not_inHeapRegion_size_of_ne hj hjc))
      (fun u hu => hge_eq _ (by simp only [inHeapBase]; omega)
        (not_inHeapRegion_inHeap_of_ne hcur_lt hj hu hjc))
      (fun pos h1 h2 => hge_eq _ (by simp only [heapDataBase, inHeapBase]; omega)
        (not_inHeapRegion_data_of_ne hcur_lt h1 h2 hjc))
      (fun _ => Iff.rfl) fun u hu hun => ?_
    have hu_lt : u < I.n := hinv.valid.heaps_lt j hj u hu
    rw [getD_set_eq st.used (by rw [hinv.valid.used_len]; exact hp_lt)
      (by rw [hinv.valid.used_len]; exact hu_lt)] at hun
    by_cases hup : u = p
    · subst hup; simp only [↓reduceIte, Bool.true_eq_false] at hun
    · simpa only [hup, ↓reduceIte] using hun

/-- Updated `part`, `used`, and `remCap` array invariants after one contraction step. -/
private theorem mainLoopBody_contract_arrays {I : WeightedInstance} {cur cur₁ p : ℕ}
    {st : DAGState} {x z : Data 40} (hinv : MainInv I 0 cur st x)
    (hcur_lt : cur₁ < I.terminals.length) (hp_lt : p < I.n)
    (hz_part_p : z.mem (partBase I.n I.terminals.length I.m + p) = I.terminals[cur₁]'hcur_lt)
    (hz_used_p : z.mem (usedBase I.n I.terminals.length I.m + p) = 1)
    (hz_rc_c : z.mem (remCapBase I.n I.terminals.length I.m + cur₁) =
      st.remCap.getD cur₁ 0 - I.weights.getD p 0)
    (hother_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m →
      a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + cur₁ → z.mem a = x.mem a) :
    (∀ v, v < I.n → z.mem (partBase I.n I.terminals.length I.m + v) =
      (st.part.set p (I.terminals.getD cur₁ 0)).getD v 0) ∧
    (∀ v, v < I.n → z.mem (usedBase I.n I.terminals.length I.m + v) =
      if (st.used.set p true).getD v true then 1 else 0) ∧
    (∀ j, j < I.terminals.length → z.mem (remCapBase I.n I.terminals.length I.m + j) =
      (st.remCap.set cur₁ (st.remCap.getD cur₁ 0 - I.weights.getD p 0)).getD j 0) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun j hj => ?_⟩
  · rw [getD_set_eq st.part (by rw [hinv.valid.part_len]; exact hp_lt)
      (by rw [hinv.valid.part_len]; exact hv), List.getD_eq_getElem _ _ hcur_lt]
    by_cases hvp : v = p
    · subst hvp; simp only [↓reduceIte]; exact hz_part_p
    · simp only [hvp, ↓reduceIte]
      exact (hother_below _
        (by simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
              rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega) (by omega)
        (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
              inDegBase, fwdOffBase, isTermBase]; omega)
        (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase, rankBase,
              queueBase, inDegBase, fwdOffBase, isTermBase]; omega)).trans (hinv.part v hv)
  · rw [getD_set_eq st.used (by rw [hinv.valid.used_len]; exact hp_lt)
      (by rw [hinv.valid.used_len]; exact hv)]
    by_cases hvp : v = p
    · subst hvp; simp only [↓reduceIte]; exact hz_used_p
    · simp only [hvp, ↓reduceIte]
      exact (hother_below _ (by simp only [heapSizeBase, remCapBase]; omega)
        (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
              inDegBase, fwdOffBase, isTermBase]; omega)
        (by omega) (by simp only [remCapBase]; omega)).trans (hinv.used v hv)
  · rw [getD_set_eq st.remCap (by rw [hinv.valid.remCap_len]; exact hcur_lt)
      (by rw [hinv.valid.remCap_len]; exact hj)]
    by_cases hjc : j = cur₁
    · subst hjc; simp only [↓reduceIte]; exact hz_rc_c
    · simp only [hjc, ↓reduceIte]
      exact (hother_below _ (by simp only [heapSizeBase]; omega)
        (by simp only [remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase, rankBase,
              queueBase, inDegBase, fwdOffBase, isTermBase]; omega)
        (by simp only [remCapBase]; omega) (by omega)).trans (hinv.rem_cap j hj)

/-- Rebuilds `MainInv` after one successful contraction step. -/
private theorem mainLoopBody_contract_inv {I : WeightedInstance} {cur cur₁ p : ℕ}
    {st : DAGState} {x s₁ s₂ z : Data 40} (hinv : MainInv I 0 cur st x)
    (hcur_lt : cur₁ < I.terminals.length) (hp_lt : p < I.n)
    (hs₁_pre : ∀ j, j < cur₁ → st.remCap.getD j 0 = 0) (hs₁_mem : s₁.mem = x.mem)
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂)
    (hs₂_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → s₂.mem a = s₁.mem a)
    (hs₂_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → s₂.mem a = x.mem a)
    (hmid : ContractMid I cur₁ st s₂)
    (hz_part_p : z.mem (partBase I.n I.terminals.length I.m + p) = I.terminals[cur₁]'hcur_lt)
    (hz_used_p : z.mem (usedBase I.n I.terminals.length I.m + p) = 1)
    (hz_rc_c : z.mem (remCapBase I.n I.terminals.length I.m + cur₁) =
      st.remCap.getD cur₁ 0 - I.weights.getD p 0)
    (hz_rem : z.regs rRem = st.rem - 1)
    (hz_heap_c : HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v) (st.used.set p true) cur₁
      ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++ st.heaps.getD cur₁ []) z.mem)
    (hz_out : ∀ a, a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + cur₁ →
      ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → z.mem a = s₂.mem a)
    (hz_reg : ∀ r : Fin 40,
      r.val < 33 → r ≠ rRem → r ≠ rJ → r ≠ rJEnd → r ≠ rP → z.regs r = s₂.regs r) :
    MainInv I 0 cur₁
      { part := st.part.set p (I.terminals.getD cur₁ 0)
        used := st.used.set p true
        remCap := st.remCap.set cur₁ (st.remCap.getD cur₁ 0 - I.weights.getD p 0)
        heaps := st.heaps.set cur₁
          ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++ st.heaps.getD cur₁ [])
        rem := st.rem - 1 } z := by
  have hother_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m →
      a ≠ partBase I.n I.terminals.length I.m + p →
      a ≠ usedBase I.n I.terminals.length I.m + p →
      a ≠ remCapBase I.n I.terminals.length I.m + cur₁ → z.mem a = x.mem a :=
    fun a ha h1 h2 h3 => (hz_out a h1 h2 h3 (not_inHeapRegion_of_lt ha)).trans (hs₂_below a ha)
  have hstat := mainLoopBody_contract_static hinv hcur_lt hp_lt hother_below
  obtain ⟨hz_part, hz_used, hz_rc⟩ :=
    mainLoopBody_contract_arrays hinv hcur_lt hp_lt hz_part_p hz_used_p hz_rc_c hother_below
  refine ⟨dagValid_contract hinv.valid hcur_lt,
    hs₂_L.of_eq fun r hr => hz_reg r (by omega)
      (fun h => by rw [h] at hr; exact absurd hr (by decide))
      (fun h => by rw [h] at hr; exact absurd hr (by decide))
      (fun h => by rw [h] at hr; exact absurd hr (by decide))
      (fun h => by rw [h] at hr; exact absurd hr (by decide)),
    hstat.input, hstat.out_header, hz_part, hstat.rank, hstat.rev_off, hstat.rev_edge, hz_used,
    hz_rc, ?_, ?_, mainLoopBody_contract_heaps hinv hcur_lt hp_lt hs₁_mem hs₂_out hz_heap_c hz_out,
    .inl rfl, fun h => by omega, Nat.le_of_lt hcur_lt,
    (hz_reg rCurTerm (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hmid.regs_rCurTerm_eq,
    hz_rem,
    (hz_reg rOuterDone (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hmid.regs_rOuterDone_eq,
    (hz_reg rHBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hmid.regs_rHBase_eq⟩
  · intro j hj
    rw [getD_set_eq st.remCap (by rw [hinv.valid.remCap_len]; exact hcur_lt)
      (by rw [hinv.valid.remCap_len]; exact hj)]
    by_cases hjc : j = cur₁
    · subst hjc; simp only [↓reduceIte]; exact (Nat.sub_le _ _).trans (hinv.rem_cap_le j hj)
    · simp only [hjc, ↓reduceIte]; exact hinv.rem_cap_le j hj
  · intro j hj
    rw [getD_set_eq st.remCap (by rw [hinv.valid.remCap_len]; exact hcur_lt)
      (by rw [hinv.valid.remCap_len]; omega)]
    simp only [show j ≠ cur₁ by omega, ↓reduceIte]; exact hs₁_pre j hj

/-- Amortized potential drop across one contraction step. -/
private theorem mainLoopBody_contract_pot {I : WeightedInstance} {cur cur₁ sz₁ p : ℕ}
    {st : DAGState} {x s₁ s₂ z : Data 40} (hinv : MainInv I 0 cur st x)
    (hrem_pos : 0 < st.rem) (hcur_ge : cur ≤ cur₁) (hcur_lt : cur₁ < I.terminals.length)
    (hp_lt : p < I.n) (hp_un : st.used.getD p true = false) (hs₁_mem : s₁.mem = x.mem)
    (hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem +
      (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) =
      totalHeapSize I.n I.terminals.length I.m s₁.mem)
    (hz_tot : totalHeapSize I.n I.terminals.length I.m z.mem ≤
      totalHeapSize I.n I.terminals.length I.m s₂.mem + revDegOf I.adj I.terminals p) :
    (10 * (cur₁ - cur) +
      (36 * (Nat.log 2 I.n + 1) + 28) *
        (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) +
      (20 * Nat.log 2 I.n + 24) * revDegOf I.adj I.terminals p + 50) + 2 +
    mainPotential I 0 cur₁
      { part := st.part.set p (I.terminals.getD cur₁ 0)
        used := st.used.set p true
        remCap := st.remCap.set cur₁ (st.remCap.getD cur₁ 0 - I.weights.getD p 0)
        heaps := st.heaps.set cur₁
          ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++ st.heaps.getD cur₁ [])
        rem := st.rem - 1 } z.mem ≤
    mainPotential I 0 cur st x.mem := by
  simp only [mainPotential]
  rw [hs₁_mem] at hs₂_tot
  have hunsc := unscannedEdges_set_true hinv.valid.used_len hp_lt hp_un
  set H := Nat.log 2 I.n + 1
  have hlog_le : (20 * Nat.log 2 I.n + 24) * revDegOf I.adj I.terminals p ≤
      (20 * H + 24) * revDegOf I.adj I.terminals p := Nat.mul_le_mul_right _ (by omega)
  have hsz0_eq : s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) =
      x.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) := congrFun hs₁_mem _
  have hpop_eq : (36 * H + 28) * totalHeapSize I.n I.terminals.length I.m x.mem =
      (36 * H + 28) * totalHeapSize I.n I.terminals.length I.m s₂.mem +
      (36 * H + 28) * (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) := by
    rw [← hs₂_tot, hsz0_eq, Nat.mul_add]
  have htot_mul : (36 * H + 28) * totalHeapSize I.n I.terminals.length I.m z.mem ≤
      (36 * H + 28) * totalHeapSize I.n I.terminals.length I.m s₂.mem +
      (36 * H + 28) * revDegOf I.adj I.terminals p :=
    (Nat.mul_le_mul_left _ hz_tot).trans_eq (Nat.mul_add ..)
  have hunsc_mul : (56 * H + 52) * unscannedEdges I st.used =
      (56 * H + 52) * unscannedEdges I (st.used.set p true) +
      (56 * H + 52) * revDegOf I.adj I.terminals p := by rw [← hunsc, Nat.mul_add]
  have hedge_split : (56 * H + 52) * revDegOf I.adj I.terminals p =
      (36 * H + 28) * revDegOf I.adj I.terminals p +
      (20 * H + 24) * revDegOf I.adj I.terminals p := by rw [← Nat.add_mul]; congr 1; omega
  omega

/-- Case `rJ = 1` of `mainLoopBody_spec`: executes `contractStepCode` on unused vertex `p`. -/
private theorem mainLoopBody_contract {I : WeightedInstance} {w cur cur₁ sz₁ : ℕ} {st : DAGState}
    {x s₁ s₂ : Data 40} (hfit : FitsEnvelope I w)
    (hcap_fit : ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0))
    (hinv : MainInv I 0 cur st x) (hrem0 : st.rem ≠ 0)
    (hcur_ge : cur ≤ cur₁) (hcur_lt : cur₁ < I.terminals.length)
    (hact : firstActiveTerminal st.remCap = some cur₁)
    (hs₁_ex : ExecWithin w advanceActiveTermCode x s₁ (10 * (cur₁ - cur) + 12))
    (hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁) (hs₁_cur : s₁.regs rCurTerm = cur₁)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + cur₁ * (I.n + 1))
    (hs₁_pre : ∀ j, j < cur₁ → st.remCap.getD j 0 = 0) (hs₁_mem : s₁.mem = x.mem)
    (hs₁_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rCurTerm → r ≠ rHBase → s₁.regs r = x.regs r)
    (hs₂_ex : ExecWithin w extractUnusedCode s₁ s₂
      ((36 * (Nat.log 2 I.n + 1) + 28) *
        (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) + 11))
    (hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem +
      (s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁) - sz₁) =
      totalHeapSize I.n I.terminals.length I.m s₁.mem)
    (hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂) (hj1 : s₂.regs rJ = 1)
    (hp_lt : s₂.regs rP < I.n) (hp_un : st.used.getD (s₂.regs rP) true = false)
    (hextr : extractMinUnused (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used (st.heaps.getD cur₁ []) = some (s₂.regs rP))
    (hs₂_heap_cur : HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (st.used.set (s₂.regs rP) true) cur₁ (st.heaps.getD cur₁ []) s₂.mem)
    (hs₂_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m cur₁ a → s₂.mem a = s₁.mem a)
    (hs₂_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → s₂.mem a = x.mem a)
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rJEnd → r ≠ rP → s₂.regs r = s₁.regs r) :
    MainLoopBodyPost I w cur st x := by
  set p := s₂.regs rP
  set sz₀ := s₁.mem (heapSizeBase I.n I.terminals.length I.m + cur₁)
  have hcur_end : cur₁ ≠ I.terminals.length := by omega
  have hmid := mainLoopBody_contract_mid hinv hcur_lt hs₁_cur hs₁_hb hs₁_reg hs₂_below hs₂_reg
  obtain ⟨y, hy_ex, hy_part_p, hy_used_p, hy_rc_c, hy_rem, hy_heap_c, hy_tot, hy_out, hy_reg⟩ :=
    contractStepCode_spec hfit hcur_lt hp_lt hinv.valid.rem_le
      ((hcap_fit cur₁ hcur_lt).of_le (hinv.rem_cap_le cur₁ hcur_lt)) hs₂_L hmid.input hmid.rank
      hmid.rev_off hmid.rev_edge hmid.rc hs₂_heap_cur hmid.regs_rCurTerm_eq rfl hmid.regs_rRem_eq
        hmid.regs_rHBase_eq
  have hbody : ∃ z, ExecWithin w mainLoopBody x z
      (10 * (cur₁ - cur) + (36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) +
        (20 * Nat.log 2 I.n + 24) * revDegOf I.adj I.terminals p + 50) ∧ z = y := by
    apply WP.exists_execWithin; unfold mainLoopBody
    wram_exec [hinv.layout.regs_cZero_eq, hinv.regs_rRem_eq, hrem0]
    apply WP.of_execWithin hs₁_ex
    wram_exec [hs₁_L.regs_rK_eq, hs₁_cur, hcur_end]
    apply WP.of_execWithin hs₂_ex
    wram_exec [hs₂_L.regs_cZero_eq, hj1]
    apply WP.of_execWithin hy_ex
    exact ⟨by dsimp only [sz₀]; omega, rfl⟩
  obtain ⟨z, hz_ex, rfl⟩ := hbody
  have hst'_eq :
      ({ part := st.part.set p (I.terminals.getD cur₁ 0)
         used := st.used.set p true
         remCap := st.remCap.set cur₁ (st.remCap.getD cur₁ 0 - I.weights.getD p 0)
         heaps := st.heaps.set cur₁
           ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++ st.heaps.getD cur₁ [])
         rem := st.rem - 1 } : DAGState) =
      dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (nonTerminalInNeighbors I.adj I.terminals) st := by
    unfold dagStep; simp only [hrem0, ↓reduceIte, hact]
    rw [show extractMinUnused (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      st.used (st.heaps.getD cur₁ []) = some p from hextr]
  exact ⟨0, cur₁, _, z,
    10 * (cur₁ - cur) + (36 * (Nat.log 2 I.n + 1) + 28) * (sz₀ - sz₁) +
      (20 * Nat.log 2 I.n + 24) * revDegOf I.adj I.terminals p + 50,
    hz_ex,
    mainLoopBody_contract_inv hinv hcur_lt hp_lt hs₁_pre hs₁_mem hs₂_L hs₂_out hs₂_below hmid
      hy_part_p hy_used_p hy_rc_c hy_rem hy_heap_c hy_out hy_reg,
    mainLoopBody_contract_pot hinv (by omega) hcur_ge hcur_lt hp_lt hp_un hs₁_mem hs₂_tot hy_tot,
    by dsimp only; omega, .inr ⟨rfl, by omega, hst'_eq⟩⟩

private theorem mainLoopBody_spec {I : WeightedInstance} {w cur : ℕ} {st : DAGState} {x : Data 40}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) (hfit : FitsEnvelope I w)
    (hcap_fit : ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0))
    (hinv : MainInv I 0 cur st x) :
    MainLoopBodyPost I w cur st x := by
  by_cases hrem0 : st.rem = 0
  · exact mainLoopBody_remZero hinv hrem0
  · obtain ⟨cur₁, s₁, hcur_ge, hcur_le, hs₁_ex, hs₁_cur, hs₁_hb, hs₁_pre, hs₁_pos, hs₁_mem,
      hs₁_reg⟩ := advanceActiveTermCode_spec hfit hinv.cur_le hinv.layout hinv.rem_cap hinv.pre_zero
        hinv.regs_rCurTerm_eq hinv.regs_rHBase_eq
    have hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁ := hinv.layout.of_eq fun r hr =>
      hs₁_reg r (by omega) (fun h => by rw [h] at hr; exact absurd hr (by decide))
        (fun h => by rw [h] at hr; exact absurd hr (by decide))
    by_cases hcur_end : cur₁ = I.terminals.length
    · exact mainLoopBody_noActive hinv hrem0 hcur_ge hcur_le hcur_end hs₁_ex hs₁_L hs₁_cur
        hs₁_hb hs₁_pre hs₁_mem hs₁_reg
    · have hcur_lt : cur₁ < I.terminals.length := by omega
      have hact : firstActiveTerminal st.remCap = some cur₁ :=
        firstActiveTerminal_eq_some (by rw [hinv.valid.remCap_len]; exact hcur_lt)
          (hs₁_pos hcur_lt) hs₁_pre
      obtain ⟨sz₁, s₂, _, hs₂_ex, _, hs₂_tot, hs₂_j, hs₂_j0, hs₂_j1, hs₂_out, hs₂_reg⟩ :=
        extractUnusedCode_spec hfit hcur_lt hinv.valid.used_len (hinv.valid.heaps_lt cur₁ hcur_lt)
          (rank_inj_of_acyclic hvalid hacyc) hs₁_L (hs₁_mem.symm ▸ hinv.rank)
          (hs₁_mem.symm ▸ hinv.used) (hs₁_mem.symm ▸ hinv.heaps cur₁ hcur_lt) hs₁_cur hs₁_hb
      have hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂ := hs₁_L.of_eq fun r hr =>
        hs₂_reg r (by omega) (fun h => by rw [h] at hr; exact absurd hr (by decide))
          (fun h => by rw [h] at hr; exact absurd hr (by decide))
          (fun h => by rw [h] at hr; exact absurd hr (by decide))
      have hs₂_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → s₂.mem a = x.mem a :=
        fun a ha => (hs₂_out a (not_inHeapRegion_of_lt ha)).trans (congrFun hs₁_mem a)
      rcases hs₂_j with hj0 | hj1
      · obtain ⟨hnone, hs₂_heap_cur⟩ := hs₂_j0 hj0
        exact mainLoopBody_emptyHeap hinv hrem0 hcur_ge hcur_lt hact hs₁_ex hs₁_L hs₁_cur hs₁_hb
          hs₁_pre hs₁_mem hs₁_reg hs₂_ex hs₂_tot hs₂_L hj0 hnone hs₂_heap_cur hs₂_out hs₂_reg
      · obtain ⟨hp_lt, hp_un, hextr, hs₂_heap_cur⟩ := hs₂_j1 hj1
        exact mainLoopBody_contract hfit hcap_fit hinv hrem0 hcur_ge hcur_lt hact hs₁_ex hs₁_L
          hs₁_cur hs₁_hb hs₁_pre hs₁_mem hs₁_reg hs₂_ex hs₂_tot hs₂_L hj1 hp_lt hp_un hextr
          hs₂_heap_cur hs₂_out hs₂_below hs₂_reg

/-! ### Outer while loop and `mainLoopCode` specification -/

/-- Exit case of `mainLoopWhile` when `done = 1`. -/
private theorem mainLoopWhile_exit {I : WeightedInstance} {w cur t : ℕ} {st : DAGState}
    {x : Data 40} (hinv : MainInv I 1 cur st x) :
    let final := (dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (nonTerminalInNeighbors I.adj I.terminals))^[t] st
    ∃ y, ExecWithin w mainLoopWhile x y (mainPotential I 1 cur st x.mem + 2) ∧
      y.regs rOutB = outBase I.n I.terminals.length I.m ∧
      y.mem (outBase I.n I.terminals.length I.m) = I.n ∧
      (∀ v, v < I.n → y.mem (partBase I.n I.terminals.length I.m + v) = final.part.getD v 0) ∧
      final.part.length = I.n := by
  have hfix := hinv.done_fixed rfl
  have hcond : ¬ (Cond.eq rOuterDone cZero).Holds x := by
    simp only [Cond.Holds]; rw [hinv.regs_rOuterDone_eq, hinv.layout.regs_cZero_eq]; decide
  apply WP.exists_execWithin; unfold mainLoopWhile; apply WP.loop_exit hcond
  refine ⟨by omega, hinv.layout.regs_rOutB_eq, hinv.out_header,
    fun v hv => by rw [dagStep_iterate_of_fixed hfix t]; exact hinv.part v hv,
    by rw [dagStep_iterate_of_fixed hfix t]; exact hinv.valid.part_len⟩

private theorem mainLoopWhile_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) (hfit : FitsEnvelope I w)
    (hcap_fit : ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0))
    (fuel done cur t : ℕ) (st : DAGState) (x : Data 40)
    (hfuel : st.rem + (1 - done) ≤ fuel) (ht : st.rem ≤ t)
    (hinv : MainInv I done cur st x) :
    let rank := fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v
    let inAdj := nonTerminalInNeighbors I.adj I.terminals
    let final := (dagStep I rank inAdj)^[t] st
    ∃ y, ExecWithin w mainLoopWhile x y (mainPotential I done cur st x.mem + 2) ∧
      y.regs rOutB = outBase I.n I.terminals.length I.m ∧
      y.mem (outBase I.n I.terminals.length I.m) = I.n ∧
      (∀ v, v < I.n → y.mem (partBase I.n I.terminals.length I.m + v) = final.part.getD v 0) ∧
      final.part.length = I.n := by
  induction fuel generalizing done cur t st x with
  | zero =>
    have hdone1 : done = 1 := by rcases hinv.done_bin with h0 | h1 <;> omega
    subst hdone1; exact mainLoopWhile_exit hinv
  | succ fuel ih =>
    rcases hinv.done_bin with hdone0 | hdone1
    · subst hdone0
      have hcond : (Cond.eq rOuterDone cZero).Holds x := by
        simp only [Cond.Holds]; rw [hinv.regs_rOuterDone_eq, hinv.layout.regs_cZero_eq]
      obtain ⟨done', cur', st', s₁, cost, hs₁_ex, hs₁_inv, hpot, hdec, hstep⟩ :=
        mainLoopBody_spec hvalid hacyc hfit hcap_fit hinv
      rcases hstep with ⟨rfl, hst_eq⟩ | ⟨rfl, hrem_pos, hst'_eq⟩
      · rw [hst_eq] at hs₁_inv hpot hdec
        obtain ⟨y, hy_ex, hy_outB, hy_hdr, hy_part, hy_len⟩ :=
          ih 1 cur' t st s₁ (by omega) ht hs₁_inv
        apply WP.exists_execWithin; unfold mainLoopWhile; apply WP.loop_iter hcond
        apply WP.of_execWithin hs₁_ex; apply WP.of_execWithin hy_ex
        exact ⟨by omega, hy_outB, hy_hdr, hy_part, hy_len⟩
      · obtain ⟨y, hy_ex, hy_outB, hy_hdr, hy_part, hy_len⟩ :=
          ih 0 cur' (t - 1) st' s₁ (by omega) (by omega) hs₁_inv
        have hiter_eq : (dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
            (nonTerminalInNeighbors I.adj I.terminals))^[t] st =
            (dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
              (nonTerminalInNeighbors I.adj I.terminals))^[t - 1] st' := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, hst'_eq]
        apply WP.exists_execWithin; unfold mainLoopWhile; apply WP.loop_iter hcond
        apply WP.of_execWithin hs₁_ex; apply WP.of_execWithin hy_ex
        exact ⟨by omega, hy_outB, hy_hdr, by simpa only [hiter_eq] using hy_part,
          by simpa only [hiter_eq] using hy_len⟩
    · subst hdone1; exact mainLoopWhile_exit hinv

/-- Establishes the initial `MainInv` from `InitHeapsState` after register initialization. -/
private theorem mainLoop_init_inv {I : WeightedInstance} {x s₁ : Data 40}
    (hvalid : I.IsValid) (hx : InitHeapsState I x)
    (hs₁_mem : s₁.mem = x.mem)
    (hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁)
    (hs₁_cur : s₁.regs rCurTerm = 0) (hs₁_rem : s₁.regs rRem = I.n - I.terminals.length)
    (hs₁_done : s₁.regs rOuterDone = 0)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + 0 * (I.n + 1)) :
    MainInv I 0 0 (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)) s₁ := by
  refine ⟨dagValid_init hvalid, hs₁_L, hs₁_mem.symm ▸ hx.input, hs₁_mem.symm ▸ hx.out_header, ?_,
    hs₁_mem.symm ▸ hx.rank, hs₁_mem.symm ▸ hx.rev_off, hs₁_mem.symm ▸ hx.rev_edge, ?_,
    hs₁_mem.symm ▸ hx.rem_cap, fun _ _ => le_rfl, fun _ hj => by omega, hs₁_mem.symm ▸ hx.heaps,
    .inl rfl, fun h => by omega, Nat.zero_le _, hs₁_cur,
    hs₁_rem.trans (initDAGState_rem_eq hvalid _).symm, hs₁_done, hs₁_hb⟩
  · intro v hv
    rw [hs₁_mem, hx.part v hv,
      show (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).part =
        List.range I.n from rfl,
      List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hv), List.getElem_range]
  · intro v hv
    rw [hs₁_mem, hx.used v hv,
      show (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used =
        (List.range I.n).map (fun u => I.terminals.contains u) from rfl,
      List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv),
      List.getElem_map, List.getElem_range]

/-- Initial amortized potential bound from `InitHeapsState`. -/
private theorem mainLoop_init_pot {I : WeightedInstance} {x : Data 40}
    (hvalid : I.IsValid) (hx : InitHeapsState I x) :
    mainPotential I 0 0 (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)) x.mem ≤
      60 * I.n + (56 * Nat.log 2 I.n + 108) * I.m + 60 := by
  have hk_le : I.terminals.length ≤ I.n := terminals_length_le_n hvalid
  simp only [mainPotential, Nat.sub_zero]
  rw [initDAGState_rem_eq hvalid _]
  set H := Nat.log 2 I.n + 1
  have h1 : (36 * H + 28) * totalHeapSize I.n I.terminals.length I.m x.mem ≤
      (56 * H + 52) * totalHeapSize I.n I.terminals.length I.m x.mem :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (56 * H + 52) * totalHeapSize I.n I.terminals.length I.m x.mem +
      (56 * H + 52) * unscannedEdges I
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used ≤ (56 * H + 52) * I.m := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hx.budget
  have h3 : 56 * H + 52 = 56 * Nat.log 2 I.n + 108 := by omega
  rw [← h3]; omega

/-- Specification of `mainLoopCode` from `InitHeapsState I x`: computes `glDAGPartition I` at
`rOutB` in `60 * n + (56 * Nat.log 2 n + 108) * m + 66` instructions. -/
theorem mainLoopCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) (hfit : FitsEnvelope I w)
    (hcap_fit : ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0))
    {x : Data 40} (hx : InitHeapsState I x) :
    ∃ y, ExecWithin w mainLoopCode x y
        (60 * I.n + (56 * Nat.log 2 I.n + 108) * I.m + 66) ∧
      outputList y.mem (y.regs rOutB) = glDAGPartition I ∧
      Fits w (y.regs rOutB + (glDAGPartition I).length) := by
  have hk_le : I.terminals.length ≤ I.n := terminals_length_le_n hvalid
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hf_rem : Fits w (I.n - I.terminals.length) := hfit.of_le (by omega)
  set inAdj := nonTerminalInNeighbors I.adj I.terminals
  set initSt := initDAGState I inAdj
  apply WP.exists_execWithin; unfold mainLoopCode
  wram_exec [hx.layout.regs_cZero_eq, hx.layout.regs_rN_eq, hx.layout.regs_rK_eq,
    hx.layout.regs_rHeapDatB_eq]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; rfl
  have hinv0 : MainInv I 0 0 initSt s₁ :=
    mainLoop_init_inv hvalid hx hs₁_mem (hx.layout.of_eq fun r hr => by subst hs₁; wram_simp)
      (by subst hs₁; wram_simp) (by subst hs₁; wram_simp) (by subst hs₁; wram_simp)
      (by rw [hs₁, Data.set_regs_self]; omega)
  obtain ⟨y, hy_ex, hy_outB, hy_hdr, hy_part, hy_len⟩ :=
    mainLoopWhile_spec hvalid hacyc hfit hcap_fit (initSt.rem + 1) 0 0 I.n initSt s₁
      le_rfl (by rw [initDAGState_rem_eq hvalid inAdj]; omega) hinv0
  have hpot0 := mainLoop_init_pot hvalid hx
  apply WP.of_execWithin hy_ex
  refine ⟨by rw [hs₁_mem]; dsimp only [initSt, inAdj]; omega, ?_, ?_⟩
  · rw [show glDAGPartition I =
      ((dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v) inAdj)^[I.n]
        initSt).part from rfl]
    refine List.ext_getElem (by rw [length_outputList, hy_outB, hy_hdr, hy_len]) fun v hv _ => ?_
    rw [length_outputList, hy_outB, hy_hdr] at hv
    rw [getElem_outputList _ _ _ (by rw [length_outputList, hy_outB, hy_hdr]; exact hv), hy_outB]
    have hget := hy_part v hv
    rw [List.getD_eq_getElem _ _ (by rw [hy_len]; exact hv)] at hget
    exact hget
  · have hlen_gl : (glDAGPartition I).length = I.n := hy_len
    rw [hy_outB, hlen_gl]; exact hfit.of_le (by simp only [outBase]; omega)

end Papers.arxiv_2608_30945.DAGProgram

end
