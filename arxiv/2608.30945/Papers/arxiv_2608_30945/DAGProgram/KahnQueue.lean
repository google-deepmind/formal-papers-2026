/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.KahnSpec
public import Papers.arxiv_2608_30945.DAGProgram.RevCSR

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Kahn queue initialization and edge relaxation on the word RAM

This file implements and verifies the two inner routines of Kahn's canonical topological sort:
* `kahnInitQueueCode`: populates `queue[0..q_tail-1]` with all non-terminals of non-terminal
  in-degree `0` in ascending vertex order (`14 * n + 5` instructions).
* `kahnRelaxInner`: relaxes the out-neighbours of a dequeued non-terminal `u`, decrementing
  `inDeg[v]` and enqueuing `v` when its in-degree drops from `1` to `0` (`18 * deg(u) + 2`
  instructions).
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Phase 1a: Initialize Kahn's FIFO queue (`kahnInitQueueCode`) -/

/-- Initializes `rCurTerm = 0` (`qHead`), `rRem = q.length` (`qTail`), and fills
`queue[0..q.length-1]` with all non-terminals of in-degree `0` in ascending order. -/
@[expose] def kahnInitQueueCode : Code .standard 40 :=
  ram[
    rCurTerm ← cZero;
    rRem ← cZero;
    rPos ← cZero;
    while rPos < rN do [
      rVal1 ← rIsTermB + rPos;
      rVal1 ← *rVal1;
      if rVal1 = cZero then [
        rVal2 ← rInDegB + rPos;
        rVal2 ← *rVal2;
        if rVal2 = cZero then [
          rKey1 ← rQueueB + rRem;
          *rKey1 ← rPos;
          rRem ← rRem + cOne
        ] else [
          rVal2 ← rVal2
        ]
      ] else [
        rVal1 ← rVal1
      ];
      rPos ← rPos + cOne
    ]
  ]

/-- `kahnInitQueueCode` is `rand`-free. -/
theorem isRandFree_kahnInitQueueCode : kahnInitQueueCode.IsRandFree := by decide +kernel

/-- Prefix of the initial Kahn queue from vertices `0, …, v - 1`. -/
private def initQueuePrefix (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : List ℕ :=
  let inDeg := nonTerminalInDegrees adj ts
  (List.range v).filter fun u => !(ts.contains u) && inDeg.getD u 0 == 0

/-- Postcondition of `kahnInitQueueCode`'s loop for `rem` remaining vertices. -/
private def KahnInitQueuePost (I : WeightedInstance) (w rem : ℕ) (x : Data 40) : Prop :=
  ∃ y, ExecWithin w
      (ram[
        while rPos < rN do [
          rVal1 ← rIsTermB + rPos; rVal1 ← *rVal1;
          if rVal1 = cZero then [
            rVal2 ← rInDegB + rPos; rVal2 ← *rVal2;
            if rVal2 = cZero then [
              rKey1 ← rQueueB + rRem; *rKey1 ← rPos; rRem ← rRem + cOne
            ] else [rVal2 ← rVal2]
          ] else [rVal1 ← rVal1];
          rPos ← rPos + cOne
        ]
      ]) x y (14 * rem + 2) ∧
    y.regs rRem = (initKahnState I.adj I.terminals).queue.length ∧
    (∀ j (hj : j < (initKahnState I.adj I.terminals).queue.length),
      y.mem (queueBase I.n I.terminals.length I.m + j) =
        (initKahnState I.adj I.terminals).queue[j]) ∧
    (∀ a, ¬(queueBase I.n I.terminals.length I.m ≤ a ∧
        a < queueBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 34 → r ≠ rRem → y.regs r = x.regs r)

/-- Enqueue step of `kahnInitQueueLoop` when `v` is a zero-in-degree non-terminal. -/
private theorem kahnInitQueue_enqueue_step {I : WeightedInstance} {w rem v : ℕ} {x : Data 40}
    (hfit : FitsEnvelope I w) (hv : v < I.n) (htv' : I.terminals.contains v = false)
    (hd0 : (nonTerminalInDegrees I.adj I.terminals).getD v 0 = 0)
    (hq1 : initQueuePrefix I.adj I.terminals (v + 1) = initQueuePrefix I.adj I.terminals v ++ [v])
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hit : ∀ u, u < I.n → x.mem (isTermBase I.n I.terminals.length I.m + u) =
      if I.terminals.contains u then 1 else 0)
    (hid : ∀ u, u < I.n → x.mem (inDegBase I.n I.terminals.length I.m + u) =
      (nonTerminalInDegrees I.adj I.terminals).getD u 0)
    (hpos : x.regs rPos = v)
    (hrem : x.regs rRem = (initQueuePrefix I.adj I.terminals v).length)
    (hq : ∀ j (hj : j < (initQueuePrefix I.adj I.terminals v).length),
      x.mem (queueBase I.n I.terminals.length I.m + j) = (initQueuePrefix I.adj I.terminals v)[j])
    (hih : ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ →
      (∀ u, u < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + u) =
        if I.terminals.contains u then 1 else 0) →
      (∀ u, u < I.n → s₁.mem (inDegBase I.n I.terminals.length I.m + u) =
        (nonTerminalInDegrees I.adj I.terminals).getD u 0) →
      s₁.regs rPos = v + 1 →
      s₁.regs rRem = (initQueuePrefix I.adj I.terminals (v + 1)).length →
      (∀ j (hj : j < (initQueuePrefix I.adj I.terminals (v + 1)).length),
        s₁.mem (queueBase I.n I.terminals.length I.m + j) =
          (initQueuePrefix I.adj I.terminals (v + 1))[j]) →
      KahnInitQueuePost I w rem s₁) :
    KahnInitQueuePost I w (rem + 1) x := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hqlen_le : (initQueuePrefix I.adj I.terminals v).length ≤ v :=
    (List.length_filter_le _ _).trans_eq List.length_range
  have hdisj_it_q : isTermBase I.n I.terminals.length I.m + I.n ≤
      queueBase I.n I.terminals.length I.m := by simp only [queueBase, inDegBase, fwdOffBase]; omega
  have hdisj_id_q : inDegBase I.n I.terminals.length I.m + I.n ≤
      queueBase I.n I.terminals.length I.m := by simp only [queueBase]; omega
  have hq_top : queueBase I.n I.terminals.length I.m + I.n ≤
      topAddr I.n I.terminals.length I.m := by
    simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase, revEdgeBase,
      revCurBase, revOffBase, rankBase]; omega
  have hf1 : Fits w (isTermBase I.n I.terminals.length I.m + v) := hfit.of_le (by omega)
  have hf2 : Fits w (inDegBase I.n I.terminals.length I.m + v) := hfit.of_le (by omega)
  have hf3 : Fits w (queueBase I.n I.terminals.length I.m +
      (initQueuePrefix I.adj I.terminals v).length) := hfit.of_le (by omega)
  have hf4 : Fits w ((initQueuePrefix I.adj I.terminals v).length + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (v + 1) := hfit.of_le (by omega)
  have hz0 : (if I.terminals.contains v = true then 1 else 0) = 0 := by
    simp only [htv', Bool.false_eq_true, ↓reduceIte]
  apply WP.exists_execWithin
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hL.regs_rInDegB_eq,
    hL.regs_rQueueB_eq, hpos, hrem,
    hit v hv, hz0, hid v hv, hd0]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = Function.update x.mem (queueBase I.n I.terminals.length I.m +
      (initQueuePrefix I.adj I.terminals v).length) v := by
    subst hs₁; simp only [Data.set_mem, Data.write_mem]
  obtain ⟨y, hy_ex, hy_rem, hy_q, hy_out, hy_reg⟩ := hih s₁
    (hL.of_eq fun r hr => by subst hs₁; wram_simp)
    (fun u hu => by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hit u hu)
    (fun u hu => by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hid u hu)
    (by rw [hs₁, Data.set_regs_self])
    (by subst hs₁; wram_simp [hq1, List.length_append, List.length_singleton])
    (fun j hj => by
      have hj' : j < (initQueuePrefix I.adj I.terminals v).length + 1 := by
        simpa only [hq1, List.length_append, List.length_singleton] using hj
      have hget : (initQueuePrefix I.adj I.terminals (v + 1))[j]'hj =
          ((initQueuePrefix I.adj I.terminals v) ++ [v])[j]'(by
            rw [List.length_append, List.length_singleton]; exact hj') := by simp only [hq1]
      rw [hs₁_mem, hget]
      by_cases hjl : j = (initQueuePrefix I.adj I.terminals v).length
      · subst hjl; rw [Function.update_self, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
      · have hlt : j < (initQueuePrefix I.adj I.terminals v).length := by omega
        rw [Function.update_of_ne (by omega), List.getElem_append_left hlt]; exact hq j hlt)
  apply WP.of_execWithin hy_ex
  refine ⟨by omega, hy_rem, hy_q, fun a ha => ?_,
    fun r hr hne => (hy_reg r hr hne).trans (by subst hs₁; wram_simp [hne])⟩
  rw [hy_out a ha, hs₁_mem, Function.update_of_ne (by omega)]

/-- Non-enqueue step of `kahnInitQueueLoop` when `v` is skipped (`initQueuePrefix` unchanged). -/
private theorem kahnInitQueue_skip_step {I : WeightedInstance} {w rem v : ℕ} {x : Data 40}
    (hfit : FitsEnvelope I w) (hv : v < I.n)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hit : ∀ u, u < I.n → x.mem (isTermBase I.n I.terminals.length I.m + u) =
      if I.terminals.contains u then 1 else 0)
    (hid : ∀ u, u < I.n → x.mem (inDegBase I.n I.terminals.length I.m + u) =
      (nonTerminalInDegrees I.adj I.terminals).getD u 0)
    (hpos : x.regs rPos = v) (hrem : x.regs rRem = (initQueuePrefix I.adj I.terminals v).length)
    (hq : ∀ j (hj : j < (initQueuePrefix I.adj I.terminals v).length),
      x.mem (queueBase I.n I.terminals.length I.m + j) = (initQueuePrefix I.adj I.terminals v)[j])
    (hskip : I.terminals.contains v = true ∨
      (I.terminals.contains v = false ∧ (nonTerminalInDegrees I.adj I.terminals).getD v 0 ≠ 0))
    (hq1 : initQueuePrefix I.adj I.terminals (v + 1) = initQueuePrefix I.adj I.terminals v)
    (hih : ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ →
      (∀ u, u < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + u) =
        if I.terminals.contains u then 1 else 0) →
      (∀ u, u < I.n → s₁.mem (inDegBase I.n I.terminals.length I.m + u) =
        (nonTerminalInDegrees I.adj I.terminals).getD u 0) →
      s₁.regs rPos = v + 1 → s₁.regs rRem = (initQueuePrefix I.adj I.terminals (v + 1)).length →
      (∀ j (hj : j < (initQueuePrefix I.adj I.terminals (v + 1)).length),
        s₁.mem (queueBase I.n I.terminals.length I.m + j) =
          (initQueuePrefix I.adj I.terminals (v + 1))[j]) →
      KahnInitQueuePost I w rem s₁) :
    KahnInitQueuePost I w (rem + 1) x := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hq_top : queueBase I.n I.terminals.length I.m + I.n ≤
      topAddr I.n I.terminals.length I.m := by
    simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase,
      revEdgeBase, revCurBase, revOffBase, rankBase]; omega
  have hf1 : Fits w (isTermBase I.n I.terminals.length I.m + v) :=
    hfit.of_le (by simp only [queueBase, inDegBase, fwdOffBase] at hq_top; omega)
  have hf2 : Fits w (inDegBase I.n I.terminals.length I.m + v) :=
    hfit.of_le (by simp only [queueBase] at hq_top; omega)
  have hf5 : Fits w (v + 1) := hfit.of_le (by omega)
  apply WP.exists_execWithin
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
  rcases hskip with htv | ⟨htv', hd0⟩
  · have hne0 : (if I.terminals.contains v = true then 1 else 0) ≠ 0 := by
      simp only [htv, ↓reduceIte]; omega
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hpos, hit v hv, hne0]
    apply WP.name; intro s₁ hs₁
    have hs₁_mem : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
    obtain ⟨y, hy_ex, hy_rem, hy_q, hy_out, hy_reg⟩ := hih s₁
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by rw [hs₁_mem]; exact hit)
      (by rw [hs₁_mem]; exact hid) (by rw [hs₁, Data.set_regs_self])
      (by subst hs₁; wram_simp [hrem, hq1])
      (fun j hj => by rw [hs₁_mem]; simp only [hq1] at hj ⊢; exact hq j hj)
    apply WP.of_execWithin hy_ex
    exact ⟨by omega, hy_rem, hy_q, fun a ha => (hy_out a ha).trans (by rw [hs₁_mem]),
      fun r hr hne => (hy_reg r hr hne).trans (by subst hs₁; wram_simp)⟩
  · have hz0 : (if I.terminals.contains v = true then 1 else 0) = 0 := by
      simp only [htv', Bool.false_eq_true, ↓reduceIte]
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hL.regs_rInDegB_eq, hpos,
      hit v hv, hz0, hid v hv, hd0]
    apply WP.name; intro s₁ hs₁
    have hs₁_mem : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
    obtain ⟨y, hy_ex, hy_rem, hy_q, hy_out, hy_reg⟩ := hih s₁
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by rw [hs₁_mem]; exact hit)
      (by rw [hs₁_mem]; exact hid) (by rw [hs₁, Data.set_regs_self])
      (by subst hs₁; wram_simp [hrem, hq1])
      (fun j hj => by rw [hs₁_mem]; simp only [hq1] at hj ⊢; exact hq j hj)
    apply WP.of_execWithin hy_ex
    exact ⟨by omega, hy_rem, hy_q, fun a ha => (hy_out a ha).trans (by rw [hs₁_mem]),
      fun r hr hne => (hy_reg r hr hne).trans (by subst hs₁; wram_simp)⟩

/-- Loop invariant proof for `kahnInitQueueCode`. -/
private theorem kahnInitQueueLoop_spec {I : WeightedInstance} {w : ℕ}
    (hfit : FitsEnvelope I w) :
    ∀ (rem v : ℕ) (x : Data 40),
      v + rem = I.n → LayoutRegs I.n I.terminals.length I.m x →
      (∀ u, u < I.n → x.mem (isTermBase I.n I.terminals.length I.m + u) =
        if I.terminals.contains u then 1 else 0) →
      (∀ u, u < I.n → x.mem (inDegBase I.n I.terminals.length I.m + u) =
        (nonTerminalInDegrees I.adj I.terminals).getD u 0) →
      x.regs rPos = v → x.regs rRem = (initQueuePrefix I.adj I.terminals v).length →
      (∀ j (hj : j < (initQueuePrefix I.adj I.terminals v).length),
        x.mem (queueBase I.n I.terminals.length I.m + j) =
          (initQueuePrefix I.adj I.terminals v)[j]) →
      KahnInitQueuePost I w rem x := by
  intro rem; induction rem with
  | zero =>
    intro v x hvn hL _ _ hpos hrem hq
    have hv : v = I.n := by omega
    subst hv
    have hexit : ¬ (Cond.lt rPos rN).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hrem, hq,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ rem ih =>
    intro v x hvn hL hit hid hpos hrem hq
    have hv : v < I.n := by omega
    have hstep_q : initQueuePrefix I.adj I.terminals (v + 1) =
        initQueuePrefix I.adj I.terminals v ++
          if (!(I.terminals.contains v) &&
            (nonTerminalInDegrees I.adj I.terminals).getD v 0 == 0) then [v] else [] := by
      simp only [initQueuePrefix, List.range_succ, List.filter_append, List.filter_cons,
        List.filter_nil]
    by_cases htv : I.terminals.contains v = true
    · exact kahnInitQueue_skip_step hfit hv hL hit hid hpos hrem hq (.inl htv)
        (by rw [hstep_q]; simp only [htv, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.append_nil]) (fun s₁ => ih (v + 1) s₁ (by omega))
    · have htv' : I.terminals.contains v = false := Bool.eq_false_iff.mpr htv
      by_cases hd0 : (nonTerminalInDegrees I.adj I.terminals).getD v 0 = 0
      · exact kahnInitQueue_enqueue_step hfit hv htv' hd0 (by
          rw [hstep_q]; simp only [htv', Bool.not_false, Bool.true_and, hd0, beq_self_eq_true,
            ↓reduceIte]) hL hit hid hpos hrem hq (fun s₁ => ih (v + 1) s₁ (by omega))
      · exact kahnInitQueue_skip_step hfit hv hL hit hid hpos hrem hq (.inr ⟨htv', hd0⟩)
          (by rw [hstep_q]; simp only [htv', Bool.not_false, Bool.true_and,
            beq_eq_false_iff_ne.mpr hd0, Bool.false_eq_true, ↓reduceIte, List.append_nil])
          (fun s₁ => ih (v + 1) s₁ (by omega))

/-- Specification of `kahnInitQueueCode` in `14 * n + 5` instructions. -/
theorem kahnInitQueueCode_spec {I : WeightedInstance} {w : ℕ}
    (hfit : FitsEnvelope I w) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hit : ∀ u, u < I.n → x.mem (isTermBase I.n I.terminals.length I.m + u) =
      if I.terminals.contains u then 1 else 0)
    (hid : ∀ u, u < I.n → x.mem (inDegBase I.n I.terminals.length I.m + u) =
      (nonTerminalInDegrees I.adj I.terminals).getD u 0) :
    ∃ y, ExecWithin w kahnInitQueueCode x y (14 * I.n + 5) ∧
      y.regs rCurTerm = 0 ∧
      y.regs rRem = (initKahnState I.adj I.terminals).queue.length ∧
      (∀ j (hj : j < (initKahnState I.adj I.terminals).queue.length),
        y.mem (queueBase I.n I.terminals.length I.m + j) =
          (initKahnState I.adj I.terminals).queue[j]) ∧
      (∀ a, ¬(queueBase I.n I.terminals.length I.m ≤ a ∧
          a < queueBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) := by
  apply WP.exists_execWithin
  unfold kahnInitQueueCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₁ hs₁
  obtain ⟨y, hy_ex, hy_rem, hy_q, hy_out, hy_reg⟩ :=
    kahnInitQueueLoop_spec hfit I.n 0 s₁ (by omega)
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by subst hs₁; exact hit)
      (by subst hs₁; exact hid) (by rw [hs₁, Data.set_regs_self])
      (by subst hs₁; wram_simp; rfl)
      (fun j hj => by simp only [initQueuePrefix, List.range_zero, List.filter_nil,
        List.length_nil] at hj; omega)
  apply WP.of_execWithin hy_ex
  exact ⟨by omega, (hy_reg rCurTerm (by decide) (by decide)).trans (by subst hs₁; wram_simp),
    hy_rem, hy_q, fun a ha => (hy_out a ha).trans (by subst hs₁; rfl),
    fun r hr => (hy_reg r (by omega) (by intro h; subst h; exact absurd hr (by decide))).trans
      (by subst hs₁; wram_simp)⟩

/-! ### Phase 1b: Kahn edge relaxation (`kahnRelaxInner`) -/

/-- Inner edge-relaxation loop of Kahn's algorithm for a dequeued vertex `u`. -/
@[expose] def kahnRelaxInner : Code .standard 40 :=
  ram[
    while rJ < rJEnd do [
      rVal1 ← rEdgeB + rJ;
      rVal1 ← *rVal1;
      rVal2 ← rIsTermB + rVal1;
      rVal2 ← *rVal2;
      if rVal2 = cZero then [
        rKey1 ← rInDegB + rVal1;
        rKey2 ← *rKey1;
        rBest ← rKey2 - cOne;
        *rKey1 ← rBest;
        if rKey2 = cOne then [
          rKey1 ← rQueueB + rRem;
          *rKey1 ← rVal1;
          rRem ← rRem + cOne
        ] else [
          rKey1 ← rKey1
        ]
      ] else [
        rVal2 ← rVal2
      ];
      rJ ← rJ + cOne
    ]
  ]

/-- `kahnRelaxInner` is `rand`-free. -/
theorem isRandFree_kahnRelaxInner : kahnRelaxInner.IsRandFree := by decide +kernel

/-- Memory invariant matching a `KahnState` during `kahnRelaxInner` and `kahnMainLoop`. -/
structure KahnMem (I : WeightedInstance) (st : KahnState) (x : Data 40) : Prop where
  /-- Queue head register equals number of emitted vertices. -/
  q_head : x.regs rCurTerm = st.revOrder.length
  /-- Queue tail register equals emitted count plus queue length. -/
  q_tail : x.regs rRem = st.revOrder.length + st.queue.length
  /-- `inDeg` array matches `st.inDeg`. -/
  in_deg : ∀ v, v < I.n → x.mem (inDegBase I.n I.terminals.length I.m + v) = st.inDeg.getD v 0
  /-- Every remaining in-degree is at most `I.m`. -/
  in_deg_le : ∀ v, v < I.n → st.inDeg.getD v 0 ≤ I.m
  /-- Active queue slice matches `st.queue`. -/
  queue : ∀ j (hj : j < st.queue.length),
    x.mem (queueBase I.n I.terminals.length I.m + (st.revOrder.length + j)) = st.queue[j]
  /-- Emitted vertices have their exact position recorded in `rank`. -/
  rank : ∀ j (hj : j < st.revOrder.length),
    x.mem (rankBase I.n I.terminals.length I.m +
      st.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj)) = j

/-- Region-ordering bounds used by one iteration of `kahnRelaxInner`. -/
private theorem kahnRelax_addr_bounds (n k m : ℕ) :
    isTermBase n k m + n ≤ inDegBase n k m ∧ inDegBase n k m + n ≤ queueBase n k m ∧
      queueBase n k m + n ≤ rankBase n k m ∧ outBase n k m ≤ isTermBase n k m ∧
      queueBase n k m + n ≤ topAddr n k m := by
  refine ⟨by simp only [inDegBase, fwdOffBase]; omega, by simp only [queueBase]; omega,
    by simp only [rankBase]; omega, by simp only [isTermBase, partBase]; omega,
    by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase,
      revEdgeBase, revCurBase, revOffBase, rankBase]; omega⟩

/-- Postcondition of `kahnRelaxInner` for a remaining suffix `ws`. -/
private def KahnRelaxInnerPost (I : WeightedInstance) (w : ℕ) (ws : List ℕ)
    (st : KahnState) (x : Data 40) : Prop :=
  let res := kahnRelaxNeighbors I.n I.terminals ws st.inDeg st.queue
  let st' : KahnState := { queue := res.2, inDeg := res.1, revOrder := st.revOrder }
  ∃ y, ExecWithin w kahnRelaxInner x y (18 * ws.length + 2) ∧ KahnMem I st' y ∧
    (∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
        a < inDegBase I.n I.terminals.length I.m + I.n) →
      ¬(queueBase I.n I.terminals.length I.m ≤ a ∧
        a < queueBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 34 → r ≠ rRem → r ≠ rJ → y.regs r = x.regs r)

/-- `KahnMem` after decrementing `inDeg[v]` from `1` to `0` and appending `v` to the queue. -/
private theorem kahnMem_relax_enqueue {I : WeightedInstance} {v : ℕ} {st st1 : KahnState}
    {x s₁ : Data 40} (hv_lt : v < I.n) (hkv : KahnValid I.n I.terminals st)
    (hkm : KahnMem I st x) (hd1 : st.inDeg.getD v 0 = 1)
    (hr1_inDeg : st1.inDeg = st.inDeg.set v (st.inDeg.getD v 0 - 1))
    (hq1_eq : st1.queue = st.queue ++ [v]) (hrev1 : st1.revOrder = st.revOrder)
    (hid_le1 : ∀ z, z < I.n → st1.inDeg.getD z 0 ≤ I.m)
    (htot_lt : st.revOrder.length + st.queue.length < I.n)
    (hqh : s₁.regs rCurTerm = st.revOrder.length)
    (hqt : s₁.regs rRem = st.revOrder.length + st.queue.length + 1)
    (hs₁_mem : s₁.mem = Function.update
      (Function.update x.mem (inDegBase I.n I.terminals.length I.m + v) 0)
      (queueBase I.n I.terminals.length I.m + (st.revOrder.length + st.queue.length)) v) :
    KahnMem I st1 s₁ := by
  obtain ⟨_, h2, h3, _, _⟩ := kahnRelax_addr_bounds I.n I.terminals.length I.m
  refine ⟨by rw [hrev1]; exact hqh,
    by rw [hrev1, hq1_eq, List.length_append, List.length_singleton]; omega, ?_, hid_le1, ?_, ?_⟩
  · intro z hz
    have hget1 : st1.inDeg.getD z 0 = if z = v then 0 else st.inDeg.getD z 0 := by
      rw [hr1_inDeg, hd1, Nat.sub_self]
      exact getD_set_eq st.inDeg (by rw [hkv.inDeg_len]; exact hv_lt)
        (by rw [hkv.inDeg_len]; exact hz) 0 0
    rw [hs₁_mem, Function.update_of_ne (by omega), hget1]
    by_cases hzv : z = v
    · subst hzv; simp only [Function.update_self, ↓reduceIte]
    · rw [Function.update_of_ne (by omega)]; simp only [hzv, ↓reduceIte]; exact hkm.in_deg z hz
  · intro j hj1
    have hj' : j < st.queue.length + 1 := by
      simpa only [hq1_eq, List.length_append, List.length_singleton] using hj1
    have hget_q : st1.queue[j]'hj1 = (st.queue ++ [v])[j]'(by
        rw [List.length_append, List.length_singleton]; exact hj') := by simp only [hq1_eq]
    rw [hs₁_mem, hrev1, hget_q]
    by_cases hjl : j = st.queue.length
    · subst hjl; rw [Function.update_self, List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
    · have hlt : j < st.queue.length := by omega
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        List.getElem_append_left hlt]
      exact hkm.queue j hlt
  · intro j hj1
    have hj1' : j < st.revOrder.length := by rwa [hrev1] at hj1
    have hrlt : st.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj1') < I.n :=
      (hkv.rev_spec _ (List.mem_reverse.mp (List.getElem_mem _))).1
    have hget_r : st1.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj1) =
        st.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj1') := by simp only [hrev1]
    rw [hs₁_mem, hget_r, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hkm.rank j hj1'

/-- Preserves `KahnMem` after decrementing `inDeg[v]` without enqueueing (`inDeg[v] ≠ 1`). -/
private theorem kahnMem_relax_dec {I : WeightedInstance} {v : ℕ} {st st1 : KahnState}
    {x s₁ : Data 40} (hv_lt : v < I.n) (hkv : KahnValid I.n I.terminals st) (hkm : KahnMem I st x)
    (hid1 : st1.inDeg = st.inDeg.set v (st.inDeg.getD v 0 - 1))
    (hq1 : st1.queue = st.queue) (hrev1 : st1.revOrder = st.revOrder)
    (hs₁_head : s₁.regs rCurTerm = st.revOrder.length)
    (hs₁_tail : s₁.regs rRem = st.revOrder.length + st.queue.length)
    (hs₁_mem : s₁.mem = Function.update x.mem (inDegBase I.n I.terminals.length I.m + v)
      (st.inDeg.getD v 0 - 1)) :
    KahnMem I st1 s₁ := by
  obtain ⟨_, _, h3, h4, _⟩ := kahnRelax_addr_bounds I.n I.terminals.length I.m
  have hget1 : ∀ z, z < I.n →
      st1.inDeg.getD z 0 = if z = v then st.inDeg.getD v 0 - 1 else st.inDeg.getD z 0 := fun z hz =>
    hid1 ▸ getD_set_eq st.inDeg (by rw [hkv.inDeg_len]; exact hv_lt)
      (by rw [hkv.inDeg_len]; exact hz) _ 0
  refine ⟨by rw [hrev1]; exact hs₁_head, by rw [hrev1, hq1]; exact hs₁_tail,
    fun z hz => by
      rw [hs₁_mem, hget1 z hz]
      by_cases hzv : z = v
      · subst hzv; simp only [Function.update_self, ↓reduceIte]
      · rw [Function.update_of_ne (by omega)]; simp only [hzv, ↓reduceIte]; exact hkm.in_deg z hz,
    fun z hz => by
      rw [hget1 z hz]; split_ifs
      · have := hkm.in_deg_le v hv_lt; omega
      · exact hkm.in_deg_le z hz,
    fun j hj1 => by
      rw [hs₁_mem, Function.update_of_ne (by omega)]; simp only [hrev1, hq1] at hj1 ⊢
      exact hkm.queue j hj1,
    fun j hj1 => by
      have hj1' : j < st.revOrder.length := hrev1 ▸ hj1
      have hget_r : st1.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj1) =
          st.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj1') := by simp only [hrev1]
      have hrlt : st.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj1') < I.n :=
        (hkv.rev_spec _ (List.mem_reverse.mp (List.getElem_mem _))).1
      rw [hs₁_mem, hget_r, Function.update_of_ne (by omega)]; exact hkm.rank j hj1'⟩

/-- Common word-size bounds for one non-terminal edge relaxation step of `kahnRelaxInner`. -/
private theorem kahnRelax_step_fits {I : WeightedInstance} {w u off v deg : ℕ}
    (hfit : FitsEnvelope I w) (hu : u < I.adj.length) (hv_lt : v < I.n)
    (hoff_lt : off < I.adj[u].length)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m) (hdeg_le : deg ≤ I.m) :
    Fits w (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) ∧
    Fits w (isTermBase I.n I.terminals.length I.m + v) ∧
    Fits w (inDegBase I.n I.terminals.length I.m + v) ∧
    Fits w (fwdOffset I.adj u + off + 1) ∧ Fits w (deg - 1) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  obtain ⟨_, _, _, _, h5⟩ := kahnRelax_addr_bounds I.n I.terminals.length I.m
  have hdisj : isTermBase I.n I.terminals.length I.m + I.n ≤
      inDegBase I.n I.terminals.length I.m := by simp only [inDegBase, fwdOffBase]; omega
  have hq : inDegBase I.n I.terminals.length I.m + I.n ≤ queueBase I.n I.terminals.length I.m := by
    simp only [queueBase]; omega
  exact ⟨hfit.of_le (by simp only [edgeBase]; omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- Builds `KahnMem` and queue-length bound after enqueueing a vertex with `inDeg = 1`. -/
private theorem kahnRelaxInner_enqueue_km {I : WeightedInstance} {v : ℕ}
    {st : KahnState} {x s₁ : Data 40} (hv_lt : v < I.n) (htv' : I.terminals.contains v = false)
    (hd1 : st.inDeg.getD v 0 = 1) (hkv : KahnValid I.n I.terminals st) (hkm : KahnMem I st x)
    (hs₁_head : s₁.regs rCurTerm = st.revOrder.length)
    (hs₁_tail : s₁.regs rRem = st.revOrder.length + st.queue.length + 1)
    (hs₁_mem : s₁.mem = Function.update
      (Function.update x.mem (inDegBase I.n I.terminals.length I.m + v) 0)
      (queueBase I.n I.terminals.length I.m + (st.revOrder.length + st.queue.length)) v) :
    let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
    let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
    st.revOrder.length + st.queue.length < I.n ∧ KahnMem I st1 s₁ := by
  intro r1 st1
  have hr1_eq : r1 = (st.inDeg.set v (st.inDeg.getD v 0 - 1),
      if st.inDeg.getD v 0 == 1 then st.queue ++ [v] else st.queue) := by
    simp only [r1, kahnRelaxNeighbors_cons, kahnRelaxNeighbors, List.foldl_nil, hv_lt, htv',
      Bool.not_false, and_self, ↓reduceIte]
  have hq1_eq : st1.queue = st.queue ++ [v] := by
    simp only [st1, hr1_eq, hd1, beq_self_eq_true, ↓reduceIte]
  have htot_lt : st.revOrder.length + st.queue.length < I.n := by
    have htot1 := (kahnValid_relax [v] st hkv).total_le
    rw [show st1.revOrder = st.revOrder from rfl, hq1_eq, List.length_append,
      List.length_singleton] at htot1; omega
  refine ⟨htot_lt, kahnMem_relax_enqueue hv_lt hkv hkm hd1 (by simp only [st1, hr1_eq]) hq1_eq rfl
    (fun z hz => by
      have hget1 : st1.inDeg.getD z 0 =
          if z = v then st.inDeg.getD v 0 - 1 else st.inDeg.getD z 0 := by
        simp only [st1, hr1_eq]
        exact getD_set_eq st.inDeg (by rw [hkv.inDeg_len]; exact hv_lt)
          (by rw [hkv.inDeg_len]; exact hz) _ 0
      rw [hget1]; split_ifs
      · have := hkm.in_deg_le v hv_lt; omega
      · exact hkm.in_deg_le z hz)
    htot_lt hs₁_head hs₁_tail hs₁_mem⟩

/-- One iteration of `kahnRelaxInner` when `v` is a non-terminal with `inDeg[v] = 1`. -/
private theorem kahnRelaxInner_enqueue_step {I : WeightedInstance} {w u off v : ℕ} {ws : List ℕ}
    {st : KahnState} {x : Data 40} (hfit : FitsEnvelope I w) (hu : u < I.adj.length)
    (hv_lt : v < I.n) (htv' : I.terminals.contains v = false) (hd1 : st.inDeg.getD v 0 = 1)
    (hoff : off + (ws.length + 1) = I.adj[u].length)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m)
    (hkv : KahnValid I.n I.terminals st) (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hin : InputMem I x.mem)
    (hit : ∀ z, z < I.n → x.mem (isTermBase I.n I.terminals.length I.m + z) =
      if I.terminals.contains z then 1 else 0)
    (hkm : KahnMem I st x)
    (hedge : x.mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v)
    (hj : x.regs rJ = fwdOffset I.adj u + off)
    (hje : x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length)
    (hih : let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
      let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
      ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ → InputMem I s₁.mem →
        (∀ z, z < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + z) =
          if I.terminals.contains z then 1 else 0) →
        KahnMem I st1 s₁ → s₁.regs rJ = fwdOffset I.adj u + (off + 1) →
        s₁.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
        KahnRelaxInnerPost I w ws st1 s₁) :
    KahnRelaxInnerPost I w (v :: ws) st x := by
  let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
  have htop := topAddr_eq I.n I.terminals.length I.m
  obtain ⟨h1, h2, h3, h4, h5⟩ := kahnRelax_addr_bounds I.n I.terminals.length I.m
  have htot_lt : st.revOrder.length + st.queue.length < I.n := by
    have htot1 := (kahnValid_relax [v] st hkv).total_le
    have hq1 : r1.2 = st.queue ++ [v] := by
      simp only [r1, kahnRelaxNeighbors_cons, kahnRelaxNeighbors, List.foldl_nil, hv_lt, htv',
        Bool.not_false, and_self, ↓reduceIte, hd1, beq_self_eq_true]
    rw [hq1, List.length_append, List.length_singleton] at htot1; dsimp only at htot1; omega
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ :=
    kahnRelax_step_fits (off := off) hfit hu hv_lt (by omega) hfo_u1 (hkm.in_deg_le v hv_lt)
  have hf6 : Fits w (queueBase I.n I.terminals.length I.m +
      (st.revOrder.length + st.queue.length)) := hfit.of_le (by omega)
  have hf7 : Fits w (st.revOrder.length + st.queue.length + 1) := hfit.of_le (by omega)
  have hz0 : (if I.terminals.contains v = true then 1 else 0) = 0 := by
    simp only [htv', Bool.false_eq_true, ↓reduceIte]
  apply WP.exists_execWithin; unfold kahnRelaxInner
  apply WP.loop_iter (by simp only [Cond.Holds]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rEdgeB_eq, hL.regs_rIsTermB_eq,
    hL.regs_rInDegB_eq, hL.regs_rQueueB_eq,
    hj, hedge, hit v hv_lt, hz0, hkm.in_deg v hv_lt, hd1, hkm.q_tail]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = Function.update
      (Function.update x.mem (inDegBase I.n I.terminals.length I.m + v) 0)
      (queueBase I.n I.terminals.length I.m + (st.revOrder.length + st.queue.length)) v := by
    subst hs₁; simp only [Data.set_mem, Data.write_mem]
  have hkm1 := (kahnRelaxInner_enqueue_km hv_lt htv' hd1 hkv hkm
    (by subst hs₁; wram_simp [hkm.q_head]) (by subst hs₁; wram_simp) hs₁_mem).right
  obtain ⟨y, hy_ex, hy_km, hy_out, hy_reg⟩ := hih s₁
    (hL.of_eq fun r hr => by subst hs₁; wram_simp)
    (hin.of_eq_below fun a ha => by
      rw [hs₁_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun z hz => by
      rw [hs₁_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hit z hz)
    hkm1 (by rw [hs₁, Data.set_regs_self, Nat.add_assoc]) (by subst hs₁; wram_simp [hje])
  have hstep_res : kahnRelaxNeighbors I.n I.terminals (v :: ws) st.inDeg st.queue =
      kahnRelaxNeighbors I.n I.terminals ws r1.1 r1.2 := by
    simp only [r1, kahnRelaxNeighbors, List.foldl_cons, List.foldl_nil]
  apply WP.of_execWithin hy_ex
  refine ⟨by simp only [List.length_cons]; omega, by simpa only [hstep_res] using hy_km,
    fun a ha1 ha2 => by
      rw [hy_out a ha1 ha2, hs₁_mem, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)],
    fun r hr hne1 hne2 => (hy_reg r hr hne1 hne2).trans (by subst hs₁; wram_simp [hne1, hne2])⟩

/-- One iteration of `kahnRelaxInner` when `v` is a non-terminal with `inDeg[v] ≠ 1`. -/
private theorem kahnRelaxInner_dec_step {I : WeightedInstance} {w u off v : ℕ} {ws : List ℕ}
    {st : KahnState} {x : Data 40} (hfit : FitsEnvelope I w) (hu : u < I.adj.length)
    (hv_lt : v < I.n) (htv' : I.terminals.contains v = false) (hd1 : st.inDeg.getD v 0 ≠ 1)
    (hoff : off + (ws.length + 1) = I.adj[u].length)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m)
    (hkv : KahnValid I.n I.terminals st) (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hin : InputMem I x.mem)
    (hit : ∀ z, z < I.n → x.mem (isTermBase I.n I.terminals.length I.m + z) =
      if I.terminals.contains z then 1 else 0)
    (hkm : KahnMem I st x)
    (hedge : x.mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v)
    (hj : x.regs rJ = fwdOffset I.adj u + off)
    (hje : x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length)
    (hih : let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
      let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
      ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ → InputMem I s₁.mem →
        (∀ z, z < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + z) =
          if I.terminals.contains z then 1 else 0) →
        KahnMem I st1 s₁ → s₁.regs rJ = fwdOffset I.adj u + (off + 1) →
        s₁.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
        KahnRelaxInnerPost I w ws st1 s₁) :
    KahnRelaxInnerPost I w (v :: ws) st x := by
  let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
  let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
  obtain ⟨h1, h2, _, _, _⟩ := kahnRelax_addr_bounds I.n I.terminals.length I.m
  have hr1_eq : r1 = (st.inDeg.set v (st.inDeg.getD v 0 - 1),
      if st.inDeg.getD v 0 == 1 then st.queue ++ [v] else st.queue) := by
    simp only [r1, kahnRelaxNeighbors_cons, kahnRelaxNeighbors, List.foldl_nil, hv_lt, htv',
      Bool.not_false, and_self, ↓reduceIte]
  have hq1_eq : st1.queue = st.queue := by
    simp only [st1, hr1_eq, beq_eq_false_iff_ne.mpr hd1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ :=
    kahnRelax_step_fits (off := off) hfit hu hv_lt (by omega) hfo_u1 (hkm.in_deg_le v hv_lt)
  have hz0 : (if I.terminals.contains v = true then 1 else 0) = 0 := by
    simp only [htv', Bool.false_eq_true, ↓reduceIte]
  apply WP.exists_execWithin; unfold kahnRelaxInner
  apply WP.loop_iter (by simp only [Cond.Holds]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rEdgeB_eq, hL.regs_rIsTermB_eq,
    hL.regs_rInDegB_eq,
    hj, hedge, hit v hv_lt, hz0, hkm.in_deg v hv_lt, hd1]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = Function.update x.mem (inDegBase I.n I.terminals.length I.m + v)
      (st.inDeg.getD v 0 - 1) := by subst hs₁; simp only [Data.set_mem, Data.write_mem]
  have hkm1 := kahnMem_relax_dec hv_lt hkv hkm (by simp only [st1, hr1_eq]) hq1_eq rfl
    (by subst hs₁; wram_simp [hkm.q_head]) (by subst hs₁; wram_simp [hkm.q_tail]) hs₁_mem
  obtain ⟨y, hy_ex, hy_km, hy_out, hy_reg⟩ := hih s₁
    (hL.of_eq fun r hr => by subst hs₁; wram_simp)
    (hin.of_eq_below fun a ha => by rw [hs₁_mem, Function.update_of_ne (by omega)])
    (fun z hz => by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hit z hz)
    hkm1 (by rw [hs₁, Data.set_regs_self, Nat.add_assoc]) (by subst hs₁; wram_simp [hje])
  have hstep_res : kahnRelaxNeighbors I.n I.terminals (v :: ws) st.inDeg st.queue =
      kahnRelaxNeighbors I.n I.terminals ws r1.1 r1.2 := by
    simp only [r1, kahnRelaxNeighbors, List.foldl_cons, List.foldl_nil]
  apply WP.of_execWithin hy_ex
  refine ⟨by simp only [List.length_cons]; omega, by simpa only [hstep_res] using hy_km,
    fun a ha1 ha2 => by rw [hy_out a ha1 ha2, hs₁_mem, Function.update_of_ne (by omega)],
    fun r hr hne1 hne2 => (hy_reg r hr hne1 hne2).trans (by subst hs₁; wram_simp [hne2])⟩

/-- One iteration of `kahnRelaxInner` when `v` is a terminal (skipped). -/
private theorem kahnRelaxInner_term_step {I : WeightedInstance} {w u off v : ℕ} {ws : List ℕ}
    {st : KahnState} {x : Data 40} (hfit : FitsEnvelope I w) (hu : u < I.adj.length)
    (hv_lt : v < I.n) (htv : I.terminals.contains v = true)
    (hoff : off + (ws.length + 1) = I.adj[u].length)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m)
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ z, z < I.n → x.mem (isTermBase I.n I.terminals.length I.m + z) =
      if I.terminals.contains z then 1 else 0)
    (hkm : KahnMem I st x)
    (hedge : x.mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v)
    (hj : x.regs rJ = fwdOffset I.adj u + off)
    (hje : x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length)
    (hih : let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
      let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
      ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ → InputMem I s₁.mem →
        (∀ z, z < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + z) =
          if I.terminals.contains z then 1 else 0) →
        KahnMem I st1 s₁ → s₁.regs rJ = fwdOffset I.adj u + (off + 1) →
        s₁.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
        KahnRelaxInnerPost I w ws st1 s₁) :
    KahnRelaxInnerPost I w (v :: ws) st x := by
  let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
  let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
  obtain ⟨hf1, hf2, _, hf4, _⟩ :=
    kahnRelax_step_fits (off := off) hfit hu hv_lt (by omega) hfo_u1 (Nat.zero_le _)
  have hne0 : (if I.terminals.contains v = true then 1 else 0) ≠ 0 := by
    simp only [htv, ↓reduceIte]; omega
  have hst1_eq : st1 = st := by
    simp only [st1, r1, kahnRelaxNeighbors_cons, kahnRelaxNeighbors, List.foldl_nil, htv,
      Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte]
  apply WP.exists_execWithin; unfold kahnRelaxInner
  apply WP.loop_iter (by simp only [Cond.Holds]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rEdgeB_eq, hL.regs_rIsTermB_eq, hj, hedge,
    hit v hv_lt, hne0]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
  have hkm1 : KahnMem I st1 s₁ := by
    rw [hst1_eq]
    exact ⟨by subst hs₁; wram_simp [hkm.q_head], by subst hs₁; wram_simp [hkm.q_tail],
      by rw [hs₁_mem]; exact hkm.in_deg, hkm.in_deg_le, by rw [hs₁_mem]; exact hkm.queue,
      by rw [hs₁_mem]; exact hkm.rank⟩
  obtain ⟨y, hy_ex, hy_km, hy_out, hy_reg⟩ := hih s₁
    (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by rw [hs₁_mem]; exact hin)
    (by rw [hs₁_mem]; exact hit) hkm1 (by rw [hs₁, Data.set_regs_self, Nat.add_assoc])
    (by subst hs₁; wram_simp [hje])
  have hstep_res : kahnRelaxNeighbors I.n I.terminals (v :: ws) st.inDeg st.queue =
      kahnRelaxNeighbors I.n I.terminals ws r1.1 r1.2 := by
    simp only [r1, kahnRelaxNeighbors, List.foldl_cons, List.foldl_nil]
  apply WP.of_execWithin hy_ex
  exact ⟨by simp only [List.length_cons]; omega, by simpa only [hstep_res] using hy_km,
    fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by rw [hs₁_mem]),
    fun r hr hne1 hne2 => (hy_reg r hr hne1 hne2).trans (by subst hs₁; wram_simp [hne2])⟩

/-- Specification of `kahnRelaxInner` scanning a suffix `ws` of `I.adj[u]`. -/
theorem kahnRelaxInner_spec {I : WeightedInstance} {w u : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (hu : u < I.adj.length) :
    ∀ (ws : List ℕ) (off : ℕ) (st : KahnState) (x : Data 40)
      (hoff : off + ws.length = I.adj[u].length),
      (∀ q (hq : q < ws.length), I.adj[u][off + q]'(by omega) = ws[q]) →
      KahnValid I.n I.terminals st → LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      (∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      KahnMem I st x → x.regs rJ = fwdOffset I.adj u + off →
      x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
      let res := kahnRelaxNeighbors I.n I.terminals ws st.inDeg st.queue
      let st' : KahnState := { queue := res.2, inDeg := res.1, revOrder := st.revOrder }
      ∃ y, ExecWithin w kahnRelaxInner x y (18 * ws.length + 2) ∧ KahnMem I st' y ∧
        (∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
            a < inDegBase I.n I.terminals.length I.m + I.n) →
          ¬(queueBase I.n I.terminals.length I.m ≤ a ∧
            a < queueBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 34 → r ≠ rRem → r ≠ rJ → y.regs r = x.regs r) := by
  intro ws; induction ws with
  | nil =>
    intro off st x hoff _ _ _ _ _ hkm hj hje
    simp only [List.length_nil, Nat.add_zero] at hoff
    exact ⟨x, (ExecWithin.loop_exit (by simp only [Cond.Holds]; omega)).mono (by omega),
      hkm, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | cons v ws ih =>
    intro off st x hoff hget hkv hL hin hit hkm hj hje
    simp only [List.length_cons] at hoff
    have hv_eq : I.adj[u][off]'(by omega) = v := by
      simpa only [Nat.add_zero, List.getElem_cons_zero] using hget 0 (Nat.zero_lt_succ _)
    have hv_lt : v < I.n :=
      hvalid.data.adj_lt I.adj[u] (List.getElem_mem hu) v (hv_eq ▸ List.getElem_mem (by omega))
    have hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m := by
      rw [← fwdOffset_succ hu]
      have h1 := fwdOffset_mono I.adj (by omega : u + 1 ≤ I.adj.length)
      rw [fwdOffset_length] at h1; exact h1
    have hedge : x.mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v := by
      rw [hin.edge _ (by omega), getElem_flatten_fwdOffset hu (by omega), hv_eq]
    have hget' : ∀ q (hq : q < ws.length), I.adj[u][off + 1 + q]'(by omega) = ws[q] := by
      intro q hq; have h1 := hget (q + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h1
      simpa only [Nat.add_assoc, Nat.add_comm 1 q] using h1
    let r1 := kahnRelaxNeighbors I.n I.terminals [v] st.inDeg st.queue
    let st1 : KahnState := { queue := r1.2, inDeg := r1.1, revOrder := st.revOrder }
    have hkv1 : KahnValid I.n I.terminals st1 := kahnValid_relax [v] st hkv
    by_cases htv : I.terminals.contains v = true
    · exact kahnRelaxInner_term_step hfit hu hv_lt htv hoff hfo_u1 hL hin hit hkm hedge hj hje
        (fun s₁ => ih (off + 1) st1 s₁ (by omega) hget' hkv1)
    · have htv' : I.terminals.contains v = false := Bool.eq_false_iff.mpr htv
      by_cases hd1 : st.inDeg.getD v 0 = 1
      · exact kahnRelaxInner_enqueue_step hfit hu hv_lt htv' hd1 hoff hfo_u1 hkv hL hin hit hkm
          hedge hj hje (fun s₁ => ih (off + 1) st1 s₁ (by omega) hget' hkv1)
      · exact kahnRelaxInner_dec_step hfit hu hv_lt htv' hd1 hoff hfo_u1 hkv hL hin hit hkm
          hedge hj hje (fun s₁ => ih (off + 1) st1 s₁ (by omega) hget' hkv1)

end Papers.arxiv_2608_30945.DAGProgram

end
