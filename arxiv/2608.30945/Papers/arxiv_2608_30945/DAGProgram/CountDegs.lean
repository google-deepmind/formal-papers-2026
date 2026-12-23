/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.Init
public import Papers.arxiv_2608_30945.DAGProgram.RevSpec

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Degree counting and reverse CSR prefix sums (`O(1 + n + m)`)

This file implements and verifies the first two passes of reverse-CSR construction:
1. `countDegsCode`: scans every outgoing edge `(u, v)` of every non-terminal `u` and computes
   `revCur[v] = revDegOf I.adj I.terminals v` and
   `inDeg[v] = (nonTerminalInDegrees I.adj I.terminals).getD v 0` in `14 * n + 17 * m + 3`
   instructions.
2. `revPrefixSumCode`: computes `revOff[v] = revOffset I.adj I.terminals v` (`0 ≤ v ≤ n`) and
   resets `revCur[v] = revOffset I.adj I.terminals v` (`0 ≤ v < n`) in `9 * n + 6` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Pass 1: `countDegsCode` -/

/-- Inner edge-counting loop of `countDegsCode`. -/
@[expose] def countDegsInner : Code .standard 40 :=
  ram[
    while rJ < rJEnd do [
      rVal1 ← rEdgeB + rJ;
      rVal1 ← *rVal1;
      rKey1 ← rRevCurB + rVal1;
      rKey2 ← *rKey1;
      rKey2 ← rKey2 + cOne;
      *rKey1 ← rKey2;
      rVal2 ← rIsTermB + rVal1;
      rVal2 ← *rVal2;
      if rVal2 = cZero then [
        rKey1 ← rInDegB + rVal1;
        rKey2 ← *rKey1;
        rKey2 ← rKey2 + cOne;
        *rKey1 ← rKey2
      ] else [
        rKey1 ← rKey1
      ];
      rJ ← rJ + cOne
    ]
  ]

/-- Counts `revCur[v]` (non-terminal in-degree) and `inDeg[v]` (for non-terminals `v`). -/
@[expose] def countDegsCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    while rPos < rN do [
      rVal1 ← rIsTermB + rPos;
      rVal1 ← *rVal1;
      if rVal1 = cZero then [
        rVal1 ← rFwdOffB + rPos;
        rJ ← *rVal1;
        rVal1 ← rVal1 + cOne;
        rJEnd ← *rVal1;
        ⟪countDegsInner⟫
      ] else [
        rVal1 ← rVal1
      ];
      rPos ← rPos + cOne
    ]
  ]

/-- `countDegsCode` is `rand`-free. -/
theorem isRandFree_countDegsCode : countDegsCode.IsRandFree := by decide +kernel

/-- Postcondition of `countDegsInner` for a remaining suffix `es` of `I.adj[u]`. -/
private def CountDegsInnerPost (I : WeightedInstance) (w u : ℕ) (es : List ℕ)
    (dAcc : List ℕ) (nAcc : List (List ℕ)) (x : Data 40) : Prop :=
  ∃ y, ExecWithin w countDegsInner x y (17 * es.length + 2) ∧
    (∀ v, v < I.n → y.mem (inDegBase I.n I.terminals.length I.m + v) =
      (inDegEdges I.n I.terminals es dAcc).getD v 0) ∧
    (∀ v, v < I.n → y.mem (revCurBase I.n I.terminals.length I.m + v) =
      ((inNbrEdges I.n u es nAcc).getD v []).length) ∧
    (∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
        a < inDegBase I.n I.terminals.length I.m + I.n) →
      ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
        a < revCurBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 36 → r ≠ rJ → y.regs r = x.regs r)

/-- Address-ordering bounds used by one iteration of `countDegsInner`. -/
private theorem countDegsInner_addr_bounds (n k m : ℕ) :
    isTermBase n k m + n ≤ inDegBase n k m ∧ inDegBase n k m + n ≤ revCurBase n k m ∧
      outBase n k m ≤ isTermBase n k m ∧ revCurBase n k m + n ≤ topAddr n k m := by
  refine ⟨by simp only [inDegBase, fwdOffBase]; omega,
    by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega,
    by simp only [isTermBase, partBase]; omega,
    by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase,
      revEdgeBase]; omega⟩

/-- One step of `countDegsInner` when target `v` is a terminal (`isTerm[v] = 1`). -/
private theorem countDegsInner_term_step {I : WeightedInstance} {w u off v : ℕ} {es : List ℕ}
    {dAcc : List ℕ} {nAcc : List (List ℕ)} {x : Data 40}
    (hfit : FitsEnvelope I w) (hu : u < I.adj.length) (hv_lt : v < I.n)
    (htv : I.terminals.contains v = true)
    (hoff : off + (es.length + 1) = I.adj[u].length)
    (hd : dAcc.length = I.n) (hn : nAcc.length = I.n)
    (hrc_succ_le : (nAcc.getD v []).length + 1 ≤ I.m)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m)
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ z, z < I.n → x.mem (isTermBase I.n I.terminals.length I.m + z) =
      if I.terminals.contains z then 1 else 0)
    (hid : ∀ z, z < I.n → x.mem (inDegBase I.n I.terminals.length I.m + z) = dAcc.getD z 0)
    (hrc : ∀ z, z < I.n → x.mem (revCurBase I.n I.terminals.length I.m + z) =
      (nAcc.getD z []).length)
    (hedge : x.mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v)
    (hj : x.regs rJ = fwdOffset I.adj u + off)
    (hje : x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length)
    (hih : ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ → InputMem I s₁.mem →
      (∀ z, z < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + z) =
        if I.terminals.contains z then 1 else 0) →
      (∀ z, z < I.n → s₁.mem (inDegBase I.n I.terminals.length I.m + z) = dAcc.getD z 0) →
      (∀ z, z < I.n → s₁.mem (revCurBase I.n I.terminals.length I.m + z) =
        ((nAcc.set v (u :: nAcc.getD v [])).getD z []).length) →
      s₁.regs rJ = fwdOffset I.adj u + (off + 1) →
      s₁.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
      CountDegsInnerPost I w u es dAcc (nAcc.set v (u :: nAcc.getD v [])) s₁) :
    CountDegsInnerPost I w u (v :: es) dAcc nAcc x := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  obtain ⟨h1, h2, h3, h4⟩ := countDegsInner_addr_bounds I.n I.terminals.length I.m
  have hf1 : Fits w (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) :=
    hfit.of_le (by simp only [edgeBase]; omega)
  have hf2 : Fits w (revCurBase I.n I.terminals.length I.m + v) := hfit.of_le (by omega)
  have hf3 : Fits w ((nAcc.getD v []).length + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (isTermBase I.n I.terminals.length I.m + v) := hfit.of_le (by omega)
  have hf7 : Fits w (fwdOffset I.adj u + off + 1) := hfit.of_le (by omega)
  have hne_it_rc : isTermBase I.n I.terminals.length I.m + v ≠
      revCurBase I.n I.terminals.length I.m + v := by omega
  have hne_zero : (if I.terminals.contains v = true then 1 else 0) ≠ 0 := by
    simp only [htv, ↓reduceIte]; omega
  apply WP.exists_execWithin; unfold countDegsInner
  apply WP.loop_iter (by simp only [Cond.Holds]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rEdgeB_eq, hL.regs_rRevCurB_eq,
    hL.regs_rIsTermB_eq, hj, hedge,
    hrc v hv_lt, hit v hv_lt, hne_it_rc, hne_zero]
  apply WP.name; intro s₁ hs₁
  have hmem_s₁ : s₁.mem = Function.update x.mem (revCurBase I.n I.terminals.length I.m + v)
      ((nAcc.getD v []).length + 1) := by subst hs₁; simp only [Data.set_mem, Data.write_mem]
  obtain ⟨y, hy_ex, hy_id, hy_rc, hy_out, hy_reg⟩ := hih s₁
    (hL.of_eq fun r hr => by subst hs₁; wram_simp)
    (hin.of_eq_below fun a ha => by rw [hmem_s₁, Function.update_of_ne (by omega)])
    (fun z hz => by rw [hmem_s₁, Function.update_of_ne (by omega)]; exact hit z hz)
    (fun z hz => by rw [hmem_s₁, Function.update_of_ne (by omega)]; exact hid z hz)
    (fun z hz => by
      rw [hmem_s₁, getD_set_eq nAcc (by omega) (by omega)]
      by_cases hzv : z = v
      · subst hzv; simp only [Function.update_self, ↓reduceIte, List.length_cons]
      · rw [Function.update_of_ne (by omega)]; simp only [hzv, ↓reduceIte]; exact hrc z hz)
    (by rw [hs₁, Data.set_regs_self, Nat.add_assoc]) (by subst hs₁; wram_simp [hje])
  have hstep_d : inDegEdges I.n I.terminals (v :: es) dAcc =
      inDegEdges I.n I.terminals es dAcc := by
    rw [inDegEdges_cons]; simp only [hv_lt, htv, Bool.not_true, Bool.false_eq_true, and_false,
      ↓reduceIte]
  have hstep_n : inNbrEdges I.n u (v :: es) nAcc =
      inNbrEdges I.n u es (nAcc.set v (u :: nAcc.getD v [])) := by
    rw [inNbrEdges_cons]; simp only [hv_lt, ↓reduceIte]
  apply WP.of_execWithin hy_ex
  refine ⟨by simp only [List.length_cons]; omega, fun z hz => hstep_d ▸ hy_id z hz,
    fun z hz => hstep_n ▸ hy_rc z hz, fun a ha1 ha2 => ?_,
    fun r hr hne => (hy_reg r hr hne).trans (by subst hs₁; wram_simp [hne])⟩
  rw [hy_out a ha1 ha2, hmem_s₁, Function.update_of_ne (by omega)]

/-- Word-size and disjointness bounds for one non-terminal edge of `countDegsInner`. -/
private structure CountDegsNontermBounds (I : WeightedInstance) (w u off v deg rc : ℕ) : Prop where
  disj_out_it : outBase I.n I.terminals.length I.m ≤ isTermBase I.n I.terminals.length I.m
  disj_it_id : isTermBase I.n I.terminals.length I.m + I.n ≤ inDegBase I.n I.terminals.length I.m
  disj_id_rc : inDegBase I.n I.terminals.length I.m + I.n ≤ revCurBase I.n I.terminals.length I.m
  f1 : Fits w (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off))
  f2 : Fits w (revCurBase I.n I.terminals.length I.m + v)
  f3 : Fits w (rc + 1)
  f4 : Fits w (isTermBase I.n I.terminals.length I.m + v)
  f5 : Fits w (inDegBase I.n I.terminals.length I.m + v)
  f6 : Fits w (deg + 1)
  f7 : Fits w (fwdOffset I.adj u + off + 1)
  ne_it_rc : isTermBase I.n I.terminals.length I.m + v ≠ revCurBase I.n I.terminals.length I.m + v
  ne_id_rc : inDegBase I.n I.terminals.length I.m + v ≠ revCurBase I.n I.terminals.length I.m + v

/-- Proves `CountDegsNontermBounds` for a non-terminal target `v`. -/
private theorem countDegsNontermBounds_mk {I : WeightedInstance} {w u off v deg rc : ℕ}
    (hfit : FitsEnvelope I w) (hu : u < I.adj.length) (hv_lt : v < I.n)
    (hoff_lt : off < I.adj[u].length)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m) (hdeg : deg ≤ rc) (hrc : rc + 1 ≤ I.m) :
    CountDegsNontermBounds I w u off v deg rc := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  obtain ⟨h1, h2, h3, h4⟩ := countDegsInner_addr_bounds I.n I.terminals.length I.m
  exact ⟨h3, h1, h2, hfit.of_le (by simp only [edgeBase]; omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), by omega, by omega⟩

/-- One step of `countDegsInner` when target `v` is a non-terminal (`isTerm[v] = 0`). -/
private theorem countDegsInner_nonterm_step {I : WeightedInstance} {w u off v : ℕ} {es : List ℕ}
    {dAcc : List ℕ} {nAcc : List (List ℕ)} {x : Data 40}
    (hfit : FitsEnvelope I w) (hu : u < I.adj.length) (hv_lt : v < I.n)
    (htv : I.terminals.contains v = false) (hoff : off + (es.length + 1) = I.adj[u].length)
    (hd : dAcc.length = I.n) (hn : nAcc.length = I.n)
    (hid_le : dAcc.getD v 0 ≤ (nAcc.getD v []).length)
    (hrc_succ_le : (nAcc.getD v []).length + 1 ≤ I.m)
    (hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m)
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ z, z < I.n → x.mem (isTermBase I.n I.terminals.length I.m + z) =
      if I.terminals.contains z then 1 else 0)
    (hid : ∀ z, z < I.n → x.mem (inDegBase I.n I.terminals.length I.m + z) = dAcc.getD z 0)
    (hrc : ∀ z, z < I.n → x.mem (revCurBase I.n I.terminals.length I.m + z) =
      (nAcc.getD z []).length)
    (hedge : x.mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v)
    (hj : x.regs rJ = fwdOffset I.adj u + off)
    (hje : x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length)
    (hih : ∀ s₁, LayoutRegs I.n I.terminals.length I.m s₁ → InputMem I s₁.mem →
      (∀ z, z < I.n → s₁.mem (isTermBase I.n I.terminals.length I.m + z) =
        if I.terminals.contains z then 1 else 0) →
      (∀ z, z < I.n → s₁.mem (inDegBase I.n I.terminals.length I.m + z) =
        (dAcc.set v (dAcc.getD v 0 + 1)).getD z 0) →
      (∀ z, z < I.n → s₁.mem (revCurBase I.n I.terminals.length I.m + z) =
        ((nAcc.set v (u :: nAcc.getD v [])).getD z []).length) →
      s₁.regs rJ = fwdOffset I.adj u + (off + 1) →
      s₁.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
      CountDegsInnerPost I w u es (dAcc.set v (dAcc.getD v 0 + 1))
        (nAcc.set v (u :: nAcc.getD v [])) s₁) :
    CountDegsInnerPost I w u (v :: es) dAcc nAcc x := by
  obtain ⟨h1, h2, h3, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hne_it_rc, hne_id_rc⟩ :=
    countDegsNontermBounds_mk (off := off) hfit hu hv_lt (by omega) hfo_u1 hid_le hrc_succ_le
  have hzero : (if I.terminals.contains v = true then 1 else 0) = 0 := by
    simp only [htv, Bool.false_eq_true, ↓reduceIte]
  apply WP.exists_execWithin; unfold countDegsInner
  apply WP.loop_iter (by simp only [Cond.Holds]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rEdgeB_eq, hL.regs_rRevCurB_eq,
    hL.regs_rIsTermB_eq, hL.regs_rInDegB_eq,
    hj, hedge, hrc v hv_lt, hit v hv_lt, hid v hv_lt, hne_it_rc, hne_id_rc, hzero]
  apply WP.name; intro s₁ hs₁
  have hmem_s₁ : s₁.mem = Function.update
      (Function.update x.mem (revCurBase I.n I.terminals.length I.m + v)
        ((nAcc.getD v []).length + 1))
      (inDegBase I.n I.terminals.length I.m + v) (dAcc.getD v 0 + 1) := by
    subst hs₁; simp only [Data.set_mem, Data.write_mem]
  obtain ⟨y, hy_ex, hy_id, hy_rc, hy_out, hy_reg⟩ := hih s₁
    (hL.of_eq fun r hr => by subst hs₁; wram_simp)
    (hin.of_eq_below fun a ha => by
      rw [hmem_s₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun z hz => by
      rw [hmem_s₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hit z hz)
    (fun z hz => by
      rw [hmem_s₁, getD_set_eq dAcc (by omega) (by omega)]
      by_cases hzv : z = v
      · subst hzv; simp only [Function.update_self, ↓reduceIte]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp only [hzv, ↓reduceIte]; exact hid z hz)
    (fun z hz => by
      rw [hmem_s₁, Function.update_of_ne (by omega), getD_set_eq nAcc (by omega) (by omega)]
      by_cases hzv : z = v
      · subst hzv; simp only [Function.update_self, ↓reduceIte, List.length_cons]
      · rw [Function.update_of_ne (by omega)]; simp only [hzv, ↓reduceIte]; exact hrc z hz)
    (by rw [hs₁, Data.set_regs_self, Nat.add_assoc]) (by subst hs₁; wram_simp [hje])
  have hstep_d : inDegEdges I.n I.terminals (v :: es) dAcc =
      inDegEdges I.n I.terminals es (dAcc.set v (dAcc.getD v 0 + 1)) := by
    rw [inDegEdges_cons]; simp only [hv_lt, htv, Bool.not_false, and_self, ↓reduceIte]
  have hstep_n : inNbrEdges I.n u (v :: es) nAcc =
      inNbrEdges I.n u es (nAcc.set v (u :: nAcc.getD v [])) := by
    rw [inNbrEdges_cons]; simp only [hv_lt, ↓reduceIte]
  apply WP.of_execWithin hy_ex
  refine ⟨by simp only [List.length_cons]; omega, fun z hz => hstep_d ▸ hy_id z hz,
    fun z hz => hstep_n ▸ hy_rc z hz, fun a ha1 ha2 => by
      rw [hy_out a ha1 ha2, hmem_s₁, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)],
    fun r hr hne => (hy_reg r hr hne).trans (by subst hs₁; wram_simp [hne])⟩

/-- Accumulator bounds after advancing `countDegsInner` past one outgoing edge `(u, v)`. -/
private theorem countDegsInner_step_bounds {I : WeightedInstance} {u v : ℕ} {es : List ℕ}
    {dAcc : List ℕ} {nAcc : List (List ℕ)} (hv_lt : v < I.n)
    (hd : dAcc.length = I.n) (hn : nAcc.length = I.n)
    (hle : ∀ z, z < I.n → dAcc.getD z 0 ≤ (nAcc.getD z []).length)
    (hbound : ∀ z, z < I.n → ((inNbrEdges I.n u (v :: es) nAcc).getD z []).length ≤ I.m) :
    (nAcc.getD v []).length + 1 ≤ I.m ∧
    (∀ z, z < I.n →
      ((inNbrEdges I.n u es (nAcc.set v (u :: nAcc.getD v []))).getD z []).length ≤ I.m) ∧
    (∀ z, z < I.n → (if !(I.terminals.contains v) then dAcc.set v (dAcc.getD v 0 + 1)
      else dAcc).getD z 0 ≤ ((nAcc.set v (u :: nAcc.getD v [])).getD z []).length) := by
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := length_getD_inNbrEdges_le I.n u es (nAcc.set v (u :: nAcc.getD v []))
      (by rw [List.length_set, hn]) v
    have h2 := hbound v hv_lt
    rw [inNbrEdges_cons] at h2; simp only [hv_lt, ↓reduceIte] at h2
    rw [getD_set_eq nAcc (by omega) (by omega)] at h1
    simp only [↓reduceIte, List.length_cons] at h1; exact h1.trans h2
  · have h2 := hbound z hz; rw [inNbrEdges_cons] at h2; simp only [hv_lt, ↓reduceIte] at h2
    exact h2
  · have hstep := inDegEdges_le_inNbrEdges I.n u I.terminals [v] dAcc nAcc hd hn hle z hz
    rw [inDegEdges_cons, inNbrEdges_cons] at hstep
    simpa only [inDegEdges, inNbrEdges, List.foldl_nil, hv_lt, true_and, ↓reduceIte] using hstep

/-- Specification of `countDegsInner` scanning a suffix `es` of `I.adj[u]`. -/
private theorem countDegsInner_spec {I : WeightedInstance} {w u : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (hu : u < I.adj.length) :
    ∀ (es : List ℕ) (off : ℕ) (dAcc : List ℕ) (nAcc : List (List ℕ)) (x : Data 40)
      (hoff : off + es.length = I.adj[u].length),
      (∀ q (hq : q < es.length), I.adj[u][off + q]'(by omega) = es[q]) →
      dAcc.length = I.n → nAcc.length = I.n →
      (∀ v, v < I.n → dAcc.getD v 0 ≤ (nAcc.getD v []).length) →
      (∀ v, v < I.n → ((inNbrEdges I.n u es nAcc).getD v []).length ≤ I.m) →
      LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      (∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v < I.n → x.mem (inDegBase I.n I.terminals.length I.m + v) = dAcc.getD v 0) →
      (∀ v, v < I.n → x.mem (revCurBase I.n I.terminals.length I.m + v) =
        (nAcc.getD v []).length) →
      x.regs rJ = fwdOffset I.adj u + off →
      x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
      CountDegsInnerPost I w u es dAcc nAcc x := by
  intro es; induction es with
  | nil =>
    intro off dAcc nAcc x hoff _ _ _ _ _ _ _ _ hid hrc hj hje
    simp only [List.length_nil, Nat.add_zero] at hoff
    exact ⟨x, (ExecWithin.loop_exit (by simp only [Cond.Holds]; omega)).mono (by omega),
      hid, hrc, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons v es ih =>
    intro off dAcc nAcc x hoff hget hd hn hle hbound hL hin hit hid hrc hj hje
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
    have hget' : ∀ q (hq : q < es.length), I.adj[u][off + 1 + q]'(by omega) = es[q] := by
      intro q hq
      have h1 := hget (q + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h1
      simpa only [Nat.add_assoc, Nat.add_comm 1 q] using h1
    obtain ⟨hrc_succ_le, hbound1, hle1⟩ := countDegsInner_step_bounds hv_lt hd hn hle hbound
    by_cases htv : I.terminals.contains v = true
    · exact countDegsInner_term_step hfit hu hv_lt htv hoff hd hn hrc_succ_le hfo_u1
        hL hin hit hid hrc hedge hj hje fun s₁ => ih (off + 1) dAcc
        (nAcc.set v (u :: nAcc.getD v [])) s₁ (by omega) hget' hd (by rw [List.length_set, hn])
        (fun z hz => by
          simpa only [htv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hle1 z hz) hbound1
    · have htv' : I.terminals.contains v = false := Bool.eq_false_iff.mpr htv
      exact countDegsInner_nonterm_step hfit hu hv_lt htv' hoff hd hn (hle v hv_lt) hrc_succ_le
        hfo_u1 hL hin hit hid hrc hedge hj hje fun s₁ => ih (off + 1)
        (dAcc.set v (dAcc.getD v 0 + 1)) (nAcc.set v (u :: nAcc.getD v [])) s₁ (by omega) hget'
        (by rw [List.length_set, hd]) (by rw [List.length_set, hn])
        (fun z hz => by simpa only [htv', Bool.not_false, ↓reduceIte] using hle1 z hz) hbound1

/-- Postcondition of the outer loop of `countDegsCode` for `rem` remaining vertices from `u`. -/
private def CountDegsOuterPost (I : WeightedInstance) (w rem u : ℕ) (x : Data 40) : Prop :=
  ∃ y, ExecWithin w
      (ram[
        while rPos < rN do [
          rVal1 ← rIsTermB + rPos; rVal1 ← *rVal1;
          if rVal1 = cZero then [
            rVal1 ← rFwdOffB + rPos; rJ ← *rVal1; rVal1 ← rVal1 + cOne; rJEnd ← *rVal1;
            ⟪countDegsInner⟫
          ] else [rVal1 ← rVal1];
          rPos ← rPos + cOne
        ]
      ]) x y (14 * rem + 17 * (I.m - fwdOffset I.adj u) + 2) ∧
    (∀ v, v < I.n → y.mem (inDegBase I.n I.terminals.length I.m + v) =
      (nonTerminalInDegrees I.adj I.terminals).getD v 0) ∧
    (∀ v, v < I.n → y.mem (revCurBase I.n I.terminals.length I.m + v) =
      revDegOf I.adj I.terminals v) ∧
    (∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
        a < inDegBase I.n I.terminals.length I.m + I.n) →
      ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
        a < revCurBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r)

/-- Word-size bounds for one iteration of `countDegsOuter`. -/
private theorem countDegsOuter_fits {I : WeightedInstance} {w u : ℕ}
    (hfit : FitsEnvelope I w) (hu : u < I.n) :
    Fits w (isTermBase I.n I.terminals.length I.m + u) ∧
    Fits w (fwdOffBase I.n I.terminals.length I.m + u) ∧
    Fits w (fwdOffBase I.n I.terminals.length I.m + u + 1) ∧ Fits w (u + 1) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  exact ⟨hfit.of_le (by simp only [isTermBase, partBase, outBase]; omega),
    hfit.of_le (by simp only [fwdOffBase, isTermBase, partBase, outBase]; omega),
    hfit.of_le (by simp only [fwdOffBase, isTermBase, partBase, outBase]; omega),
    hfit.of_le (by omega)⟩

/-- Transfers input, `isTerm`, and `fwdOff` memory invariants below `inDegBase`. -/
private theorem countDegsOuter_frame {I : WeightedInstance} {mem0 mem1 : ℕ → ℕ}
    (hin : InputMem I mem0)
    (hit : ∀ v, v < I.n → mem0 (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → mem0 (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hbelow : ∀ a, a < inDegBase I.n I.terminals.length I.m → mem1 a = mem0 a) :
    InputMem I mem1 ∧
      (∀ v, v < I.n → mem1 (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) ∧
      (∀ v, v ≤ I.n → mem1 (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) :=
  ⟨hin.of_eq_below fun a ha => hbelow a
      (by simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega),
    fun v hv => (hbelow _ (by simp only [inDegBase, fwdOffBase]; omega)).trans (hit v hv),
    fun v hv => (hbelow _ (by simp only [inDegBase]; omega)).trans (hfo v hv)⟩

/-- Non-terminal iteration of `countDegsOuter`. -/
private theorem countDegsOuter_nonterm_step {I : WeightedInstance} {w rem u : ℕ} {x : Data 40}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (hu : u < I.adj.length)
    (htu' : I.terminals.contains u = false) (hfo_le : fwdOffset I.adj (u + 1) ≤ I.m)
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hid : ∀ v, v < I.n → x.mem (inDegBase I.n I.terminals.length I.m + v) =
      (inDegPrefix I.adj I.terminals u).getD v 0)
    (hrc : ∀ v, v < I.n → x.mem (revCurBase I.n I.terminals.length I.m + v) =
      ((inNbrPrefix I.adj I.terminals u).getD v []).length)
    (hpos : x.regs rPos = u)
    (hstep_d' : inDegPrefix I.adj I.terminals (u + 1) =
      inDegEdges I.n I.terminals I.adj[u] (inDegPrefix I.adj I.terminals u))
    (hstep_n' : inNbrPrefix I.adj I.terminals (u + 1) =
      inNbrEdges I.n u I.adj[u] (inNbrPrefix I.adj I.terminals u))
    (hih : ∀ s₃, LayoutRegs I.n I.terminals.length I.m s₃ → InputMem I s₃.mem →
      (∀ v, v < I.n → s₃.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v ≤ I.n → s₃.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) →
      (∀ v, v < I.n → s₃.mem (inDegBase I.n I.terminals.length I.m + v) =
        (inDegPrefix I.adj I.terminals (u + 1)).getD v 0) →
      (∀ v, v < I.n → s₃.mem (revCurBase I.n I.terminals.length I.m + v) =
        ((inNbrPrefix I.adj I.terminals (u + 1)).getD v []).length) →
      s₃.regs rPos = u + 1 → CountDegsOuterPost I w rem (u + 1) s₃) :
    CountDegsOuterPost I w (rem + 1) u x := by
  have hun : u < I.n := hu
  have hfo_succ := fwdOffset_succ hu
  obtain ⟨hf1, hf2, hf3, hf4⟩ := countDegsOuter_fits hfit hun
  have hfo_u1 : x.mem (fwdOffBase I.n I.terminals.length I.m + u + 1) =
      fwdOffset I.adj u + I.adj[u].length := by
    rw [Nat.add_assoc, hfo (u + 1) (by omega), hfo_succ]
  have hz0 : (if I.terminals.contains u = true then 1 else 0) = 0 := by
    simp only [htu', Bool.false_eq_true, ↓reduceIte]
  have hbound : ∀ v, v < I.n →
      ((inNbrEdges I.n u I.adj[u] (inNbrPrefix I.adj I.terminals u)).getD v []).length ≤ I.m :=
    fun v hv => hstep_n' ▸ (length_getD_inNbrPrefix_mono I.adj I.terminals (by omega : u + 1 ≤ I.n)
      v).trans ((revDegOf_le_revOffset_n I.adj I.terminals hv).trans (revOffset_n_le_m ..))
  apply WP.exists_execWithin
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hL.regs_rFwdOffB_eq, hpos,
    hit u hu, hz0, hfo u (by omega), hfo_u1]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
  obtain ⟨s₂, hs₂_ex, hs₂_id, hs₂_rc, hs₂_out, hs₂_reg⟩ :=
    countDegsInner_spec hvalid hfit hu I.adj[u] 0
      (inDegPrefix I.adj I.terminals u) (inNbrPrefix I.adj I.terminals u) s₁
      (by omega) (fun _ _ => by simp only [Nat.zero_add])
      (length_inDegPrefix I.adj I.terminals u) (length_inNbrPrefix I.adj I.terminals u)
      (inDegPrefix_le_inNbrPrefix I.adj I.terminals u) hbound
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by rw [hs₁_mem]; exact hin)
      (by rw [hs₁_mem]; exact hit) (by rw [hs₁_mem]; exact hid) (by rw [hs₁_mem]; exact hrc)
      (by subst hs₁; wram_simp) (by subst hs₁; wram_simp)
  have hs₂_L := hL.of_eq fun r hr =>
    (hs₂_reg r (by omega) (fun h => by subst h; exact absurd hr (by decide))).trans
      (by subst hs₁; wram_simp)
  have hs₂_pos : s₂.regs rPos = u :=
    (hs₂_reg rPos (by decide) (by decide)).trans (by subst hs₁; wram_simp [hpos])
  apply WP.of_execWithin hs₂_ex; wram_exec [hs₂_L.regs_cOne_eq, hs₂_pos]
  apply WP.name; intro s₃ hs₃
  have hs₃_mem : s₃.mem = s₂.mem := by subst hs₃; simp only [Data.set_mem]
  obtain ⟨hs₃_in, hs₃_it, hs₃_fo⟩ :=
    countDegsOuter_frame (mem1 := s₃.mem) hin hit hfo fun a ha => by
    rw [hs₃_mem, hs₂_out a (by omega)
      (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega), hs₁_mem]
  obtain ⟨y, hy_ex, hy_id, hy_rc, hy_out, hy_reg⟩ := hih s₃
    (hs₂_L.of_eq fun r hr => by subst hs₃; wram_simp) hs₃_in hs₃_it hs₃_fo
    (fun v hv => by rw [hs₃_mem, hstep_d']; exact hs₂_id v hv)
    (fun v hv => by rw [hs₃_mem, hstep_n']; exact hs₂_rc v hv) (by rw [hs₃, Data.set_regs_self])
  apply WP.of_execWithin hy_ex
  refine ⟨by omega, hy_id, hy_rc,
    fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by rw [hs₃_mem, hs₂_out a ha1 ha2, hs₁_mem]),
    fun r hr => (hy_reg r hr).trans ((by subst hs₃; wram_simp : s₃.regs r = s₂.regs r).trans
      ((hs₂_reg r (by omega) (fun h => by subst h; exact absurd hr (by decide))).trans
        (by subst hs₁; wram_simp)))⟩

/-- Outer loop proof for `countDegsCode`. -/
private theorem countDegsOuter_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) :
    ∀ (rem u : ℕ) (x : Data 40),
      u + rem = I.n → LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      (∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) →
      (∀ v, v < I.n → x.mem (inDegBase I.n I.terminals.length I.m + v) =
        (inDegPrefix I.adj I.terminals u).getD v 0) →
      (∀ v, v < I.n → x.mem (revCurBase I.n I.terminals.length I.m + v) =
        ((inNbrPrefix I.adj I.terminals u).getD v []).length) →
      x.regs rPos = u → CountDegsOuterPost I w rem u x := by
  intro rem; induction rem with
  | zero =>
    intro u x hun hL _ _ _ hid hrc hpos
    have hu : u = I.n := by omega
    subst hu
    have hexit : ¬ (Cond.lt rPos rN).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hid, hrc,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro u x hun hL hin hit hfo hid hrc hpos
    have hu : u < I.adj.length := by dsimp only [WeightedInstance.n] at hun; omega
    have hfo_le : fwdOffset I.adj (u + 1) ≤ I.m := by
      have h1 := fwdOffset_mono I.adj (by omega : u + 1 ≤ I.adj.length)
      rw [fwdOffset_length] at h1; exact h1
    have hstep_d : inDegPrefix I.adj I.terminals (u + 1) =
        if I.terminals.contains u then inDegPrefix I.adj I.terminals u
        else inDegEdges I.n I.terminals I.adj[u] (inDegPrefix I.adj I.terminals u) := by
      simp only [inDegPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    have hstep_n : inNbrPrefix I.adj I.terminals (u + 1) =
        if I.terminals.contains u then inNbrPrefix I.adj I.terminals u
        else inNbrEdges I.n u I.adj[u] (inNbrPrefix I.adj I.terminals u) := by
      simp only [inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    by_cases htu : I.terminals.contains u = true
    · obtain ⟨hf1, _, _, hf4⟩ := countDegsOuter_fits hfit hu
      have hne0 : (if I.terminals.contains u = true then 1 else 0) ≠ 0 := by
        simp only [htu, ↓reduceIte]; omega
      apply WP.exists_execWithin
      apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
      wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hpos, hit u hu, hne0]
      apply WP.name; intro s₁ hs₁
      have hmem_s₁ : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
      obtain ⟨y, hy_ex, hy_id, hy_rc, hy_out, hy_reg⟩ :=
        ih (u + 1) s₁ (by omega) (hL.of_eq fun r hr => by subst hs₁; wram_simp)
          (by rw [hmem_s₁]; exact hin) (by rw [hmem_s₁]; exact hit) (by rw [hmem_s₁]; exact hfo)
          (fun v hv => by rw [hmem_s₁, hstep_d]; simp only [htu, ↓reduceIte]; exact hid v hv)
          (fun v hv => by rw [hmem_s₁, hstep_n]; simp only [htu, ↓reduceIte]; exact hrc v hv)
          (by rw [hs₁, Data.set_regs_self])
      apply WP.of_execWithin hy_ex
      exact ⟨by have := fwdOffset_succ hu; omega, hy_id, hy_rc,
        fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by rw [hmem_s₁]),
        fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩
    · have htu' : I.terminals.contains u = false := Bool.eq_false_iff.mpr htu
      exact countDegsOuter_nonterm_step hvalid hfit hu htu' hfo_le hL hin hit hfo hid hrc hpos
        (by rw [hstep_d]; simp only [htu', Bool.false_eq_true, ↓reduceIte])
        (by rw [hstep_n]; simp only [htu', Bool.false_eq_true, ↓reduceIte])
        (fun s₃ => ih (u + 1) s₃ (by omega))

/-- Specification of `countDegsCode` in `14 * n + 17 * m + 3` instructions. -/
theorem countDegsCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hid0 : ∀ v, v < I.n → x.mem (inDegBase I.n I.terminals.length I.m + v) = 0)
    (hrc0 : ∀ v, v < I.n → x.mem (revCurBase I.n I.terminals.length I.m + v) = 0) :
    ∃ y, ExecWithin w countDegsCode x y (14 * I.n + 17 * I.m + 3) ∧
      (∀ v, v < I.n → y.mem (inDegBase I.n I.terminals.length I.m + v) =
        (nonTerminalInDegrees I.adj I.terminals).getD v 0) ∧
      (∀ v, v < I.n → y.mem (revCurBase I.n I.terminals.length I.m + v) =
        revDegOf I.adj I.terminals v) ∧
      (∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
          a < inDegBase I.n I.terminals.length I.m + I.n) →
        ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
          a < revCurBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) := by
  apply WP.exists_execWithin
  unfold countDegsCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₁ hs₁
  obtain ⟨y, hy_ex, hy_id, hy_rc, hy_out, hy_reg⟩ :=
    countDegsOuter_spec hvalid hfit I.n 0 s₁ (by omega)
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by subst hs₁; exact hin)
      (by subst hs₁; exact hit) (by subst hs₁; exact hfo)
      (fun v hv => by
        subst hs₁; simp only [Data.set_mem, inDegPrefix, List.range_zero, List.foldl_nil,
          List.getD_eq_getElem?_getD, List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some]
        exact hid0 v hv)
      (fun v hv => by
        subst hs₁; simp only [Data.set_mem, inNbrPrefix, List.range_zero, List.foldl_nil,
          List.getD_eq_getElem?_getD, List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some,
          List.length_nil]
        exact hrc0 v hv)
      (by rw [hs₁, Data.set_regs_self])
  rw [fwdOffset_zero, Nat.sub_zero] at hy_ex
  apply WP.of_execWithin hy_ex
  exact ⟨by omega, hy_id, hy_rc, fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by subst hs₁; rfl),
    fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩

/-! ### Pass 2: `revPrefixSumCode` -/

/-- Computes `revOff[v] = revOffset I.adj I.terminals v` (`0 ≤ v ≤ n`) and resets
`revCur[v] = revOffset I.adj I.terminals v` (`0 ≤ v < n`). -/
@[expose] def revPrefixSumCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    rBest ← cZero;
    while rPos < rN do [
      rVal1 ← rRevOffB + rPos;
      *rVal1 ← rBest;
      rVal2 ← rRevCurB + rPos;
      rKey1 ← *rVal2;
      *rVal2 ← rBest;
      rBest ← rBest + rKey1;
      rPos ← rPos + cOne
    ];
    rVal1 ← rRevOffB + rN;
    *rVal1 ← rBest
  ]

/-- `revPrefixSumCode` is `rand`-free. -/
theorem isRandFree_revPrefixSumCode : revPrefixSumCode.IsRandFree := by decide +kernel

/-- One prefix-sum step updates `revOff[v]` and `revCur[v]` while preserving untouched entries. -/
private theorem revPrefixSum_step_inv {I : WeightedInstance} {v : ℕ} {mem mem' : ℕ → ℕ}
    (hv : v < I.n)
    (hro : ∀ u, u < v → mem (revOffBase I.n I.terminals.length I.m + u) =
      revOffset I.adj I.terminals u)
    (hrc1 : ∀ u, u < v → mem (revCurBase I.n I.terminals.length I.m + u) =
      revOffset I.adj I.terminals u)
    (hrc2 : ∀ u, v ≤ u → u < I.n → mem (revCurBase I.n I.terminals.length I.m + u) =
      revDegOf I.adj I.terminals u)
    (hmem : mem' = Function.update
      (Function.update mem (revOffBase I.n I.terminals.length I.m + v)
        (revOffset I.adj I.terminals v))
      (revCurBase I.n I.terminals.length I.m + v) (revOffset I.adj I.terminals v)) :
    (∀ u, u < v + 1 → mem' (revOffBase I.n I.terminals.length I.m + u) =
      revOffset I.adj I.terminals u) ∧
    (∀ u, u < v + 1 → mem' (revCurBase I.n I.terminals.length I.m + u) =
      revOffset I.adj I.terminals u) ∧
    (∀ u, v + 1 ≤ u → u < I.n → mem' (revCurBase I.n I.terminals.length I.m + u) =
      revDegOf I.adj I.terminals u) := by
  have hdisj : revOffBase I.n I.terminals.length I.m + (I.n + 1) ≤
      revCurBase I.n I.terminals.length I.m := by simp only [revCurBase]; omega
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu1 hu2 => ?_⟩
  · rw [hmem, Function.update_of_ne (by omega)]
    by_cases huv : u = v
    · subst huv; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hro u (by omega)
  · rw [hmem]
    by_cases huv : u = v
    · subst huv; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hrc1 u (by omega)
  · rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hrc2 u (by omega) hu2

/-- Loop proof for `revPrefixSumCode`. -/
private theorem revPrefixSumLoop_spec {I : WeightedInstance} {w : ℕ}
    (hfit : FitsEnvelope I w) :
    ∀ (rem v : ℕ) (x : Data 40),
      v + rem = I.n → LayoutRegs I.n I.terminals.length I.m x →
      x.regs rPos = v → x.regs rBest = revOffset I.adj I.terminals v →
      (∀ u, u < v → x.mem (revOffBase I.n I.terminals.length I.m + u) =
        revOffset I.adj I.terminals u) →
      (∀ u, u < v → x.mem (revCurBase I.n I.terminals.length I.m + u) =
        revOffset I.adj I.terminals u) →
      (∀ u, v ≤ u → u < I.n → x.mem (revCurBase I.n I.terminals.length I.m + u) =
        revDegOf I.adj I.terminals u) →
      ∃ y, ExecWithin w
          (ram[
            while rPos < rN do [
              rVal1 ← rRevOffB + rPos; *rVal1 ← rBest; rVal2 ← rRevCurB + rPos;
              rKey1 ← *rVal2; *rVal2 ← rBest; rBest ← rBest + rKey1; rPos ← rPos + cOne
            ]
          ]) x y (9 * rem + 2) ∧
        y.regs rBest = revOffset I.adj I.terminals I.n ∧
        (∀ u, u < I.n → y.mem (revOffBase I.n I.terminals.length I.m + u) =
          revOffset I.adj I.terminals u) ∧
        (∀ u, u < I.n → y.mem (revCurBase I.n I.terminals.length I.m + u) =
          revOffset I.adj I.terminals u) ∧
        (∀ a, ¬(revOffBase I.n I.terminals.length I.m ≤ a ∧
            a < revOffBase I.n I.terminals.length I.m + I.n) →
          ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
            a < revCurBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  intro rem; induction rem with
  | zero =>
    intro v x hvn hL hpos hbest hro hrc1 _
    have hvn' : v = I.n := by omega
    subst hvn'
    have hexit : ¬ (Cond.lt rPos rN).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hbest, hro, hrc1, fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  | succ rem ih =>
    intro v x hvn hL hpos hbest hro hrc1 hrc2
    have hv : v < I.n := by omega
    have htop := topAddr_eq I.n I.terminals.length I.m
    have hro_succ := revOffset_succ I.adj I.terminals v
    have hro_le : revOffset I.adj I.terminals (v + 1) ≤ I.m :=
      (revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)).trans
        (revOffset_n_le_m I.adj I.terminals)
    have hdisj : revOffBase I.n I.terminals.length I.m + (I.n + 1) ≤
        revCurBase I.n I.terminals.length I.m := by simp only [revCurBase]; omega
    have hrc_top : revCurBase I.n I.terminals.length I.m + I.n ≤
        topAddr I.n I.terminals.length I.m := by
      simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase,
        revEdgeBase]; omega
    have hf1 : Fits w (revOffBase I.n I.terminals.length I.m + v) := hfit.of_le (by omega)
    have hf2 : Fits w (revCurBase I.n I.terminals.length I.m + v) := hfit.of_le (by omega)
    have hf3 : Fits w (revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v) :=
      hfit.of_le (by omega)
    have hf4 : Fits w (v + 1) := hfit.of_le (by omega)
    have hne : revCurBase I.n I.terminals.length I.m + v ≠
        revOffBase I.n I.terminals.length I.m + v := by omega
    apply WP.exists_execWithin
    apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
    wram_exec [hL.regs_cOne_eq, hL.regs_rRevOffB_eq, hL.regs_rRevCurB_eq, hpos, hbest,
      hrc2 v le_rfl hv, hne]
    apply WP.name; intro s₁ hs₁
    have hmem_s₁ : s₁.mem = Function.update
        (Function.update x.mem (revOffBase I.n I.terminals.length I.m + v)
          (revOffset I.adj I.terminals v))
        (revCurBase I.n I.terminals.length I.m + v) (revOffset I.adj I.terminals v) := by
      subst hs₁; simp only [Data.set_mem, Data.write_mem]
    obtain ⟨hro', hrc1', hrc2'⟩ := revPrefixSum_step_inv hv hro hrc1 hrc2 hmem_s₁
    obtain ⟨y, hy_ex, hy_best, hy_ro, hy_rc, hy_out, hy_reg⟩ :=
      ih (v + 1) s₁ (by omega) (hL.of_eq fun r hr => by subst hs₁; wram_simp)
        (by rw [hs₁, Data.set_regs_self]) (by subst hs₁; wram_simp; exact hro_succ.symm)
        hro' hrc1' hrc2'
    apply WP.of_execWithin hy_ex
    refine ⟨by omega, hy_best, hy_ro, hy_rc, fun a ha1 ha2 => ?_,
      fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩
    rw [hy_out a ha1 ha2, hmem_s₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-- Specification of `revPrefixSumCode` in `9 * n + 6` instructions. -/
theorem revPrefixSumCode_spec {I : WeightedInstance} {w : ℕ}
    (hfit : FitsEnvelope I w) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrc : ∀ u, u < I.n → x.mem (revCurBase I.n I.terminals.length I.m + u) =
      revDegOf I.adj I.terminals u) :
    ∃ y, ExecWithin w revPrefixSumCode x y (9 * I.n + 6) ∧
      (∀ u, u ≤ I.n → y.mem (revOffBase I.n I.terminals.length I.m + u) =
        revOffset I.adj I.terminals u) ∧
      (∀ u, u < I.n → y.mem (revCurBase I.n I.terminals.length I.m + u) =
        revOffset I.adj I.terminals u) ∧
      (∀ a, ¬(revOffBase I.n I.terminals.length I.m ≤ a ∧
          a < revOffBase I.n I.terminals.length I.m + (I.n + 1)) →
        ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
          a < revCurBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hdisj : revOffBase I.n I.terminals.length I.m + (I.n + 1) ≤
      revCurBase I.n I.terminals.length I.m := by simp only [revCurBase]; omega
  have hf_end : Fits w (revOffBase I.n I.terminals.length I.m + I.n) :=
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase,
      usedBase, revEdgeBase, revCurBase]; omega)
  apply WP.exists_execWithin
  unfold revPrefixSumCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₁ hs₁
  obtain ⟨s₂, hs₂_ex, hs₂_best, hs₂_ro, hs₂_rc, hs₂_out, hs₂_reg⟩ :=
    revPrefixSumLoop_spec hfit I.n 0 s₁ (by omega)
      (hL.of_eq fun r hr => by subst hs₁; wram_simp)
      (by subst hs₁; wram_simp)
      (by rw [hs₁, Data.set_regs_self]; exact (revOffset_zero I.adj I.terminals).symm)
      (fun _ hu => by omega) (fun _ hu => by omega) (fun u _ hu => by subst hs₁; exact hrc u hu)
  have hs₂_L := hL.of_eq fun r hr => (hs₂_reg r (by omega)).trans (by subst hs₁; wram_simp)
  apply WP.of_execWithin hs₂_ex
  wram_exec [hs₂_L.regs_rRevOffB_eq, hs₂_L.regs_rN_eq, hs₂_best]
  refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
  · intro u hu
    simp only [Data.set_mem, Data.write_mem]
    by_cases hun : u = I.n
    · subst hun; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hs₂_ro u (by omega)
  · intro u hu
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hs₂_rc u hu
  · intro a ha1 ha2
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact (hs₂_out a (by omega) ha2).trans (by subst hs₁; rfl)
  · wram_simp
    exact (hs₂_reg r hr).trans (by subst hs₁; wram_simp)

end Papers.arxiv_2608_30945.DAGProgram

end
