/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.IO.Graph
public import Papers.arxiv_2608_30945.RAM.IO.InputDefs

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Parsing `WeightedInstance.limbWords` on the word RAM

This file provides `ParseWeighted` and `ParseWeightedWithGraph`, which parse
`Data.init I.limbWords` (the input of Proposition 5.9) in `O(N)` instructions
(`N = I.limbWords.length`) by skipping multiword capacities and weights in `O(1)` each, and
optionally build the CSR graph layout `HoldsGraph` of `(I.adj, I.terminals)` via `BuildGraph`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.IO

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## `ParseWeighted`: parsing `WeightedInstance.limbWords` in `O(N)` -/

namespace ParseWeighted

/-- Output: limb width `ℓ = I.limbWidth`. -/
abbrev ell : Fin 20 := 0
/-- Output: vertex count `n = I.n`. -/
abbrev n : Fin 20 := 1
/-- Output: terminal count `k = I.terminals.length`. -/
abbrev k : Fin 20 := 2
/-- Output: edge count `m = I.m`. -/
abbrev m : Fin 20 := 3
/-- Output: base address of `I.terminals` (`4`). -/
abbrev termAddr : Fin 20 := 4
/-- Output: base address of the capacity address array (`k` words). -/
abbrev capAddr : Fin 20 := 5
/-- Output: base address of the weight address array (`n` words). -/
abbrev wtAddr : Fin 20 := 6
/-- Output: base address of the out-degree array (`n` words). -/
abbrev degAddr : Fin 20 := 7
/-- Output: base address of the CSR offsets array (`n + 1` words). -/
abbrev offAddr : Fin 20 := 8
/-- Output: base address of the flattened out-neighbour list (`m` words). -/
abbrev adjAddr : Fin 20 := 9
/-- Output: new frontier address. -/
abbrev fr : Fin 20 := 10
/-- Scratch register. -/
abbrev tmp : Fin 20 := 11

/-- Injective 8-register scratch bank (`12..19`) for `IndexInts` and `BuildOffsets`. -/
@[expose] def bank8 (i : Fin 8) : Fin 20 := ⟨12 + i.1, by omega⟩

/-- `bank8` is injective. -/
theorem bank8_injective : Function.Injective bank8 := fun a b h =>
  Fin.ext (by simp only [bank8, Fin.mk.injEq] at h; omega)

/-- Phase 1: read header words and index the `k` capacities. -/
@[expose] def capsPhase : Code .standard 20 := ram[
  tmp ← #0;
  fr ← *tmp;
  tmp ← #1;
  fr ← fr + tmp;
  ell ← *tmp;
  tmp ← #2;
  n ← *tmp;
  tmp ← #3;
  k ← *tmp;
  termAddr ← #4;
  ⟪.op (.bin .add (bank8 IndexInts.cur) termAddr k)⟫;
  ⟪.op (.copy (bank8 IndexInts.cnt) k)⟫;
  ⟪.op (.copy (bank8 IndexInts.fr) fr)⟫;
  ⟪IndexInts.program.rename bank8⟫;
  ⟪.op (.copy capAddr (bank8 IndexInts.outArr))⟫;
  ⟪.op (.copy (bank8 IndexInts.cnt) n)⟫ ]

/-- Phase 2: index the `n` weights and prepare the `BuildOffsets` call. -/
@[expose] def weightsPhase : Code .standard 20 := ram[
  ⟪IndexInts.program.rename bank8⟫;
  ⟪.op (.copy wtAddr (bank8 IndexInts.outArr))⟫;
  ⟪.op (.copy degAddr (bank8 IndexInts.cur))⟫;
  adjAddr ← degAddr + n;
  ⟪.op (.copy fr (bank8 IndexInts.fr))⟫;
  ⟪.op (.copy (bank8 BuildOffsets.degSrc) degAddr)⟫;
  ⟪.op (.copy (bank8 BuildOffsets.n) n)⟫;
  ⟪.op (.copy (bank8 BuildOffsets.fr) fr)⟫ ]

/-- Phase 3: compute CSR offsets and total edge count `m`. -/
@[expose] def offsetsPhase : Code .standard 20 := ram[
  ⟪BuildOffsets.program.rename bank8⟫;
  ⟪.op (.copy offAddr (bank8 BuildOffsets.offArr))⟫;
  ⟪.op (.copy m (bank8 BuildOffsets.m))⟫;
  ⟪.op (.copy fr (bank8 BuildOffsets.fr))⟫ ]

/-- Complete routine parsing `Data.init I.limbWords`. -/
@[expose] def program : Code .standard 20 := ram[
  ⟪capsPhase⟫;
  ⟪weightsPhase⟫;
  ⟪offsetsPhase⟫ ]

/-- `ParseWeighted.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ParseWeighted.program` on `Data.init I.limbWords`. -/
structure Spec (I : WeightedInstance) (y : Data 20) : Prop where
  /-- Parsed arrays and counts match `I` below `y.regs fr`. -/
  parsed : ParsedWeighted I y.mem (y.regs ell) (y.regs n) (y.regs k) (y.regs m)
    (y.regs termAddr) (y.regs capAddr) (y.regs wtAddr) (y.regs degAddr) (y.regs offAddr)
    (y.regs adjAddr) (y.regs fr)
  /-- Exact final frontier address. -/
  fr_eq : y.regs fr = I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1)
  /-- Every cell at or above the new frontier holds `0`. -/
  zeroAbove : ZeroAbove y.mem (y.regs fr)

private theorem bank8_ne_low {r : Fin 20} (hr : r.1 < 12) (j : Fin 8) : bank8 j ≠ r := by
  intro h; have := congrArg Fin.val h; simp only [bank8] at this; omega

private structure AfterCaps (I : WeightedInstance) (d : Data 20) : Prop where
  ell_eq : d.regs ell = I.limbWidth
  n_eq : d.regs n = I.n
  k_eq : d.regs k = I.terminals.length
  term_eq : d.regs termAddr = 4
  cap_eq : d.regs capAddr = I.limbWords.length + 1
  cur_eq : d.regs (bank8 IndexInts.cur) =
    4 + I.terminals.length + (I.capacities.flatMap (encodeNum I.limbWidth)).length
  cnt_eq : d.regs (bank8 IndexInts.cnt) = I.n
  fr_eq : d.regs (bank8 IndexInts.fr) = I.limbWords.length + 1 + I.terminals.length
  caps : ∀ i (hi : i < I.capacities.length),
    HoldsNum d.mem (d.mem (I.limbWords.length + 1 + i)) I.limbWidth I.capacities[i]
  caps_below : ∀ i (hi : i < I.capacities.length),
    d.mem (I.limbWords.length + 1 + i) + 2 + numDigits I.limbWidth I.capacities[i] ≤
      I.limbWords.length + 1
  frame : MemUnchangedOutside (Data.init I.limbWords : Data 20).mem d.mem
    (I.limbWords.length + 1) (I.limbWords.length + 1 + I.terminals.length)

private structure AfterWeights (I : WeightedInstance) (d : Data 20) : Prop where
  ell_eq : d.regs ell = I.limbWidth
  n_eq : d.regs n = I.n
  k_eq : d.regs k = I.terminals.length
  term_eq : d.regs termAddr = 4
  cap_eq : d.regs capAddr = I.limbWords.length + 1
  wt_eq : d.regs wtAddr = I.limbWords.length + 1 + I.terminals.length
  deg_eq : d.regs degAddr = 4 + I.terminals.length +
    (I.capacities.flatMap (encodeNum I.limbWidth)).length +
    (I.weights.flatMap (encodeNum I.limbWidth)).length
  adj_eq : d.regs adjAddr = 4 + I.terminals.length +
    (I.capacities.flatMap (encodeNum I.limbWidth)).length +
    (I.weights.flatMap (encodeNum I.limbWidth)).length + I.n
  degSrc_eq : d.regs (bank8 BuildOffsets.degSrc) = d.regs degAddr
  bn_eq : d.regs (bank8 BuildOffsets.n) = I.n
  bfr_eq : d.regs (bank8 BuildOffsets.fr) = I.limbWords.length + 1 + I.terminals.length + I.n
  caps : ∀ i (hi : i < I.capacities.length),
    HoldsNum d.mem (d.mem (I.limbWords.length + 1 + i)) I.limbWidth I.capacities[i]
  caps_below : ∀ i (hi : i < I.capacities.length),
    d.mem (I.limbWords.length + 1 + i) + 2 + numDigits I.limbWidth I.capacities[i] ≤
      I.limbWords.length + 1
  weights : ∀ v (hv : v < I.weights.length),
    HoldsNum d.mem (d.mem (I.limbWords.length + 1 + I.terminals.length + v)) I.limbWidth
      I.weights[v]
  weights_below : ∀ v (hv : v < I.weights.length),
    d.mem (I.limbWords.length + 1 + I.terminals.length + v) + 2 +
      numDigits I.limbWidth I.weights[v] ≤ I.limbWords.length + 1
  frame : MemUnchangedOutside (Data.init I.limbWords : Data 20).mem d.mem
    (I.limbWords.length + 1) (I.limbWords.length + 1 + I.terminals.length + I.n)

private theorem capsPhase_exec {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (2 * I.limbWords.length + 2)) :
    ∃ d1, ExecWithin w capsPhase (Data.init I.limbWords) d1 (9 * I.terminals.length + 20) ∧
      AfterCaps I d1 := by
  have hbl := limbWordsBlocks_init (r := 20) I
  have hlen := WeightedInstance.limbWords_length_eq I
  have hge := WeightedInstance.limbWords_length_ge hI
  have hcl : I.capacities.length = I.terminals.length := hI.data.capacities_length
  have hw1 := one_le_w_of_fits hfit
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf2 : Fits w 2 := hfit.of_le (by omega)
  have hf3 : Fits w 3 := hfit.of_le (by omega)
  have hf4 : Fits w 4 := hfit.of_le (by omega)
  have hf_n1 : Fits w (I.limbWords.length + 1) := hfit.of_le (by omega)
  have hf_4k : Fits w (4 + I.terminals.length) := hfit.of_le (by omega)
  have hf_cap : Fits w (I.limbWords.length + 1 + I.capacities.length) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold capsPhase
  wram_exec [hbl.len_eq, hbl.ell_eq, hbl.n_eq, hbl.k_eq, hf1, hf2, hf3, hf4, hf_n1, hf_4k]
  wram_call (IndexInts.exec_num (ℓ := I.limbWidth) (xs := I.capacities)) renamed bank8_injective
    [hw1, hbl.caps, hcl, hf_cap] with d ⟨hc, hrf⟩
  have hn : d.regs n = I.n := (hrf n (bank8_ne_low (by decide))).trans (by wram_simp)
  have hell : d.regs ell = I.limbWidth := (hrf ell (bank8_ne_low (by decide))).trans (by wram_simp)
  have hk : d.regs k = I.terminals.length := (hrf k (bank8_ne_low (by decide))).trans (by wram_simp)
  have htm : d.regs termAddr = 4 := (hrf termAddr (bank8_ne_low (by decide))).trans (by wram_simp)
  have hout : d.regs (bank8 IndexInts.outArr) = I.limbWords.length + 1 := by
    have h := hc.outArr_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hcur : d.regs (bank8 IndexInts.cur) =
      4 + I.terminals.length + (I.capacities.flatMap (encodeNum I.limbWidth)).length := by
    have h := hc.cur_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hfr : d.regs (bank8 IndexInts.fr) = I.limbWords.length + 1 + I.terminals.length := by
    have h := hc.fr_eq; simp only [Data.comap_regs] at h; wram_simp at h; omega
  wram_exec [hn, hout]
  refine ⟨by wram_simp [hell], by wram_simp [hn], by wram_simp [hk], by wram_simp [htm],
    by wram_simp [hout], by wram_simp [hcur], by wram_simp, by wram_simp [hfr], ?_, ?_, ?_⟩
  · intro i hi
    have h := hc.holds_entry i hi; simp only [Data.comap_mem, Data.comap_regs] at h
    wram_simp at h ⊢; exact h
  · intro i hi
    have h := hc.entry_end_le i hi; simp only [Data.comap_mem, Data.comap_regs] at h
    wram_simp at h ⊢; omega
  · have h := hc.frame; simp only [Data.comap_mem, Data.comap_regs] at h
    wram_simp at h ⊢; simpa only [hcl] using h

/-- Assemble `AfterWeights` from `AfterCaps` and the `IndexInts` postcondition on weights. -/
private theorem afterWeights_of_index {I : WeightedInstance} (hI : I.IsValid) {d1 d : Data 20}
    (h1 : AfterCaps I d1) (hwt : IndexInts.NumSpec (d1.comap bank8) (d.comap bank8)
      I.limbWidth I.weights)
    (hkeep : ∀ r : Fin 20, r.1 < 11 → d.regs r = d1.regs r)
    (hframe2 : MemUnchangedOutside d1.mem d.mem (I.limbWords.length + 1 + I.terminals.length)
      (I.limbWords.length + 1 + I.terminals.length + I.n))
    {y : Data 20} (hymem : y.mem = d.mem)
    (hreg : y.regs ell = d.regs ell ∧ y.regs n = d.regs n ∧ y.regs k = d.regs k ∧
      y.regs termAddr = d.regs termAddr ∧ y.regs capAddr = d.regs capAddr ∧
      y.regs wtAddr = I.limbWords.length + 1 + I.terminals.length ∧
      y.regs degAddr = 4 + I.terminals.length +
        (I.capacities.flatMap (encodeNum I.limbWidth)).length +
        (I.weights.flatMap (encodeNum I.limbWidth)).length ∧
      y.regs adjAddr = 4 + I.terminals.length +
        (I.capacities.flatMap (encodeNum I.limbWidth)).length +
        (I.weights.flatMap (encodeNum I.limbWidth)).length + I.n ∧
      y.regs (bank8 BuildOffsets.degSrc) = y.regs degAddr ∧
      y.regs (bank8 BuildOffsets.n) = I.n ∧
      y.regs (bank8 BuildOffsets.fr) = I.limbWords.length + 1 + I.terminals.length + I.n) :
    AfterWeights I y := by
  have hcl : I.capacities.length = I.terminals.length := hI.data.capacities_length
  have hlen := WeightedInstance.limbWords_length_eq I
  obtain ⟨hell, hn, hk, hterm, hcap, hwtA, hdeg, hadj, hbdeg, hbn, hbfr⟩ := hreg
  refine ⟨hell.trans ((hkeep ell (by decide)).trans h1.ell_eq),
    hn.trans ((hkeep n (by decide)).trans h1.n_eq),
    hk.trans ((hkeep k (by decide)).trans h1.k_eq),
    hterm.trans ((hkeep termAddr (by decide)).trans h1.term_eq),
    hcap.trans ((hkeep capAddr (by decide)).trans h1.cap_eq),
    hwtA, hdeg, hadj, hbdeg, hbn, hbfr, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hymem, hframe2.eq_of_lt (by omega : I.limbWords.length + 1 + i < _)]
    exact (h1.caps i hi).of_memUnchangedOutside_left hframe2
      (le_trans (h1.caps_below i hi) (by omega))
  · intro i hi
    rw [hymem, hframe2.eq_of_lt (by omega : I.limbWords.length + 1 + i < _)]
    exact h1.caps_below i hi
  · intro v hv
    have h := hwt.holds_entry v hv
    simp only [Data.comap_mem, Data.comap_regs, h1.fr_eq] at h; rw [hymem]; exact h
  · intro v hv
    have h := hwt.entry_end_le v hv
    simp only [Data.comap_mem, Data.comap_regs, h1.fr_eq, h1.cur_eq] at h; rw [hymem]; omega
  · rw [hymem]; exact h1.frame.trans_adj hframe2 (by omega) (by omega)

private theorem weightsPhase_exec {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (2 * I.limbWords.length + 2)) {d1 : Data 20} (h1 : AfterCaps I d1) :
    ∃ d2, ExecWithin w weightsPhase d1 d2 (9 * I.n + 12) ∧ AfterWeights I d2 := by
  have hbl := limbWordsBlocks_init (r := 20) I
  have hlen := WeightedInstance.limbWords_length_eq I
  have hge := WeightedInstance.limbWords_length_ge hI
  have hwl : I.weights.length = I.n := hI.weights_length
  have hw1 := one_le_w_of_fits hfit
  have hwt_blk : Block.HoldsList (d1.regs (bank8 IndexInts.cur))
      (I.weights.flatMap (encodeNum I.limbWidth)) d1.mem := by
    rw [h1.cur_eq]; exact holdsList_of_memUnchangedOutside_left hbl.weights h1.frame (by omega)
  have hf_wt : Fits w (I.limbWords.length + 1 + I.terminals.length + I.weights.length) :=
    hfit.of_le (by omega)
  have hf_adj : Fits w (4 + I.terminals.length +
      (I.capacities.flatMap (encodeNum I.limbWidth)).length +
      (I.weights.flatMap (encodeNum I.limbWidth)).length + I.n) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold weightsPhase
  wram_call (IndexInts.exec_num (ℓ := I.limbWidth) (xs := I.weights)) renamed bank8_injective
    [hw1, hwt_blk, h1.cnt_eq, h1.cur_eq, h1.fr_eq, hwl, hf_wt] with d ⟨hwt, hrf⟩
  have hkeep : ∀ r : Fin 20, r.1 < 11 → d.regs r = d1.regs r := fun r hr =>
    hrf r (bank8_ne_low (by omega))
  have hout : d.regs (bank8 IndexInts.outArr) = I.limbWords.length + 1 + I.terminals.length := by
    have h := hwt.outArr_eq; simp only [Data.comap_regs, h1.fr_eq] at h; exact h
  have hcur : d.regs (bank8 IndexInts.cur) = 4 + I.terminals.length +
      (I.capacities.flatMap (encodeNum I.limbWidth)).length +
      (I.weights.flatMap (encodeNum I.limbWidth)).length := by
    have h := hwt.cur_eq; simp only [Data.comap_regs, h1.cur_eq] at h; exact h
  have hfr : d.regs (bank8 IndexInts.fr) = I.limbWords.length + 1 + I.terminals.length + I.n := by
    have h := hwt.fr_eq; simp only [Data.comap_regs, h1.fr_eq, hwl] at h; exact h
  have hframe2 : MemUnchangedOutside d1.mem d.mem (I.limbWords.length + 1 + I.terminals.length)
      (I.limbWords.length + 1 + I.terminals.length + I.n) := by
    have h := hwt.frame; simp only [Data.comap_mem, Data.comap_regs, h1.fr_eq, hwl] at h; exact h
  wram_exec [hout, hcur, hfr, hkeep n (by decide), h1.n_eq, hf_adj]
  exact afterWeights_of_index hI h1 hwt hkeep hframe2 (by wram_simp)
    ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hout],
      by wram_simp [hcur], by wram_simp [hcur, hkeep n (by decide), h1.n_eq], by wram_simp [hcur],
      by wram_simp [hkeep n (by decide), h1.n_eq], by wram_simp [hfr]⟩

/-- Capacities and weights indexed in `AfterWeights` remain valid after writing the offset array.
-/
private theorem caps_weights_after_offsets {I : WeightedInstance} (hI : I.IsValid) {d2 d : Data 20}
    (h2 : AfterWeights I d2)
    (hframe3 : MemUnchangedOutside d2.mem d.mem
      (I.limbWords.length + 1 + I.terminals.length + I.n)
      (I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1))) :
    (∀ i (hi : i < I.capacities.length),
      HoldsNum d.mem (d.mem (I.limbWords.length + 1 + i)) I.limbWidth I.capacities[i]) ∧
    (∀ i (hi : i < I.capacities.length),
      d.mem (I.limbWords.length + 1 + i) + 2 + numDigits I.limbWidth I.capacities[i] ≤
        I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1)) ∧
    (∀ v (hv : v < I.weights.length),
      HoldsNum d.mem (d.mem (I.limbWords.length + 1 + I.terminals.length + v))
        I.limbWidth I.weights[v]) ∧
    (∀ v (hv : v < I.weights.length),
      d.mem (I.limbWords.length + 1 + I.terminals.length + v) + 2 +
        numDigits I.limbWidth I.weights[v] ≤
        I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1)) := by
  have hcl : I.capacities.length = I.terminals.length := hI.data.capacities_length
  have hwl : I.weights.length = I.n := hI.weights_length
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hframe3.eq_of_lt (a := I.limbWords.length + 1 + i) (by omega)]
    exact (h2.caps i hi).of_memUnchangedOutside_left hframe3
      (le_trans (h2.caps_below i hi) (by omega))
  · rw [hframe3.eq_of_lt (a := I.limbWords.length + 1 + i) (by omega)]
    have := h2.caps_below i hi; omega
  · rw [hframe3.eq_of_lt (a := I.limbWords.length + 1 + I.terminals.length + v) (by omega)]
    exact (h2.weights v hv).of_memUnchangedOutside_left hframe3
      (le_trans (h2.weights_below v hv) (by omega))
  · rw [hframe3.eq_of_lt (a := I.limbWords.length + 1 + I.terminals.length + v) (by omega)]
    have := h2.weights_below v hv; omega

/-- Assemble `ParseWeighted.Spec` after `BuildOffsets` and the final register copies. -/
private theorem spec_of_buildOffsets {I : WeightedInstance} (hI : I.IsValid) {d2 d y : Data 20}
    (h2 : AfterWeights I d2)
    (hkeep : ∀ r : Fin 20, r.1 < 11 → d.regs r = d2.regs r)
    (hframe3 : MemUnchangedOutside d2.mem d.mem
      (I.limbWords.length + 1 + I.terminals.length + I.n)
      (I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1)))
    (hoffs : ∀ u, u ≤ I.n →
      d.mem (I.limbWords.length + 1 + I.terminals.length + I.n + u) = fwdOffset I.adj u)
    (hmem : y.mem = d.mem)
    (hy_reg : y.regs ell = d.regs ell ∧ y.regs n = d.regs n ∧ y.regs k = d.regs k ∧
      y.regs m = I.m ∧ y.regs termAddr = d.regs termAddr ∧
      y.regs capAddr = d.regs capAddr ∧ y.regs wtAddr = d.regs wtAddr ∧
      y.regs degAddr = d.regs degAddr ∧
      y.regs offAddr = I.limbWords.length + 1 + I.terminals.length + I.n ∧
      y.regs adjAddr = d.regs adjAddr ∧
      y.regs fr = I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1)) :
    Spec I y := by
  have hbl := limbWordsBlocks_init (r := 20) I
  have hlen := WeightedInstance.limbWords_length_eq I
  have hcl : I.capacities.length = I.terminals.length := hI.data.capacities_length
  have hwl : I.weights.length = I.n := hI.weights_length
  have hframe_all := h2.frame.trans_adj hframe3 (by omega) (by omega)
  have hadjs : Block.HoldsList (d2.regs adjAddr) I.adj.flatten d.mem := by
    rw [h2.adj_eq]
    exact holdsList_of_memUnchangedOutside_left hbl.adjs hframe_all
      (by rw [length_flatten_eq_edgeCount]; exact Nat.le_of_eq (by
        simp only [WeightedInstance.m, edgeCount] at hlen ⊢; omega))
  obtain ⟨hcaps, hcaps_b, hwts, hwts_b⟩ := caps_weights_after_offsets hI h2 hframe3
  obtain ⟨hell, hn, hk, hm, hterm, hcap, hwt, hdeg, hoff, hadj, hfr⟩ := hy_reg
  have hcap_eq : y.regs capAddr = I.limbWords.length + 1 :=
    hcap.trans ((hkeep capAddr (by decide)).trans h2.cap_eq)
  have hwt_eq : y.regs wtAddr = I.limbWords.length + 1 + I.terminals.length :=
    hwt.trans ((hkeep wtAddr (by decide)).trans h2.wt_eq)
  have hterm_eq : y.regs termAddr = 4 :=
    hterm.trans ((hkeep termAddr (by decide)).trans h2.term_eq)
  have hdeg_eq : y.regs degAddr = d2.regs degAddr := hdeg.trans (hkeep degAddr (by decide))
  have hadj_eq : y.regs adjAddr = d2.regs adjAddr := hadj.trans (hkeep adjAddr (by decide))
  refine ⟨⟨hell.trans ((hkeep ell (by decide)).trans h2.ell_eq),
    hn.trans ((hkeep n (by decide)).trans h2.n_eq),
    hk.trans ((hkeep k (by decide)).trans h2.k_eq), hm,
    by rw [hmem, hterm_eq]
       exact holdsList_of_memUnchangedOutside_left hbl.terms hframe_all (by omega),
    fun i hi => by rw [hmem, hcap_eq]; exact hcaps i hi,
    fun i hi => by rw [hmem, hcap_eq, hfr]; exact hcaps_b i hi,
    fun v hv => by rw [hmem, hwt_eq]; exact hwts v hv,
    fun v hv => by rw [hmem, hwt_eq, hfr]; exact hwts_b v hv,
    by rw [hmem, hdeg_eq, h2.deg_eq]
       exact holdsList_of_memUnchangedOutside_left hbl.degs hframe_all
         (by simp only [List.length_map]; dsimp only [WeightedInstance.n] at hlen; omega),
    fun u hu => by rw [hmem, hoff]; exact hoffs u hu,
    by rw [hmem, hadj_eq]; exact hadjs,
    fun u j hu hj => by rw [hmem, hadj_eq, hoff]; exact adj_at_of_blocks hoffs hadjs hu hj,
    by rw [hterm_eq, hfr]; omega, by rw [hcap_eq, hfr]; omega, by rw [hwt_eq, hfr]; omega,
    by rw [hdeg_eq, h2.deg_eq, hfr]; omega, by rw [hoff, hfr],
    by rw [hadj_eq, h2.adj_eq, hfr]; omega⟩,
    hfr, by
      rw [hmem, hfr]
      exact (zeroAbove_init I.limbWords).of_frontier_step hframe_all (by omega)⟩

private theorem offsetsPhase_exec {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (2 * I.limbWords.length + 2)) {d2 : Data 20} (h2 : AfterWeights I d2) :
    ∃ y, ExecWithin w offsetsPhase d2 y (8 * I.n + 11) ∧ Spec I y := by
  have hbl := limbWordsBlocks_init (r := 20) I
  have hlen := WeightedInstance.limbWords_length_eq I
  have hge := WeightedInstance.limbWords_length_ge hI
  have hdeg_blk : Block.HoldsList (d2.regs (bank8 BuildOffsets.degSrc))
      (I.adj.map List.length) d2.mem := by
    rw [h2.degSrc_eq, h2.deg_eq]
    exact holdsList_of_memUnchangedOutside_left hbl.degs h2.frame
      (by simp only [List.length_map]; dsimp only [WeightedInstance.n] at hlen; omega)
  have hf_off : Fits w (I.limbWords.length + 1 + I.terminals.length + I.n + I.n + 1) :=
    hfit.of_le (by omega)
  have hf_m : Fits w (edgeCount I.adj) :=
    hfit.of_le (by simp only [WeightedInstance.m, edgeCount] at hge ⊢; omega)
  have hdisj_deg : d2.regs (bank8 BuildOffsets.degSrc) + I.adj.length ≤
      d2.regs (bank8 BuildOffsets.fr) := by
    rw [h2.degSrc_eq, h2.deg_eq, h2.bfr_eq]; dsimp only [WeightedInstance.n] at hlen; omega
  refine WP.exists_execWithin ?_
  unfold offsetsPhase
  wram_call (BuildOffsets.exec (adj := I.adj)) renamed bank8_injective
    [hdeg_blk, h2.bn_eq, hdisj_deg, h2.degSrc_eq, h2.deg_eq, h2.bfr_eq, hf_off, hf_m]
    with d ⟨hoff, hrf⟩
  have hkeep : ∀ r : Fin 20, r.1 < 11 → d.regs r = d2.regs r := fun r hr =>
    hrf r (bank8_ne_low (by omega))
  have hoff_arr : d.regs (bank8 BuildOffsets.offArr) =
      I.limbWords.length + 1 + I.terminals.length + I.n := by
    have h := hoff.offArr_eq; simp only [Data.comap_regs, h2.bfr_eq] at h; exact h
  have hoff_m : d.regs (bank8 BuildOffsets.m) = I.m := hoff.m_eq
  have hoff_fr : d.regs (bank8 BuildOffsets.fr) =
      I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1) := by
    have h := hoff.fr_eq; simp only [Data.comap_regs, h2.bfr_eq] at h; omega
  have hframe3 : MemUnchangedOutside d2.mem d.mem
      (I.limbWords.length + 1 + I.terminals.length + I.n)
      (I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1)) := by
    have h := hoff.frame; simp only [Data.comap_mem, Data.comap_regs, h2.bfr_eq] at h
    simpa only [Nat.add_assoc] using h
  have hoffs : ∀ u, u ≤ I.n →
      d.mem (I.limbWords.length + 1 + I.terminals.length + I.n + u) = fwdOffset I.adj u := by
    intro u hu
    have h := hoff.offsets u hu
    simp only [Data.comap_mem, Data.comap_regs, h2.bfr_eq] at h
    exact h
  wram_exec [hoff_arr, hoff_m, hoff_fr]
  refine ⟨by dsimp only [WeightedInstance.n]; omega,
    spec_of_buildOffsets hI h2 hkeep hframe3 hoffs rfl
      ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hoff_m], by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hoff_arr], by wram_simp,
        by wram_simp [hoff_fr]⟩⟩

/-- `ParseWeighted.program` parses `Data.init I.limbWords` in
`9 * I.terminals.length + 17 * I.n + 43` instructions (`≤ 6 * I.limbWords.length + 43`). -/
theorem exec {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (2 * I.limbWords.length + 2)) :
    ∃ y, ExecWithin w program (Data.init I.limbWords) y
        (9 * I.terminals.length + 17 * I.n + 43) ∧ Spec I y := by
  obtain ⟨d1, hd1, h1⟩ := capsPhase_exec hI hfit
  obtain ⟨d2, hd2, h2⟩ := weightsPhase_exec hI hfit h1
  obtain ⟨y, hy, hs⟩ := offsetsPhase_exec hI hfit h2
  exact ⟨y, (hd1.seq (hd2.seq hy)).mono (by omega), hs⟩

/-- Linear-in-`N` time bound corollary for `ParseWeighted.program`. -/
theorem exec_linear {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (2 * I.limbWords.length + 2)) :
    ∃ y, ExecWithin w program (Data.init I.limbWords) y (6 * I.limbWords.length + 43) ∧
      Spec I y := by
  have hge := WeightedInstance.limbWords_length_ge hI
  obtain ⟨y, hy, hs⟩ := exec hI hfit
  exact ⟨y, hy.mono (by omega), hs⟩

end ParseWeighted

/-! ## `ParseWeightedWithGraph`: parse `WeightedInstance.limbWords` and build `HoldsGraph` -/

namespace ParseWeightedWithGraph

/-- Output: limb width `ℓ = I.limbWidth`. -/
abbrev ell : Fin 26 := 0
/-- Output: vertex count `n = I.n`. -/
abbrev n : Fin 26 := 1
/-- Output: terminal count `k = I.terminals.length`. -/
abbrev k : Fin 26 := 2
/-- Output: edge count `m = I.m`. -/
abbrev m : Fin 26 := 3
/-- Output: base address of `I.terminals` (`4`). -/
abbrev termAddr : Fin 26 := 4
/-- Output: base address of the capacity address array. -/
abbrev capAddr : Fin 26 := 5
/-- Output: base address of the weight address array. -/
abbrev wtAddr : Fin 26 := 6
/-- Output: base address of the out-degree array. -/
abbrev degAddr : Fin 26 := 7
/-- Output: base address of the CSR offsets array. -/
abbrev offAddr : Fin 26 := 8
/-- Output: base address of the flattened out-neighbour list. -/
abbrev adjAddr : Fin 26 := 9
/-- Output: new frontier address. -/
abbrev fr : Fin 26 := 10
/-- Output: base address `g` of `HoldsGraph`. -/
abbrev graphAddr : Fin 26 := 11

/-- Embed `ParseWeighted`'s `Fin 20` registers into `Fin 26`, preserving `0..10` and placing
scratch registers in `12..20`. -/
@[expose] def pwMap (i : Fin 20) : Fin 26 :=
  if h : i.1 < 11 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

/-- `pwMap` is injective. -/
theorem pwMap_injective : Function.Injective pwMap := by
  intro a b h
  unfold pwMap at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

/-- Injective 14-register bank (`12..25`) for `BuildGraph`. -/
@[expose] def bgMap (i : Fin 14) : Fin 26 := ⟨12 + i.1, by omega⟩

/-- `bgMap` is injective. -/
theorem bgMap_injective : Function.Injective bgMap := fun a b h =>
  Fin.ext (by simp only [bgMap, Fin.mk.injEq] at h; omega)

/-- Parse `Data.init I.limbWords` and build `HoldsGraph` at the frontier. -/
@[expose] def program : Code .standard 26 := ram[
  ⟪ParseWeighted.program.rename pwMap⟫;
  ⟪.op (.copy (bgMap BuildGraph.n) n)⟫;
  ⟪.op (.copy (bgMap BuildGraph.k) k)⟫;
  ⟪.op (.copy (bgMap BuildGraph.termSrc) termAddr)⟫;
  ⟪.op (.copy (bgMap BuildGraph.degSrc) degAddr)⟫;
  ⟪.op (.copy (bgMap BuildGraph.tgtSrc) adjAddr)⟫;
  ⟪.op (.copy (bgMap BuildGraph.fr) fr)⟫;
  ⟪BuildGraph.program.rename bgMap⟫;
  ⟪.op (.copy graphAddr (bgMap BuildGraph.g))⟫;
  ⟪.op (.copy fr (bgMap BuildGraph.fr))⟫ ]

/-- `ParseWeightedWithGraph.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ParseWeightedWithGraph.program` on `Data.init I.limbWords`. -/
structure Spec (I : WeightedInstance) (y : Data 26) : Prop where
  /-- All parsed arrays and held numbers match `I` below `y.regs fr`. -/
  parsed : ParsedWeighted I y.mem (y.regs ell) (y.regs n) (y.regs k) (y.regs m)
    (y.regs termAddr) (y.regs capAddr) (y.regs wtAddr) (y.regs degAddr) (y.regs offAddr)
    (y.regs adjAddr) (y.regs fr)
  /-- The contiguous CSR graph layout `HoldsGraph` at `y.regs graphAddr`. -/
  graph : HoldsGraph y.mem (y.regs graphAddr) I.adj I.terminals
  /-- Graph occupies `[graphAddr, fr)`. -/
  graph_end : y.regs graphAddr + graphSize I.n I.terminals.length I.m = y.regs fr
  /-- Frontier is at most `3 * I.limbWords.length + 6`. -/
  fr_le : y.regs fr ≤ 3 * I.limbWords.length + 6
  /-- Every cell at or above the new frontier holds `0`. -/
  zeroAbove : ZeroAbove y.mem (y.regs fr)

/-- Registers `< 11` are disjoint from the `BuildGraph` register bank `bgMap`. -/
private theorem bgMap_ne_low {r : Fin 26} (hr : r.1 < 11) (j : Fin 14) : r ≠ bgMap j := by
  intro h; have := congrArg Fin.val h; simp only [bgMap] at this; omega

/-- `ParseWeightedWithGraph.program` parses `Data.init I.limbWords` and builds `HoldsGraph` in
`18 * I.terminals.length + 25 * I.n + 7 * I.m + 76` instructions (`≤ 9 * N + 76`). -/
theorem exec {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (3 * I.limbWords.length + 6)) :
    ∃ y, ExecWithin w program (Data.init I.limbWords) y
        (18 * I.terminals.length + 25 * I.n + 7 * I.m + 76) ∧ Spec I y := by
  have hfr_bound := WeightedInstance.parsedWithGraph_fr_le hI
  have hcomap : (Data.init I.limbWords : Data 26).comap pwMap = Data.init I.limbWords :=
    Data.ext rfl rfl
  have hf_pw : Fits w (2 * I.limbWords.length + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_call (ParseWeighted.exec (I := I)) renamed pwMap_injective
    [hI, hcomap, hf_pw] with d1 ⟨hpw, _⟩
  have hpw_fr : d1.regs fr = I.limbWords.length + 1 + I.terminals.length + I.n + (I.n + 1) :=
    hpw.fr_eq
  have hf_bg : Fits w (d1.regs fr + graphSize I.n I.terminals.length (edgeCount I.adj)) := by
    rw [hpw_fr]; exact hfit.of_le hfr_bound
  wram_exec
  wram_call (BuildGraph.exec (adj := I.adj) (ts := I.terminals)) renamed bgMap_injective
    [hpw.parsed.n_eq, hpw.parsed.k_eq, hpw.parsed.terms, hpw.parsed.degs, hpw.parsed.adjs,
      hI.data.terminals_lt, hpw.parsed.term_end_le, hpw.parsed.deg_end_le, hpw.parsed.adj_end_le,
      hpw.zeroAbove, hf_bg] with d2 ⟨hbg, hrf2⟩
  have hkeep : ∀ r : Fin 26, r.1 < 11 → d2.regs r = d1.regs r := fun r hr => by
    rw [hrf2 r (fun j h => bgMap_ne_low hr j h.symm)]
    wram_simp [bgMap_ne_low hr BuildGraph.fr, bgMap_ne_low hr BuildGraph.tgtSrc,
      bgMap_ne_low hr BuildGraph.degSrc, bgMap_ne_low hr BuildGraph.termSrc,
      bgMap_ne_low hr BuildGraph.k, bgMap_ne_low hr BuildGraph.n]
  have hbg_g : d2.regs (bgMap BuildGraph.g) = d1.regs fr := by
    have h := hbg.g_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hbg_fr : d2.regs (bgMap BuildGraph.fr) =
      d1.regs fr + graphSize I.n I.terminals.length (edgeCount I.adj) := by
    have h := hbg.fr_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hbg_frame : MemUnchangedOutside d1.mem d2.mem (d1.regs fr)
      (d1.regs fr + graphSize I.n I.terminals.length (edgeCount I.adj)) := by
    have h := hbg.frame; simp only [Data.comap_mem, Data.comap_regs] at h; wram_simp at h; exact h
  wram_exec [hbg_g, hbg_fr]
  refine ⟨by dsimp only [WeightedInstance.n, WeightedInstance.m, edgeCount]; omega,
    ⟨?_, by
        wram_simp [hbg_g]; have h := hbg.holds
        simp only [Data.comap_mem, Data.comap_regs] at h; wram_simp at h; exact h,
      by wram_simp [hbg_g, hbg_fr]; rfl,
      by wram_simp [hbg_fr, hpw_fr]; exact hfr_bound,
      by
        wram_simp [hbg_fr]; have h := hbg.zeroAbove
        simp only [Data.comap_mem, Data.comap_regs] at h; wram_simp at h; exact h⟩⟩
  wram_simp [hkeep ell (by decide), hkeep n (by decide), hkeep k (by decide),
    hkeep m (by decide), hkeep termAddr (by decide), hkeep capAddr (by decide),
    hkeep wtAddr (by decide), hkeep degAddr (by decide), hkeep offAddr (by decide),
    hkeep adjAddr (by decide), hbg_fr]
  exact hpw.parsed.frame hbg_frame le_rfl (by
    have hfr_eq : (d1.comap pwMap).regs ParseWeighted.fr = d1.regs fr := rfl
    rw [hfr_eq]; omega)

/-- Linear-in-`N` time bound corollary for `ParseWeightedWithGraph.program`. -/
theorem exec_linear {w : ℕ} {I : WeightedInstance} (hI : I.IsValid)
    (hfit : Fits w (3 * I.limbWords.length + 6)) :
    ∃ y, ExecWithin w program (Data.init I.limbWords) y (9 * I.limbWords.length + 76) ∧
      Spec I y := by
  have hge := WeightedInstance.limbWords_length_ge hI
  obtain ⟨y, hy, hs⟩ := exec hI hfit
  exact ⟨y, hy.mono (by omega), hs⟩

end ParseWeightedWithGraph

end Papers.arxiv_2608_30945.RAM.IO
