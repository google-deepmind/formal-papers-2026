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
public import Papers.arxiv_2608_30945.RAM.IO.InputWeighted

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Parsing word-RAM inputs for Propositions 3.6 and 5.9

This file re-exports `InputDefs` and `InputWeighted` (`ParseWeighted`, `ParseWeightedWithGraph`)
and provides `ParseSplitCost` and `ParseSplitCostWithGraph`, which parse `Data.init x.words`
(the input of Proposition 3.6) in `O(N)` instructions (`N = x.words.length`) by skipping multiword
capacities, weights, and costs in `O(1)` each, and optionally build the CSR graph layout
`HoldsGraph` of `(x.adj, x.terminals)` via `BuildGraph`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.IO

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## `ParseSplitCost`: parsing `SplitCostInput.words` in `O(N)` -/

namespace ParseSplitCost

/-- Output: limb width `ℓ = x.limbWidth`. -/
abbrev ell : Fin 21 := 0
/-- Output: vertex count `n = x.n`. -/
abbrev n : Fin 21 := 1
/-- Output: terminal count `k = x.terminals.length`. -/
abbrev k : Fin 21 := 2
/-- Output: edge count `m = x.weighted.m`. -/
abbrev m : Fin 21 := 3
/-- Output: base address of `x.terminals` (`4`). -/
abbrev termAddr : Fin 21 := 4
/-- Output: base address of the capacity address array (`k` words). -/
abbrev capAddr : Fin 21 := 5
/-- Output: base address of the weight address array (`n` words). -/
abbrev wtAddr : Fin 21 := 6
/-- Output: base address of the cost address array (`n * k` words). -/
abbrev costAddr : Fin 21 := 7
/-- Output: base address of the out-degree array (`n` words). -/
abbrev degAddr : Fin 21 := 8
/-- Output: base address of the CSR offsets array (`n + 1` words). -/
abbrev offAddr : Fin 21 := 9
/-- Output: base address of the flattened out-neighbour list (`m` words). -/
abbrev adjAddr : Fin 21 := 10
/-- Output: new frontier address. -/
abbrev fr : Fin 21 := 11
/-- Scratch register. -/
abbrev tmp : Fin 21 := 12

/-- Injective 8-register scratch bank (`13..20`) for `IndexInts` and `BuildOffsets`. -/
@[expose] def bank8 (i : Fin 8) : Fin 21 := ⟨13 + i.1, by omega⟩

/-- `bank8` is injective. -/
theorem bank8_injective : Function.Injective bank8 := fun a b h =>
  Fin.ext (by simp only [bank8, Fin.mk.injEq] at h; omega)

/-- Phase 1: read header words and index the `k` capacities. -/
@[expose] def capsPhase : Code .standard 21 := ram[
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

/-- Phase 2: index the `n` weights and prepare the `n * k` cost count. -/
@[expose] def weightsPhase : Code .standard 21 := ram[
  ⟪IndexInts.program.rename bank8⟫;
  ⟪.op (.copy wtAddr (bank8 IndexInts.outArr))⟫;
  tmp ← n * k;
  ⟪.op (.copy (bank8 IndexInts.cnt) tmp)⟫ ]

/-- Phase 3: index the `n * k` costs and prepare the `BuildOffsets` call. -/
@[expose] def costsPhase : Code .standard 21 := ram[
  ⟪IndexInts.program.rename bank8⟫;
  ⟪.op (.copy costAddr (bank8 IndexInts.outArr))⟫;
  ⟪.op (.copy degAddr (bank8 IndexInts.cur))⟫;
  adjAddr ← degAddr + n;
  ⟪.op (.copy fr (bank8 IndexInts.fr))⟫;
  ⟪.op (.copy (bank8 BuildOffsets.degSrc) degAddr)⟫;
  ⟪.op (.copy (bank8 BuildOffsets.n) n)⟫;
  ⟪.op (.copy (bank8 BuildOffsets.fr) fr)⟫ ]

/-- Phase 4: compute CSR offsets and total edge count `m`. -/
@[expose] def offsetsPhase : Code .standard 21 := ram[
  ⟪BuildOffsets.program.rename bank8⟫;
  ⟪.op (.copy offAddr (bank8 BuildOffsets.offArr))⟫;
  ⟪.op (.copy m (bank8 BuildOffsets.m))⟫;
  ⟪.op (.copy fr (bank8 BuildOffsets.fr))⟫ ]

/-- Complete routine parsing `Data.init x.words`. -/
@[expose] def program : Code .standard 21 := ram[
  ⟪capsPhase⟫;
  ⟪weightsPhase⟫;
  ⟪costsPhase⟫;
  ⟪offsetsPhase⟫ ]

/-- `ParseSplitCost.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ParseSplitCost.program` on `Data.init x.words`. -/
structure Spec (x : SplitCostInput) (y : Data 21) : Prop where
  /-- Parsed arrays and counts match `x` below `y.regs fr`. -/
  parsed : ParsedSplitCost x y.mem (y.regs ell) (y.regs n) (y.regs k) (y.regs m)
    (y.regs termAddr) (y.regs capAddr) (y.regs wtAddr) (y.regs costAddr) (y.regs degAddr)
    (y.regs offAddr) (y.regs adjAddr) (y.regs fr)
  /-- Exact final frontier address. -/
  fr_eq : y.regs fr =
    x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + (x.n + 1)
  /-- Every cell at or above the new frontier holds `0`. -/
  zeroAbove : ZeroAbove y.mem (y.regs fr)

private theorem bank8_ne_low {r : Fin 21} (hr : r.1 < 13) (j : Fin 8) : bank8 j ≠ r := by
  intro h; have := congrArg Fin.val h; simp only [bank8] at this; omega

private structure AfterCaps (x : SplitCostInput) (d : Data 21) : Prop where
  ell_eq : d.regs ell = x.limbWidth
  n_eq : d.regs n = x.n
  k_eq : d.regs k = x.terminals.length
  term_eq : d.regs termAddr = 4
  cap_eq : d.regs capAddr = x.words.length + 1
  cur_eq : d.regs (bank8 IndexInts.cur) =
    4 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length
  cnt_eq : d.regs (bank8 IndexInts.cnt) = x.n
  fr_eq : d.regs (bank8 IndexInts.fr) = x.words.length + 1 + x.terminals.length
  caps : ∀ i (hi : i < x.capacities.length),
    HoldsNum d.mem (d.mem (x.words.length + 1 + i)) x.limbWidth x.capacities[i]
  caps_below : ∀ i (hi : i < x.capacities.length),
    d.mem (x.words.length + 1 + i) + 2 + numDigits x.limbWidth x.capacities[i] ≤
      x.words.length + 1
  frame : MemUnchangedOutside (Data.init x.words : Data 21).mem d.mem
    (x.words.length + 1) (x.words.length + 1 + x.terminals.length)

private structure AfterWeights (x : SplitCostInput) (d : Data 21) : Prop where
  ell_eq : d.regs ell = x.limbWidth
  n_eq : d.regs n = x.n
  k_eq : d.regs k = x.terminals.length
  term_eq : d.regs termAddr = 4
  cap_eq : d.regs capAddr = x.words.length + 1
  wt_eq : d.regs wtAddr = x.words.length + 1 + x.terminals.length
  cur_eq : d.regs (bank8 IndexInts.cur) = 4 + x.terminals.length +
    (x.capacities.flatMap (encodeNum x.limbWidth)).length +
    (x.weights.flatMap (encodeNum x.limbWidth)).length
  cnt_eq : d.regs (bank8 IndexInts.cnt) = x.n * x.terminals.length
  fr_eq : d.regs (bank8 IndexInts.fr) = x.words.length + 1 + x.terminals.length + x.n
  caps : ∀ i (hi : i < x.capacities.length),
    HoldsNum d.mem (d.mem (x.words.length + 1 + i)) x.limbWidth x.capacities[i]
  caps_below : ∀ i (hi : i < x.capacities.length),
    d.mem (x.words.length + 1 + i) + 2 + numDigits x.limbWidth x.capacities[i] ≤
      x.words.length + 1
  weights : ∀ v (hv : v < x.weights.length),
    HoldsNum d.mem (d.mem (x.words.length + 1 + x.terminals.length + v)) x.limbWidth x.weights[v]
  weights_below : ∀ v (hv : v < x.weights.length),
    d.mem (x.words.length + 1 + x.terminals.length + v) + 2 + numDigits x.limbWidth x.weights[v] ≤
      x.words.length + 1
  frame : MemUnchangedOutside (Data.init x.words : Data 21).mem d.mem
    (x.words.length + 1) (x.words.length + 1 + x.terminals.length + x.n)

private structure AfterCosts (x : SplitCostInput) (d : Data 21) : Prop where
  ell_eq : d.regs ell = x.limbWidth
  n_eq : d.regs n = x.n
  k_eq : d.regs k = x.terminals.length
  term_eq : d.regs termAddr = 4
  cap_eq : d.regs capAddr = x.words.length + 1
  wt_eq : d.regs wtAddr = x.words.length + 1 + x.terminals.length
  cost_eq : d.regs costAddr = x.words.length + 1 + x.terminals.length + x.n
  deg_eq : d.regs degAddr = 4 + x.terminals.length +
    (x.capacities.flatMap (encodeNum x.limbWidth)).length +
    (x.weights.flatMap (encodeNum x.limbWidth)).length +
    (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length
  adj_eq : d.regs adjAddr = 4 + x.terminals.length +
    (x.capacities.flatMap (encodeNum x.limbWidth)).length +
    (x.weights.flatMap (encodeNum x.limbWidth)).length +
    (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length + x.n
  degSrc_eq : d.regs (bank8 BuildOffsets.degSrc) = d.regs degAddr
  bn_eq : d.regs (bank8 BuildOffsets.n) = x.n
  bfr_eq : d.regs (bank8 BuildOffsets.fr) =
    x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length
  caps : ∀ i (hi : i < x.capacities.length),
    HoldsNum d.mem (d.mem (x.words.length + 1 + i)) x.limbWidth x.capacities[i]
  caps_below : ∀ i (hi : i < x.capacities.length),
    d.mem (x.words.length + 1 + i) + 2 + numDigits x.limbWidth x.capacities[i] ≤
      x.words.length + 1
  weights : ∀ v (hv : v < x.weights.length),
    HoldsNum d.mem (d.mem (x.words.length + 1 + x.terminals.length + v)) x.limbWidth x.weights[v]
  weights_below : ∀ v (hv : v < x.weights.length),
    d.mem (x.words.length + 1 + x.terminals.length + v) + 2 + numDigits x.limbWidth x.weights[v] ≤
      x.words.length + 1
  costs : ∀ j (hj : j < x.costs.flatten.length),
    HoldsNum d.mem (d.mem (x.words.length + 1 + x.terminals.length + x.n + j)) x.limbWidth
      x.costs.flatten[j]
  costs_below : ∀ j (hj : j < x.costs.flatten.length),
    d.mem (x.words.length + 1 + x.terminals.length + x.n + j) + 2 +
      numDigits x.limbWidth x.costs.flatten[j] ≤ x.words.length + 1
  frame : MemUnchangedOutside (Data.init x.words : Data 21).mem d.mem
    (x.words.length + 1)
    (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length)

private theorem capsPhase_exec {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (2 * x.words.length + 2)) :
    ∃ d1, ExecWithin w capsPhase (Data.init x.words) d1 (9 * x.terminals.length + 20) ∧
      AfterCaps x d1 := by
  have hbl := splitWordsBlocks_init (r := 21) x
  have hlen := SplitCostInput.words_length_eq x
  have hge := SplitCostInput.words_length_ge hx
  have hcl : x.capacities.length = x.terminals.length := hx.isValid.data.capacities_length
  have hw1 := one_le_w_of_fits hfit
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf2 : Fits w 2 := hfit.of_le (by omega)
  have hf3 : Fits w 3 := hfit.of_le (by omega)
  have hf4 : Fits w 4 := hfit.of_le (by omega)
  have hf_n1 : Fits w (x.words.length + 1) := hfit.of_le (by omega)
  have hf_4k : Fits w (4 + x.terminals.length) := hfit.of_le (by omega)
  have hf_cap : Fits w (x.words.length + 1 + x.capacities.length) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold capsPhase
  wram_exec [hbl.len_eq, hbl.ell_eq, hbl.n_eq, hbl.k_eq, hf1, hf2, hf3, hf4, hf_n1, hf_4k]
  wram_call (IndexInts.exec_num (ℓ := x.limbWidth) (xs := x.capacities)) renamed bank8_injective
    [hw1, hbl.caps, hcl, hf_cap] with d ⟨hc, hrf⟩
  have hn : d.regs n = x.n := (hrf n (bank8_ne_low (by decide))).trans (by wram_simp)
  have hell : d.regs ell = x.limbWidth := (hrf ell (bank8_ne_low (by decide))).trans (by wram_simp)
  have hk : d.regs k = x.terminals.length := (hrf k (bank8_ne_low (by decide))).trans (by wram_simp)
  have htm : d.regs termAddr = 4 := (hrf termAddr (bank8_ne_low (by decide))).trans (by wram_simp)
  have hout : d.regs (bank8 IndexInts.outArr) = x.words.length + 1 := by
    have h := hc.outArr_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hcur : d.regs (bank8 IndexInts.cur) =
      4 + x.terminals.length + (x.capacities.flatMap (encodeNum x.limbWidth)).length := by
    have h := hc.cur_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hfr : d.regs (bank8 IndexInts.fr) = x.words.length + 1 + x.terminals.length := by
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

private theorem weightsPhase_exec {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (2 * x.words.length + 2)) {d1 : Data 21} (h1 : AfterCaps x d1) :
    ∃ d2, ExecWithin w weightsPhase d1 d2 (9 * x.n + 8) ∧ AfterWeights x d2 := by
  have hbl := splitWordsBlocks_init (r := 21) x
  have hlen := SplitCostInput.words_length_eq x
  have hge := SplitCostInput.words_length_ge hx
  have hcl : x.capacities.length = x.terminals.length := hx.isValid.data.capacities_length
  have hwl : x.weights.length = x.n := hx.isValid.weights_length
  have hw1 := one_le_w_of_fits hfit
  have hwt_blk : Block.HoldsList (d1.regs (bank8 IndexInts.cur))
      (x.weights.flatMap (encodeNum x.limbWidth)) d1.mem := by
    rw [h1.cur_eq]; exact holdsList_of_memUnchangedOutside_left hbl.weights h1.frame (by omega)
  have hf_wt : Fits w (x.words.length + 1 + x.terminals.length + x.weights.length) :=
    hfit.of_le (by omega)
  have hf_nk : Fits w (x.n * x.terminals.length) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold weightsPhase
  wram_call (IndexInts.exec_num (ℓ := x.limbWidth) (xs := x.weights)) renamed bank8_injective
    [hw1, hwt_blk, h1.cnt_eq, h1.cur_eq, h1.fr_eq, hwl, hf_wt] with d ⟨hwt, hrf⟩
  have hkeep : ∀ r : Fin 21, r.1 < 12 → d.regs r = d1.regs r := fun r hr =>
    hrf r (bank8_ne_low (by omega))
  have hout : d.regs (bank8 IndexInts.outArr) = x.words.length + 1 + x.terminals.length := by
    have h := hwt.outArr_eq; simp only [Data.comap_regs, h1.fr_eq] at h; exact h
  have hcur : d.regs (bank8 IndexInts.cur) = 4 + x.terminals.length +
      (x.capacities.flatMap (encodeNum x.limbWidth)).length +
      (x.weights.flatMap (encodeNum x.limbWidth)).length := by
    have h := hwt.cur_eq; simp only [Data.comap_regs, h1.cur_eq] at h; exact h
  have hfr : d.regs (bank8 IndexInts.fr) = x.words.length + 1 + x.terminals.length + x.n := by
    have h := hwt.fr_eq; simp only [Data.comap_regs, h1.fr_eq, hwl] at h; exact h
  have hframe2 : MemUnchangedOutside d1.mem d.mem (x.words.length + 1 + x.terminals.length)
      (x.words.length + 1 + x.terminals.length + x.n) := by
    have h := hwt.frame; simp only [Data.comap_mem, Data.comap_regs, h1.fr_eq, hwl] at h; exact h
  wram_exec [hout, hkeep n (by decide), h1.n_eq, hkeep k (by decide), h1.k_eq, hf_nk]
  refine ⟨by wram_simp [hkeep ell (by decide), h1.ell_eq],
    by wram_simp [hkeep n (by decide), h1.n_eq], by wram_simp [hkeep k (by decide), h1.k_eq],
    by wram_simp [hkeep termAddr (by decide), h1.term_eq],
    by wram_simp [hkeep capAddr (by decide), h1.cap_eq], by wram_simp [hout],
    by wram_simp [hcur], by wram_simp, by wram_simp [hfr], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    wram_simp [hframe2.eq_of_lt (a := x.words.length + 1 + i) (by omega)]
    exact (h1.caps i hi).of_memUnchangedOutside_left hframe2
      (le_trans (h1.caps_below i hi) (by omega))
  · intro i hi
    wram_simp [hframe2.eq_of_lt (a := x.words.length + 1 + i) (by omega)]
    exact h1.caps_below i hi
  · intro v hv
    have h := hwt.holds_entry v hv
    simp only [Data.comap_mem, Data.comap_regs, h1.fr_eq] at h; wram_simp; exact h
  · intro v hv
    have h := hwt.entry_end_le v hv
    simp only [Data.comap_mem, Data.comap_regs, h1.fr_eq, h1.cur_eq] at h; wram_simp; omega
  · wram_simp; exact h1.frame.trans_adj hframe2 (by omega) (by omega)

/-- Assemble `AfterCosts` from the postcondition of `IndexInts` in `costsPhase`. -/
private theorem afterCosts_of_index {x : SplitCostInput} (hx : x.IsValid) {d2 d y : Data 21}
    (h2 : AfterWeights x d2)
    (hct : IndexInts.NumSpec (d2.comap bank8) (d.comap bank8) x.limbWidth x.costs.flatten)
    (hkeep : ∀ r : Fin 21, r.1 < 12 → d.regs r = d2.regs r)
    (hframe3 : MemUnchangedOutside d2.mem d.mem (x.words.length + 1 + x.terminals.length + x.n)
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length))
    (hmem : y.mem = d.mem)
    (hy_reg : y.regs ell = d.regs ell ∧ y.regs n = d.regs n ∧ y.regs k = d.regs k ∧
      y.regs termAddr = d.regs termAddr ∧ y.regs capAddr = d.regs capAddr ∧
      y.regs wtAddr = d.regs wtAddr ∧
      y.regs costAddr = x.words.length + 1 + x.terminals.length + x.n ∧
      y.regs degAddr = 4 + x.terminals.length +
        (x.capacities.flatMap (encodeNum x.limbWidth)).length +
        (x.weights.flatMap (encodeNum x.limbWidth)).length +
        (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length ∧
      y.regs adjAddr = y.regs degAddr + x.n ∧
      y.regs (bank8 BuildOffsets.degSrc) = y.regs degAddr ∧
      y.regs (bank8 BuildOffsets.n) = x.n ∧
      y.regs (bank8 BuildOffsets.fr) =
        x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length) :
    AfterCosts x y := by
  have hcl : x.capacities.length = x.terminals.length := hx.isValid.data.capacities_length
  have hwl : x.weights.length = x.n := hx.isValid.weights_length
  have hlen := SplitCostInput.words_length_eq x
  obtain ⟨hell, hn, hk, hterm, hcap, hwt, hcost, hdeg, hadj, hdegSrc, hbn, hbfr⟩ := hy_reg
  refine ⟨hell.trans ((hkeep ell (by decide)).trans h2.ell_eq),
    hn.trans ((hkeep n (by decide)).trans h2.n_eq),
    hk.trans ((hkeep k (by decide)).trans h2.k_eq),
    hterm.trans ((hkeep termAddr (by decide)).trans h2.term_eq),
    hcap.trans ((hkeep capAddr (by decide)).trans h2.cap_eq),
    hwt.trans ((hkeep wtAddr (by decide)).trans h2.wt_eq),
    hcost, hdeg, by rw [hadj, hdeg], hdegSrc, hbn, hbfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hmem, hframe3.eq_of_lt (a := x.words.length + 1 + i) (by omega)]
    exact (h2.caps i hi).of_memUnchangedOutside_left hframe3
      (le_trans (h2.caps_below i hi) (by omega))
  · intro i hi
    rw [hmem, hframe3.eq_of_lt (a := x.words.length + 1 + i) (by omega)]
    exact h2.caps_below i hi
  · intro v hv
    rw [hmem, hframe3.eq_of_lt (a := x.words.length + 1 + x.terminals.length + v) (by omega)]
    exact (h2.weights v hv).of_memUnchangedOutside_left hframe3
      (le_trans (h2.weights_below v hv) (by omega))
  · intro v hv
    rw [hmem, hframe3.eq_of_lt (a := x.words.length + 1 + x.terminals.length + v) (by omega)]
    exact h2.weights_below v hv
  · intro j hj
    have h := hct.holds_entry j hj
    simp only [Data.comap_mem, Data.comap_regs, h2.fr_eq] at h
    rw [hmem]; exact h
  · intro j hj
    have h := hct.entry_end_le j hj
    simp only [Data.comap_mem, Data.comap_regs, h2.fr_eq, h2.cur_eq] at h
    rw [hmem]; omega
  · rw [hmem]; exact h2.frame.trans_adj hframe3 (by omega) (by omega)

private theorem costsPhase_exec {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (2 * x.words.length + 2)) {d2 : Data 21} (h2 : AfterWeights x d2) :
    ∃ d3, ExecWithin w costsPhase d2 d3 (9 * (x.n * x.terminals.length) + 12) ∧
      AfterCosts x d3 := by
  have hbl := splitWordsBlocks_init (r := 21) x
  have hlen := SplitCostInput.words_length_eq x
  have hge := SplitCostInput.words_length_ge hx
  have hctl : x.costs.flatten.length = x.n * x.terminals.length :=
    SplitCostInput.length_costs_flatten hx
  have hw1 := one_le_w_of_fits hfit
  have hct_blk : Block.HoldsList (d2.regs (bank8 IndexInts.cur))
      (x.costs.flatten.flatMap (encodeNum x.limbWidth)) d2.mem := by
    rw [h2.cur_eq]; exact holdsList_of_memUnchangedOutside_left hbl.costs h2.frame (by omega)
  have hf_ct : Fits w
      (x.words.length + 1 + x.terminals.length + x.n + x.costs.flatten.length) :=
    hfit.of_le (by omega)
  have hf_adj : Fits w (4 + x.terminals.length +
      (x.capacities.flatMap (encodeNum x.limbWidth)).length +
      (x.weights.flatMap (encodeNum x.limbWidth)).length +
      (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length + x.n) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold costsPhase
  wram_call (IndexInts.exec_num (ℓ := x.limbWidth) (xs := x.costs.flatten)) renamed bank8_injective
    [hw1, hct_blk, h2.cnt_eq, h2.cur_eq, h2.fr_eq, hctl, hf_ct] with d ⟨hct, hrf⟩
  have hkeep : ∀ r : Fin 21, r.1 < 12 → d.regs r = d2.regs r := fun r hr =>
    hrf r (bank8_ne_low (by omega))
  have hout : d.regs (bank8 IndexInts.outArr) = x.words.length + 1 + x.terminals.length + x.n := by
    have h := hct.outArr_eq; simp only [Data.comap_regs, h2.fr_eq] at h; exact h
  have hcur : d.regs (bank8 IndexInts.cur) = 4 + x.terminals.length +
      (x.capacities.flatMap (encodeNum x.limbWidth)).length +
      (x.weights.flatMap (encodeNum x.limbWidth)).length +
      (x.costs.flatten.flatMap (encodeNum x.limbWidth)).length := by
    have h := hct.cur_eq; simp only [Data.comap_regs, h2.cur_eq] at h; exact h
  have hfr : d.regs (bank8 IndexInts.fr) =
      x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length := by
    have h := hct.fr_eq; simp only [Data.comap_regs, h2.fr_eq, hctl] at h; exact h
  have hframe3 : MemUnchangedOutside d2.mem d.mem (x.words.length + 1 + x.terminals.length + x.n)
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length) := by
    have h := hct.frame; simp only [Data.comap_mem, Data.comap_regs, h2.fr_eq, hctl] at h; exact h
  wram_exec [hout, hcur, hfr, hkeep n (by decide), h2.n_eq, hf_adj]
  exact afterCosts_of_index hx h2 hct hkeep hframe3 rfl
    ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hout], by wram_simp [hcur], by wram_simp [hcur], by wram_simp [hcur],
      by wram_simp [hkeep n (by decide), h2.n_eq], by wram_simp [hfr]⟩

/-- Frame the capacity, weight, and cost multiword numbers and their frontier bounds across
`BuildOffsets`. -/
private theorem parsedSplitCost_nums_frame {x : SplitCostInput} (hx : x.IsValid) {d3 d : Data 21}
    (h3 : AfterCosts x d3)
    (hframe4 : MemUnchangedOutside d3.mem d.mem
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length)
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + (x.n + 1))) :
    let N := x.words.length
    let k₀ := x.terminals.length
    let fr' := N + 1 + k₀ + x.n + x.n * k₀ + (x.n + 1)
    (∀ i (hi : i < x.capacities.length),
      HoldsNum d.mem (d.mem (N + 1 + i)) x.limbWidth x.capacities[i] ∧
        d.mem (N + 1 + i) + 2 + numDigits x.limbWidth x.capacities[i] ≤ fr') ∧
    (∀ v (hv : v < x.weights.length),
      HoldsNum d.mem (d.mem (N + 1 + k₀ + v)) x.limbWidth x.weights[v] ∧
        d.mem (N + 1 + k₀ + v) + 2 + numDigits x.limbWidth x.weights[v] ≤ fr') ∧
    (∀ j (hj : j < x.costs.flatten.length),
      HoldsNum d.mem (d.mem (N + 1 + k₀ + x.n + j)) x.limbWidth x.costs.flatten[j] ∧
        d.mem (N + 1 + k₀ + x.n + j) + 2 + numDigits x.limbWidth x.costs.flatten[j] ≤ fr') := by
  have hcl : x.capacities.length = x.terminals.length := hx.isValid.data.capacities_length
  have hwl : x.weights.length = x.n := hx.isValid.weights_length
  have hctl : x.costs.flatten.length = x.n * x.terminals.length :=
    SplitCostInput.length_costs_flatten hx
  refine ⟨fun i hi => ?_, fun v hv => ?_, fun j hj => ?_⟩
  · rw [hframe4.eq_of_lt (a := x.words.length + 1 + i) (by omega)]
    exact ⟨(h3.caps i hi).of_memUnchangedOutside_left hframe4
        (le_trans (h3.caps_below i hi) (by omega)), by have := h3.caps_below i hi; omega⟩
  · rw [hframe4.eq_of_lt (a := x.words.length + 1 + x.terminals.length + v) (by omega)]
    exact ⟨(h3.weights v hv).of_memUnchangedOutside_left hframe4
        (le_trans (h3.weights_below v hv) (by omega)), by have := h3.weights_below v hv; omega⟩
  · rw [hframe4.eq_of_lt (a := x.words.length + 1 + x.terminals.length + x.n + j) (by omega)]
    exact ⟨(h3.costs j hj).of_memUnchangedOutside_left hframe4
        (le_trans (h3.costs_below j hj) (by omega)), by have := h3.costs_below j hj; omega⟩

/-- Assemble `ParseSplitCost.Spec` after `BuildOffsets` and the final register copies. -/
private theorem spec_of_buildOffsets {x : SplitCostInput} (hx : x.IsValid) {d3 d y : Data 21}
    (h3 : AfterCosts x d3)
    (hkeep : ∀ r : Fin 21, r.1 < 12 → d.regs r = d3.regs r)
    (hframe4 : MemUnchangedOutside d3.mem d.mem
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length)
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + (x.n + 1)))
    (hoffs : ∀ u, u ≤ x.n →
      d.mem (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + u) =
        fwdOffset x.adj u)
    (hmem : y.mem = d.mem)
    (hy_reg : y.regs ell = d.regs ell ∧ y.regs n = d.regs n ∧ y.regs k = d.regs k ∧
      y.regs m = x.weighted.m ∧ y.regs termAddr = d.regs termAddr ∧
      y.regs capAddr = d.regs capAddr ∧ y.regs wtAddr = d.regs wtAddr ∧
      y.regs costAddr = d.regs costAddr ∧ y.regs degAddr = d.regs degAddr ∧
      y.regs offAddr = x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length ∧
      y.regs adjAddr = d.regs adjAddr ∧
      y.regs fr = x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length +
        (x.n + 1)) :
    Spec x y := by
  have hbl := splitWordsBlocks_init (r := 21) x
  have hlen := SplitCostInput.words_length_eq x
  have hcl : x.capacities.length = x.terminals.length := hx.isValid.data.capacities_length
  have hwl : x.weights.length = x.n := hx.isValid.weights_length
  have hctl : x.costs.flatten.length = x.n * x.terminals.length :=
    SplitCostInput.length_costs_flatten hx
  have hframe_all := h3.frame.trans_adj hframe4 (by omega) (by omega)
  have hadjs : Block.HoldsList (d3.regs adjAddr) x.adj.flatten d.mem := by
    rw [h3.adj_eq]
    exact holdsList_of_memUnchangedOutside_left hbl.adjs hframe_all
      (by rw [length_flatten_eq_edgeCount]; exact Nat.le_of_eq (by
        simp only [SplitCostInput.weighted, WeightedInstance.m, edgeCount] at hlen ⊢; omega))
  obtain ⟨hcap_fr, hwt_fr, hcost_fr⟩ := parsedSplitCost_nums_frame hx h3 hframe4
  obtain ⟨hell, hn, hk, hm, hterm, hcap, hwt, hcost, hdeg, hoff, hadj, hfr⟩ := hy_reg
  have hcap_eq : y.regs capAddr = x.words.length + 1 :=
    hcap.trans ((hkeep capAddr (by decide)).trans h3.cap_eq)
  have hwt_eq : y.regs wtAddr = x.words.length + 1 + x.terminals.length :=
    hwt.trans ((hkeep wtAddr (by decide)).trans h3.wt_eq)
  have hcost_eq : y.regs costAddr = x.words.length + 1 + x.terminals.length + x.n :=
    hcost.trans ((hkeep costAddr (by decide)).trans h3.cost_eq)
  have hterm_eq : y.regs termAddr = 4 :=
    hterm.trans ((hkeep termAddr (by decide)).trans h3.term_eq)
  have hdeg_eq : y.regs degAddr = d3.regs degAddr := hdeg.trans (hkeep degAddr (by decide))
  have hadj_eq : y.regs adjAddr = d3.regs adjAddr := hadj.trans (hkeep adjAddr (by decide))
  refine ⟨⟨hell.trans ((hkeep ell (by decide)).trans h3.ell_eq),
    hn.trans ((hkeep n (by decide)).trans h3.n_eq),
    hk.trans ((hkeep k (by decide)).trans h3.k_eq), hm,
    by rw [hmem, hterm_eq]
       exact holdsList_of_memUnchangedOutside_left hbl.terms hframe_all (by omega),
    fun i hi => by rw [hmem, hcap_eq]; exact (hcap_fr i hi).left,
    fun i hi => by rw [hmem, hcap_eq, hfr]; exact (hcap_fr i hi).right,
    fun v hv => by rw [hmem, hwt_eq]; exact (hwt_fr v hv).left,
    fun v hv => by rw [hmem, hwt_eq, hfr]; exact (hwt_fr v hv).right,
    fun j hj => by rw [hmem, hcost_eq]; exact (hcost_fr j hj).left,
    fun j hj => by rw [hmem, hcost_eq, hfr]; exact (hcost_fr j hj).right,
    by rw [hmem, hdeg_eq, h3.deg_eq]
       exact holdsList_of_memUnchangedOutside_left hbl.degs hframe_all
         (by simp only [List.length_map]; dsimp only [SplitCostInput.n] at hlen; omega),
    fun u hu => by rw [hmem, hoff]; exact hoffs u hu,
    by rw [hmem, hadj_eq]; exact hadjs,
    fun u j hu hj => by rw [hmem, hadj_eq, hoff]; exact adj_at_of_blocks hoffs hadjs hu hj,
    by rw [hterm_eq, hfr]; omega, by rw [hcap_eq, hfr]; omega, by rw [hwt_eq, hfr]; omega,
    by rw [hcost_eq, hfr]; omega, by rw [hdeg_eq, h3.deg_eq, hfr]; omega,
    by rw [hoff, hfr], by rw [hadj_eq, h3.adj_eq, hfr]; omega⟩,
    hfr, by rw [hmem, hfr]; exact (zeroAbove_init x.words).of_frontier_step hframe_all (by omega)⟩

private theorem offsetsPhase_exec {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (2 * x.words.length + 2)) {d3 : Data 21} (h3 : AfterCosts x d3) :
    ∃ y, ExecWithin w offsetsPhase d3 y (8 * x.n + 11) ∧ Spec x y := by
  have hbl := splitWordsBlocks_init (r := 21) x
  have hlen := SplitCostInput.words_length_eq x
  have hge := SplitCostInput.words_length_ge hx
  have hdeg_blk : Block.HoldsList (d3.regs (bank8 BuildOffsets.degSrc))
      (x.adj.map List.length) d3.mem := by
    rw [h3.degSrc_eq, h3.deg_eq]
    exact holdsList_of_memUnchangedOutside_left hbl.degs h3.frame
      (by simp only [List.length_map]; dsimp only [SplitCostInput.n] at hlen; omega)
  have hdisj_deg : d3.regs (bank8 BuildOffsets.degSrc) + x.adj.length ≤
      d3.regs (bank8 BuildOffsets.fr) := by
    rw [h3.degSrc_eq, h3.deg_eq, h3.bfr_eq]; dsimp only [SplitCostInput.n] at hlen; omega
  have hf_off : Fits w (x.words.length + 1 + x.terminals.length + x.n +
      x.n * x.terminals.length + x.n + 1) := hfit.of_le (by omega)
  have hf_m : Fits w (edgeCount x.adj) :=
    hfit.of_le (by
      simp only [SplitCostInput.weighted, WeightedInstance.m, edgeCount] at hge ⊢; omega)
  refine WP.exists_execWithin ?_
  unfold offsetsPhase
  wram_call (BuildOffsets.exec (adj := x.adj)) renamed bank8_injective
    [hdeg_blk, h3.bn_eq, hdisj_deg, h3.degSrc_eq, h3.deg_eq, h3.bfr_eq, hf_off, hf_m]
    with d ⟨hoff, hrf⟩
  have hkeep : ∀ r : Fin 21, r.1 < 12 → d.regs r = d3.regs r := fun r hr =>
    hrf r (bank8_ne_low (by omega))
  have hoff_arr : d.regs (bank8 BuildOffsets.offArr) =
      x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length := by
    have h := hoff.offArr_eq; simp only [Data.comap_regs, h3.bfr_eq] at h; exact h
  have hoff_m : d.regs (bank8 BuildOffsets.m) = x.weighted.m := hoff.m_eq
  have hoff_fr : d.regs (bank8 BuildOffsets.fr) =
      x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + (x.n + 1) := by
    have h := hoff.fr_eq; simp only [Data.comap_regs, h3.bfr_eq] at h; omega
  have hframe4 : MemUnchangedOutside d3.mem d.mem
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length)
      (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + (x.n + 1)) := by
    have h := hoff.frame; simp only [Data.comap_mem, Data.comap_regs, h3.bfr_eq] at h
    simpa only [Nat.add_assoc] using h
  have hoffs : ∀ u, u ≤ x.n →
      d.mem (x.words.length + 1 + x.terminals.length + x.n + x.n * x.terminals.length + u) =
        fwdOffset x.adj u := by
    intro u hu
    have h := hoff.offsets u hu
    simp only [Data.comap_mem, Data.comap_regs, h3.bfr_eq] at h; exact h
  wram_exec [hoff_arr, hoff_m, hoff_fr]
  refine ⟨by dsimp only [SplitCostInput.n]; omega,
    spec_of_buildOffsets hx h3 hkeep hframe4 hoffs rfl
      ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hoff_m], by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hoff_arr],
        by wram_simp, by wram_simp [hoff_fr]⟩⟩

/-- `ParseSplitCost.program` parses `Data.init x.words` in
`9 * x.terminals.length + 17 * x.n + 9 * (x.n * x.terminals.length) + 51` instructions
(`≤ 6 * x.words.length + 51`). -/
theorem exec {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (2 * x.words.length + 2)) :
    ∃ y, ExecWithin w program (Data.init x.words) y
        (9 * x.terminals.length + 17 * x.n + 9 * (x.n * x.terminals.length) + 51) ∧
      Spec x y := by
  obtain ⟨d1, hd1, h1⟩ := capsPhase_exec hx hfit
  obtain ⟨d2, hd2, h2⟩ := weightsPhase_exec hx hfit h1
  obtain ⟨d3, hd3, h3⟩ := costsPhase_exec hx hfit h2
  obtain ⟨y, hy, hs⟩ := offsetsPhase_exec hx hfit h3
  exact ⟨y, (hd1.seq (hd2.seq (hd3.seq hy))).mono (by omega), hs⟩

/-- Linear-in-`N` time bound corollary for `ParseSplitCost.program`. -/
theorem exec_linear {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (2 * x.words.length + 2)) :
    ∃ y, ExecWithin w program (Data.init x.words) y (6 * x.words.length + 51) ∧ Spec x y := by
  have hge := SplitCostInput.words_length_ge hx
  obtain ⟨y, hy, hs⟩ := exec hx hfit
  exact ⟨y, hy.mono (by omega), hs⟩

end ParseSplitCost

/-! ## `ParseSplitCostWithGraph`: parse `SplitCostInput.words` and build `HoldsGraph` -/

namespace ParseSplitCostWithGraph

/-- Output: limb width `ℓ = x.limbWidth`. -/
abbrev ell : Fin 27 := 0
/-- Output: vertex count `n = x.n`. -/
abbrev n : Fin 27 := 1
/-- Output: terminal count `k = x.terminals.length`. -/
abbrev k : Fin 27 := 2
/-- Output: edge count `m = x.weighted.m`. -/
abbrev m : Fin 27 := 3
/-- Output: base address of `x.terminals` (`4`). -/
abbrev termAddr : Fin 27 := 4
/-- Output: base address of the capacity address array. -/
abbrev capAddr : Fin 27 := 5
/-- Output: base address of the weight address array. -/
abbrev wtAddr : Fin 27 := 6
/-- Output: base address of the cost address array. -/
abbrev costAddr : Fin 27 := 7
/-- Output: base address of the out-degree array. -/
abbrev degAddr : Fin 27 := 8
/-- Output: base address of the CSR offsets array. -/
abbrev offAddr : Fin 27 := 9
/-- Output: base address of the flattened out-neighbour list. -/
abbrev adjAddr : Fin 27 := 10
/-- Output: new frontier address. -/
abbrev fr : Fin 27 := 11
/-- Output: base address `g` of `HoldsGraph`. -/
abbrev graphAddr : Fin 27 := 12

/-- Embed `ParseSplitCost`'s `Fin 21` registers into `Fin 27`, preserving `0..11` and placing
scratch registers in `13..21`. -/
@[expose] def pscMap (i : Fin 21) : Fin 27 :=
  if h : i.1 < 12 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

/-- `pscMap` is injective. -/
theorem pscMap_injective : Function.Injective pscMap := by
  intro a b h
  unfold pscMap at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

/-- Injective 14-register bank (`13..26`) for `BuildGraph`. -/
@[expose] def bgMap (i : Fin 14) : Fin 27 := ⟨13 + i.1, by omega⟩

/-- `bgMap` is injective. -/
theorem bgMap_injective : Function.Injective bgMap := fun a b h =>
  Fin.ext (by simp only [bgMap, Fin.mk.injEq] at h; omega)

/-- Parse `Data.init x.words` and build `HoldsGraph` at the frontier. -/
@[expose] def program : Code .standard 27 := ram[
  ⟪ParseSplitCost.program.rename pscMap⟫;
  ⟪.op (.copy (bgMap BuildGraph.n) n)⟫;
  ⟪.op (.copy (bgMap BuildGraph.k) k)⟫;
  ⟪.op (.copy (bgMap BuildGraph.termSrc) termAddr)⟫;
  ⟪.op (.copy (bgMap BuildGraph.degSrc) degAddr)⟫;
  ⟪.op (.copy (bgMap BuildGraph.tgtSrc) adjAddr)⟫;
  ⟪.op (.copy (bgMap BuildGraph.fr) fr)⟫;
  ⟪BuildGraph.program.rename bgMap⟫;
  ⟪.op (.copy graphAddr (bgMap BuildGraph.g))⟫;
  ⟪.op (.copy fr (bgMap BuildGraph.fr))⟫ ]

/-- `ParseSplitCostWithGraph.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ParseSplitCostWithGraph.program` on `Data.init x.words`. -/
structure Spec (x : SplitCostInput) (y : Data 27) : Prop where
  /-- All parsed arrays and held numbers match `x` below `y.regs fr`. -/
  parsed : ParsedSplitCost x y.mem (y.regs ell) (y.regs n) (y.regs k) (y.regs m)
    (y.regs termAddr) (y.regs capAddr) (y.regs wtAddr) (y.regs costAddr) (y.regs degAddr)
    (y.regs offAddr) (y.regs adjAddr) (y.regs fr)
  /-- The contiguous CSR graph layout `HoldsGraph` at `y.regs graphAddr`. -/
  graph : HoldsGraph y.mem (y.regs graphAddr) x.adj x.terminals
  /-- Graph occupies `[graphAddr, fr)`. -/
  graph_end : y.regs graphAddr + graphSize x.n x.terminals.length x.weighted.m = y.regs fr
  /-- Frontier is at most `3 * x.words.length + 6`. -/
  fr_le : y.regs fr ≤ 3 * x.words.length + 6
  /-- Every cell at or above the new frontier holds `0`. -/
  zeroAbove : ZeroAbove y.mem (y.regs fr)

/-- Registers `< 12` are disjoint from the `BuildGraph` register bank `bgMap`. -/
private theorem bgMap_ne_low {r : Fin 27} (hr : r.1 < 12) (j : Fin 14) : r ≠ bgMap j := by
  intro h; have := congrArg Fin.val h; simp only [bgMap] at this; omega

/-- `ParseSplitCostWithGraph.program` parses `Data.init x.words` and builds `HoldsGraph` in
`18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) + 7 * x.weighted.m + 84`
instructions (`≤ 9 * N + 84`). -/
theorem exec {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (3 * x.words.length + 6)) :
    ∃ y, ExecWithin w program (Data.init x.words) y
        (18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) +
          7 * x.weighted.m + 84) ∧ Spec x y := by
  have hfr_bound := SplitCostInput.parsedWithGraph_fr_le hx
  have hcomap : (Data.init x.words : Data 27).comap pscMap = Data.init x.words := Data.ext rfl rfl
  have hf_psc : Fits w (2 * x.words.length + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_call (ParseSplitCost.exec (x := x)) renamed pscMap_injective
    [hx, hcomap, hf_psc] with d1 ⟨hpsc, _⟩
  have hpsc_fr : d1.regs fr = x.words.length + 1 + x.terminals.length + x.n +
      x.n * x.terminals.length + (x.n + 1) := hpsc.fr_eq
  have hf_bg : Fits w (d1.regs fr + graphSize x.n x.terminals.length (edgeCount x.adj)) := by
    rw [hpsc_fr]; exact hfit.of_le hfr_bound
  wram_exec
  wram_call (BuildGraph.exec (adj := x.adj) (ts := x.terminals)) renamed bgMap_injective
    [hpsc.parsed.n_eq, hpsc.parsed.k_eq, hpsc.parsed.terms, hpsc.parsed.degs, hpsc.parsed.adjs,
      hx.isValid.data.terminals_lt, hpsc.parsed.term_end_le, hpsc.parsed.deg_end_le,
      hpsc.parsed.adj_end_le, hpsc.zeroAbove, hf_bg] with d2 ⟨hbg, hrf2⟩
  have hkeep : ∀ r : Fin 27, r.1 < 12 → d2.regs r = d1.regs r := fun r hr => by
    rw [hrf2 r (fun j h => bgMap_ne_low hr j h.symm)]
    wram_simp [bgMap_ne_low hr BuildGraph.fr, bgMap_ne_low hr BuildGraph.tgtSrc,
      bgMap_ne_low hr BuildGraph.degSrc, bgMap_ne_low hr BuildGraph.termSrc,
      bgMap_ne_low hr BuildGraph.k, bgMap_ne_low hr BuildGraph.n]
  have hbg_g : d2.regs (bgMap BuildGraph.g) = d1.regs fr := by
    have h := hbg.g_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hbg_fr : d2.regs (bgMap BuildGraph.fr) =
      d1.regs fr + graphSize x.n x.terminals.length (edgeCount x.adj) := by
    have h := hbg.fr_eq; simp only [Data.comap_regs] at h; wram_simp at h; exact h
  have hbg_frame : MemUnchangedOutside d1.mem d2.mem (d1.regs fr)
      (d1.regs fr + graphSize x.n x.terminals.length (edgeCount x.adj)) := by
    have h := hbg.frame; simp only [Data.comap_mem, Data.comap_regs] at h; wram_simp at h; exact h
  wram_exec [hbg_g, hbg_fr]
  refine ⟨by dsimp only [SplitCostInput.n, SplitCostInput.weighted, WeightedInstance.m, edgeCount]
             omega,
    ⟨?_, by
        wram_simp [hbg_g]; have h := hbg.holds
        simp only [Data.comap_mem, Data.comap_regs] at h; wram_simp at h; exact h,
      by wram_simp [hbg_g, hbg_fr]; rfl,
      by wram_simp [hbg_fr, hpsc_fr]; exact hfr_bound,
      by
        wram_simp [hbg_fr]; have h := hbg.zeroAbove
        simp only [Data.comap_mem, Data.comap_regs] at h; wram_simp at h; exact h⟩⟩
  wram_simp [hkeep ell (by decide), hkeep n (by decide), hkeep k (by decide),
    hkeep m (by decide), hkeep termAddr (by decide), hkeep capAddr (by decide),
    hkeep wtAddr (by decide), hkeep costAddr (by decide), hkeep degAddr (by decide),
    hkeep offAddr (by decide), hkeep adjAddr (by decide), hbg_fr]
  exact hpsc.parsed.frame hbg_frame le_rfl (by
    have hfr_eq : (d1.comap pscMap).regs ParseSplitCost.fr = d1.regs fr := rfl
    rw [hfr_eq]; omega)

/-- Linear-in-`N` time bound corollary for `ParseSplitCostWithGraph.program`. -/
theorem exec_linear {w : ℕ} {x : SplitCostInput} (hx : x.IsValid)
    (hfit : Fits w (3 * x.words.length + 6)) :
    ∃ y, ExecWithin w program (Data.init x.words) y (9 * x.words.length + 84) ∧ Spec x y := by
  have hge := SplitCostInput.words_length_ge hx
  obtain ⟨y, hy, hs⟩ := exec hx hfit
  exact ⟨y, hy.mono (by omega), hs⟩

end ParseSplitCostWithGraph

end Papers.arxiv_2608_30945.RAM.IO
