/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# General CSR graph builder (`HoldsGraph`) from parsed arrays

`RAM/Essential/Layout.lean` fixes the contiguous CSR graph layout `RAM.HoldsGraph` and builds it
from `EssentialInput.words`. Propositions 3.6 and 5.9 read `SplitCostInput.words` and
`WeightedInstance.limbWords` instead, where the terminals, out-degrees, and out-neighbour lists sit
at parsed addresses below the frontier.

This file provides a general subroutine `BuildGraph` that builds `HoldsGraph y.mem g adj ts` at the
current frontier `g = fr` from any three contiguous source blocks `termSrc` (`ts`), `degSrc`
(`adj.map List.length`), and `tgtSrc` (`adj.flatten`) lying below `fr` (with `ZeroAbove x.mem fr`),
in `9 * ts.length + 8 * adj.length + 7 * edgeCount adj + 25` instructions. It preserves all input
registers, returns `g` and `m = edgeCount adj`, advances `fr` to `g + graphSize n k m`, and
maintains `ZeroAbove y.mem (g + graphSize n k m)` and `MemUnchangedOutside`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.IO

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-- Every valid `SplitCostInput` has a valid underlying graph `(x.adj, x.terminals)`. -/
theorem SplitCostInput.IsValid.graphValid {x : SplitCostInput} (hx : x.IsValid) :
    GraphValid x.adj x.terminals where
  adj_lt := hx.isValid.data.adj_lt
  terminals_nodup := hx.isValid.data.terminals_nodup
  terminals_lt := hx.isValid.data.terminals_lt
  terminals_sink := hx.terminals_sink

/-- A valid `WeightedInstance` whose terminals have no outgoing edges has a valid underlying graph.
-/
theorem WeightedInstance.IsValid.graphValid {I : WeightedInstance} (hI : I.IsValid)
    (hsink : ∀ t ∈ I.terminals, I.adj.getD t [] = []) :
    GraphValid I.adj I.terminals where
  adj_lt := hI.data.adj_lt
  terminals_nodup := hI.data.terminals_nodup
  terminals_lt := hI.data.terminals_lt
  terminals_sink := hsink

namespace BuildGraph

/-- Input vertex count `n = adj.length` (preserved). -/
abbrev n : Fin 14 := 0
/-- Input terminal count `k = ts.length` (preserved). -/
abbrev k : Fin 14 := 1
/-- Input base address of `ts` (preserved). -/
abbrev termSrc : Fin 14 := 2
/-- Input base address of `adj.map List.length` (preserved). -/
abbrev degSrc : Fin 14 := 3
/-- Input base address of `adj.flatten` (preserved). -/
abbrev tgtSrc : Fin 14 := 4
/-- Frontier address (advanced from `g` to `g + graphSize n k m`). -/
abbrev fr : Fin 14 := 5
/-- Output: base address `g` of the built graph (initial `fr`). -/
abbrev g : Fin 14 := 6
/-- Output: total edge count `m = edgeCount adj`. -/
abbrev m : Fin 14 := 7
/-- Constant `0`. -/
abbrev zero : Fin 14 := 8
/-- Constant `1`. -/
abbrev one : Fin 14 := 9
/-- Loop index. -/
abbrev idx : Fin 14 := 10
/-- Base address `isTermAddr g k`. -/
abbrev base : Fin 14 := 11
/-- Scratch address / value register. -/
abbrev tmp : Fin 14 := 12
/-- Scratch value register. -/
abbrev val : Fin 14 := 13

/-- Loop body copying terminal `ts[idx]` and setting `isTerm[ts[idx]] = 1`. -/
@[expose] def termsBody : Code .standard 14 := ram[
  tmp ← termSrc + idx;
  val ← *tmp;
  *fr ← val;
  fr ← fr + one;
  tmp ← base + val;
  *tmp ← one;
  idx ← idx + one ]

/-- Loop body accumulating `fwdOffset adj (idx + 1)` from `degSrc`. -/
@[expose] def offsetsBody : Code .standard 14 := ram[
  tmp ← degSrc + idx;
  val ← *tmp;
  m ← m + val;
  *fr ← m;
  fr ← fr + one;
  idx ← idx + one ]

/-- Loop body copying `adj.flatten[idx]` from `tgtSrc`. -/
@[expose] def targetsBody : Code .standard 14 := ram[
  tmp ← tgtSrc + idx;
  val ← *tmp;
  *fr ← val;
  fr ← fr + one;
  idx ← idx + one ]

/-- Phases 1–2: write header `[n, k]`, copy terminals, and populate terminal flags. -/
@[expose] def termsPhase : Code .standard 14 := ram[
  zero ← #0;
  one ← #1;
  g ← fr;
  *fr ← n;
  fr ← fr + one;
  *fr ← k;
  fr ← fr + one;
  fr ← fr + one;
  base ← fr + k;
  idx ← #0;
  while idx < k do [ ⟪termsBody⟫ ] ]

/-- Phase 3: write CSR offsets `offsets[0 .. n]` and header word `m = edgeCount adj`. -/
@[expose] def offsetsPhase : Code .standard 14 := ram[
  fr ← base + n;
  *fr ← zero;
  fr ← fr + one;
  m ← #0;
  idx ← #0;
  while idx < n do [ ⟪offsetsBody⟫ ];
  tmp ← g + one;
  tmp ← tmp + one;
  *tmp ← m ]

/-- Phase 4: copy flattened out-neighbours `adj.flatten[0 .. m - 1]`. -/
@[expose] def targetsPhase : Code .standard 14 := ram[
  idx ← #0;
  while idx < m do [ ⟪targetsBody⟫ ] ]

/-- Complete routine building `HoldsGraph y.mem (x.regs fr) adj ts` at the frontier. -/
@[expose] def program : Code .standard 14 := ram[
  ⟪termsPhase⟫;
  ⟪offsetsPhase⟫;
  ⟪targetsPhase⟫ ]

/-- `BuildGraph.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `BuildGraph.program`. -/
structure Spec (x y : Data 14) (adj : List (List ℕ)) (ts : List ℕ) : Prop where
  /-- Memory at `x.regs fr` holds `(adj, ts)` in the contiguous CSR layout `HoldsGraph`. -/
  holds : HoldsGraph y.mem (x.regs fr) adj ts
  /-- `g` equals the initial frontier. -/
  g_eq : y.regs g = x.regs fr
  /-- `m` equals `edgeCount adj`. -/
  m_eq : y.regs m = edgeCount adj
  /-- Frontier advances by `graphSize adj.length ts.length (edgeCount adj)`. -/
  fr_eq : y.regs fr = x.regs fr + graphSize adj.length ts.length (edgeCount adj)
  /-- `n` is preserved. -/
  n_eq : y.regs n = adj.length
  /-- `k` is preserved. -/
  k_eq : y.regs k = ts.length
  /-- `termSrc` is preserved. -/
  termSrc_eq : y.regs termSrc = x.regs termSrc
  /-- `degSrc` is preserved. -/
  degSrc_eq : y.regs degSrc = x.regs degSrc
  /-- `tgtSrc` is preserved. -/
  tgtSrc_eq : y.regs tgtSrc = x.regs tgtSrc
  /-- Memory outside `[g, g + graphSize n k m)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + graphSize adj.length ts.length (edgeCount adj))
  /-- Every cell at or above the new frontier still holds `0`. -/
  zeroAbove : ZeroAbove y.mem (x.regs fr + graphSize adj.length ts.length (edgeCount adj))

private structure BaseRegs (n₀ k₀ ts₀ ds₀ es₀ g₀ : ℕ) (s : Data 14) : Prop where
  n_eq : s.regs n = n₀
  k_eq : s.regs k = k₀
  termSrc_eq : s.regs termSrc = ts₀
  degSrc_eq : s.regs degSrc = ds₀
  tgtSrc_eq : s.regs tgtSrc = es₀
  g_eq : s.regs g = g₀
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1

private structure TermsInv (adj : List (List ℕ)) (ts : List ℕ) (ts₀ ds₀ es₀ g₀ : ℕ)
    (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 14) : Prop where
  regs : BaseRegs adj.length ts.length ts₀ ds₀ es₀ g₀ s
  fr_eq : s.regs fr = termAddr g₀ + i
  base_eq : s.regs base = isTermAddr g₀ ts.length
  header_n : s.mem g₀ = adj.length
  header_k : s.mem (g₀ + 1) = ts.length
  terms : ∀ j, j < i → ∀ (hj : j < ts.length), s.mem (termAddr g₀ + j) = ts[j]
  isTerm : ∀ u, u < adj.length →
    s.mem (isTermAddr g₀ ts.length + u) = if u ∈ ts.take i then 1 else 0
  frame : MemUnchangedOutside m₀ s.mem g₀ (offAddr g₀ adj.length ts.length)

/-- Memory invariants of `TermsInv` after writing `ts[i]` at `termAddr g₀ + i` and `1` at
`isTermAddr g₀ ts.length + ts[i]`. -/
private theorem terms_step_mem {ts₀ ds₀ es₀ g₀ i : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} {s : Data 14} (hs : TermsInv adj ts ts₀ ds₀ es₀ g₀ m₀ i s)
    (hlt : i < ts.length) (ht_lt : ts[i] < adj.length) :
    let m' := Function.update (Function.update s.mem (termAddr g₀ + i) ts[i])
      (isTermAddr g₀ ts.length + ts[i]) 1
    m' g₀ = adj.length ∧ m' (g₀ + 1) = ts.length ∧
      (∀ j, j < i + 1 → (hj : j < ts.length) → m' (termAddr g₀ + j) = ts[j]'hj) ∧
      (∀ u, u < adj.length →
        m' (isTermAddr g₀ ts.length + u) = if u ∈ ts.take (i + 1) then 1 else 0) ∧
      MemUnchangedOutside m₀ m' g₀ (offAddr g₀ adj.length ts.length) := by
  intro m'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [m',
      Function.update_of_ne (show g₀ ≠ isTermAddr g₀ ts.length + ts[i] by unfold isTermAddr; omega),
      Function.update_of_ne (show g₀ ≠ termAddr g₀ + i by unfold termAddr; omega)]
    exact hs.header_n
  · simp only [m',
      Function.update_of_ne (show g₀ + 1 ≠ isTermAddr g₀ ts.length + ts[i] by
        unfold isTermAddr; omega),
      Function.update_of_ne (show g₀ + 1 ≠ termAddr g₀ + i by unfold termAddr; omega)]
    exact hs.header_k
  · intro j hj hjlt
    simp only [m',
      Function.update_of_ne (show termAddr g₀ + j ≠ isTermAddr g₀ ts.length + ts[i] by
        unfold termAddr isTermAddr; omega)]
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
    · rw [Function.update_of_ne (show termAddr g₀ + j ≠ termAddr g₀ + i by omega)]
      exact hs.terms j (by omega) hjlt
  · intro u hu
    rw [List.take_succ_eq_append_getElem hlt]
    by_cases hut : u = ts[i]
    · subst hut
      simp only [m', Function.update_self, List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
    · simp only [m',
        Function.update_of_ne (show isTermAddr g₀ ts.length + u ≠
          isTermAddr g₀ ts.length + ts[i] by omega),
        Function.update_of_ne (show isTermAddr g₀ ts.length + u ≠ termAddr g₀ + i by
          unfold termAddr isTermAddr; omega),
        List.mem_append, List.mem_singleton, hut, or_false]
      exact hs.isTerm u hu
  · exact (hs.frame.update (by unfold termAddr; omega)
      (by unfold termAddr offAddr; omega)).update
      (by unfold isTermAddr; omega) (by unfold isTermAddr offAddr; omega)

private theorem terms_step {w ts₀ ds₀ es₀ g₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hterm : Block.HoldsList ts₀ ts m₀)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hts_disj : ts₀ + ts.length ≤ g₀)
    (hfit : Fits w (g₀ + graphSize adj.length ts.length (edgeCount adj)))
    {s : Data 14} (hs : TermsInv adj ts ts₀ ds₀ es₀ g₀ m₀ (s.regs idx) s)
    (hlt : s.regs idx < ts.length) :
    ∃ z, ExecWithin w termsBody s z 7 ∧
      TermsInv adj ts ts₀ ds₀ es₀ g₀ m₀ (s.regs idx + 1) z ∧ z.regs idx = s.regs idx + 1 := by
  set i := s.regs idx with hi_def
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have ht_read : s.mem (ts₀ + i) = ts[i] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hterm.get i hlt
  have ht_lt : ts[i] < adj.length := hts_lt _ (List.getElem_mem hlt)
  have hf_src : Fits w (ts₀ + i) := hfit.of_le (by omega)
  have hf_fr1 : Fits w (termAddr g₀ + i + 1) := hfit.of_le (by unfold termAddr; omega)
  have hf_flag : Fits w (isTermAddr g₀ ts.length + ts[i]) :=
    hfit.of_le (by unfold isTermAddr; omega)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by omega)
  obtain ⟨hn, hk, htms, hist, hfr⟩ := terms_step_mem hs hlt ht_lt
  refine WP.exists_execWithin ?_
  unfold termsBody
  wram_exec [← hi_def, hs.regs.termSrc_eq, hs.regs.one_eq, hs.fr_eq, hs.base_eq, ht_read,
    hf_src, hf_fr1, hf_flag, hf_i1]
  refine ⟨⟨⟨by wram_simp [hs.regs.n_eq], by wram_simp [hs.regs.k_eq],
    by wram_simp [hs.regs.termSrc_eq], by wram_simp [hs.regs.degSrc_eq],
    by wram_simp [hs.regs.tgtSrc_eq], by wram_simp [hs.regs.g_eq],
    by wram_simp [hs.regs.zero_eq], by wram_simp [hs.regs.one_eq]⟩,
    by wram_simp; omega, by wram_simp [hs.base_eq],
    by wram_simp; exact hn, by wram_simp; exact hk,
    fun j hj hjlt => by wram_simp; exact htms j hj hjlt,
    fun u hu => by wram_simp; exact hist u hu, by wram_simp; exact hfr⟩, by wram_simp⟩

private theorem termsPhase_exec {w : ℕ} {adj : List (List ℕ)} {ts : List ℕ} (x : Data 14)
    (hn : x.regs n = adj.length) (hk : x.regs k = ts.length)
    (hterm : Block.HoldsList (x.regs termSrc) ts x.mem)
    (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hts_disj : x.regs termSrc + ts.length ≤ x.regs fr)
    (hzero : ZeroAbove x.mem (x.regs fr))
    (hfit : Fits w (x.regs fr + graphSize adj.length ts.length (edgeCount adj))) :
    ∃ y, ExecWithin w termsPhase x y (9 * ts.length + 12) ∧
      TermsInv adj ts (x.regs termSrc) (x.regs degSrc) (x.regs tgtSrc) (x.regs fr)
        x.mem ts.length y := by
  set g₀ := x.regs fr with hg₀_def
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_g1 : Fits w (g₀ + 1) := hfit.of_le (by omega)
  have hf_g2 : Fits w (g₀ + 1 + 1) := hfit.of_le (by omega)
  have hf_g3 : Fits w (g₀ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf_base : Fits w (g₀ + 1 + 1 + 1 + ts.length) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold termsPhase
  wram_exec [← hg₀_def, hn, hk, hf1, hf_g1, hf_g2, hf_g3, hf_base]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := ts.length) (T := 7)
    (index := idx) (limit := k) (body := termsBody)
    (TermsInv adj ts (x.regs termSrc) (x.regs degSrc) (x.regs tgtSrc) g₀ x.mem)
    (fun _ hs => hs.regs.k_eq)
    (fun _ hs hlt => terms_step hterm hts_lt hts_disj hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _) ?_) fun y ⟨hy, _⟩ => ⟨by wram_simp; omega, hy⟩
  refine ⟨⟨by wram_simp [hn], by wram_simp [hk], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp⟩,
    by wram_simp; unfold termAddr; omega, by wram_simp; unfold isTermAddr; omega,
    by wram_simp [show g₀ ≠ g₀ + 1 by omega], by wram_simp,
    fun _ hi => by wram_simp at hi, ?_, ?_⟩
  · intro u hu
    simp only [Data.set_mem, Data.write_mem, Data.set_regs, Function.update_self,
      Function.update_of_ne (show isTermAddr g₀ ts.length + u ≠ g₀ + 1 by
        unfold isTermAddr; omega),
      Function.update_of_ne (show isTermAddr g₀ ts.length + u ≠ g₀ by
        unfold isTermAddr; omega),
      List.take_zero, List.not_mem_nil, ↓reduceIte]
    exact hzero (isTermAddr g₀ ts.length + u) (by unfold isTermAddr; omega)
  · wram_simp
    exact ((MemUnchangedOutside.refl x.mem g₀ (offAddr g₀ adj.length ts.length)).update
      (by omega) (by unfold offAddr; omega)).update (by omega) (by unfold offAddr; omega)

private structure OffInv (adj : List (List ℕ)) (ts : List ℕ) (ts₀ ds₀ es₀ g₀ : ℕ)
    (m₁ : ℕ → ℕ) (u : ℕ) (s : Data 14) : Prop where
  regs : BaseRegs adj.length ts.length ts₀ ds₀ es₀ g₀ s
  m_eq : s.regs m = fwdOffset adj u
  fr_eq : s.regs fr = offAddr g₀ adj.length ts.length + u + 1
  offsets : ∀ q, q ≤ u → s.mem (offAddr g₀ adj.length ts.length + q) = fwdOffset adj q
  frame : MemUnchangedOutside m₁ s.mem (offAddr g₀ adj.length ts.length)
    (tgtAddr g₀ adj.length ts.length)

private theorem offsets_step {w ts₀ ds₀ es₀ g₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₁ : ℕ → ℕ} (hdeg : Block.HoldsList ds₀ (adj.map List.length) m₁)
    (hds_disj : ds₀ + adj.length ≤ g₀)
    (hfit : Fits w (g₀ + graphSize adj.length ts.length (edgeCount adj)))
    {s : Data 14} (hs : OffInv adj ts ts₀ ds₀ es₀ g₀ m₁ (s.regs idx) s)
    (hlt : s.regs idx < adj.length) :
    ∃ z, ExecWithin w offsetsBody s z 6 ∧
      OffInv adj ts ts₀ ds₀ es₀ g₀ m₁ (s.regs idx + 1) z ∧ z.regs idx = s.regs idx + 1 := by
  set u := s.regs idx with hu_def
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hread : s.mem (ds₀ + u) = adj[u].length := by
    rw [hs.frame.eq_of_lt (by unfold offAddr; omega)]
    have h := hdeg.get u (by simp only [List.length_map]; exact hlt)
    simpa only [List.getElem_map] using h
  have hsucc : fwdOffset adj u + adj[u].length = fwdOffset adj (u + 1) := (fwdOffset_succ hlt).symm
  have hle_m : fwdOffset adj (u + 1) ≤ edgeCount adj := fwdOffset_le_edgeCount adj (u + 1)
  have hf_d : Fits w (ds₀ + u) := hfit.of_le (by omega)
  have hf_sum : Fits w (fwdOffset adj u + adj[u].length) := hfit.of_le (by omega)
  have hf_fr1 : Fits w (offAddr g₀ adj.length ts.length + u + 1 + 1) :=
    hfit.of_le (by unfold offAddr; omega)
  have hf_u1 : Fits w (u + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold offsetsBody
  wram_exec [← hu_def, hs.regs.degSrc_eq, hs.regs.one_eq, hs.m_eq, hs.fr_eq, hread,
    hf_d, hf_sum, hf_fr1, hf_u1]
  refine ⟨⟨⟨by wram_simp [hs.regs.n_eq], by wram_simp [hs.regs.k_eq],
    by wram_simp [hs.regs.termSrc_eq], by wram_simp [hs.regs.degSrc_eq],
    by wram_simp [hs.regs.tgtSrc_eq], by wram_simp [hs.regs.g_eq],
    by wram_simp [hs.regs.zero_eq], by wram_simp [hs.regs.one_eq]⟩,
    by wram_simp [hsucc], by wram_simp; omega, ?_, ?_⟩, by wram_simp⟩
  · intro q hq
    simp only [Data.set, Data.write]
    by_cases hqu : q = u + 1
    · subst hqu
      rw [show offAddr g₀ adj.length ts.length + (u + 1) =
        offAddr g₀ adj.length ts.length + u + 1 by omega, Function.update_self, hsucc]
    · rw [Function.update_of_ne (show offAddr g₀ adj.length ts.length + q ≠
        offAddr g₀ adj.length ts.length + u + 1 by omega)]
      exact hs.offsets q (by omega)
  · wram_simp
    exact hs.frame.update (by omega) (by unfold offAddr tgtAddr; omega)

/-- Postcondition of writing `m = edgeCount adj` into `g₀ + 2` after the offsets loop. -/
private theorem offsetsPhase_finish {ts₀ ds₀ es₀ g₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} {d₁ t : Data 14}
    (hT : TermsInv adj ts ts₀ ds₀ es₀ g₀ m₀ ts.length d₁)
    (ht : OffInv adj ts ts₀ ds₀ es₀ g₀ d₁.mem adj.length t) :
    let d₂ := ((t.set tmp (g₀ + 1)).set tmp (g₀ + 1 + 1)).write (g₀ + 1 + 1) (edgeCount adj)
    BaseRegs adj.length ts.length ts₀ ds₀ es₀ g₀ d₂ ∧
      d₂.regs m = edgeCount adj ∧
      d₂.regs fr = tgtAddr g₀ adj.length ts.length ∧
      d₂.mem (g₀ + 2) = edgeCount adj ∧
      (∀ q, q ≤ adj.length → d₂.mem (offAddr g₀ adj.length ts.length + q) = fwdOffset adj q) ∧
      (∀ a, a ≠ g₀ + 2 → a < offAddr g₀ adj.length ts.length → d₂.mem a = d₁.mem a) ∧
      MemUnchangedOutside m₀ d₂.mem g₀ (tgtAddr g₀ adj.length ts.length) := by
  refine ⟨⟨by wram_simp [ht.regs.n_eq], by wram_simp [ht.regs.k_eq],
    by wram_simp [ht.regs.termSrc_eq], by wram_simp [ht.regs.degSrc_eq],
    by wram_simp [ht.regs.tgtSrc_eq], by wram_simp [ht.regs.g_eq],
    by wram_simp [ht.regs.zero_eq], by wram_simp [ht.regs.one_eq]⟩,
    by wram_simp [ht.m_eq, fwdOffset_length],
    by wram_simp [ht.fr_eq]; unfold offAddr tgtAddr; omega,
    by wram_simp, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Data.set_mem, Data.write_mem,
      Function.update_of_ne (show offAddr g₀ adj.length ts.length + q ≠ g₀ + 1 + 1 by
        unfold offAddr; omega)]
    exact ht.offsets q hq
  · intro a ha hlt
    simp only [Data.set_mem, Data.write_mem,
      Function.update_of_ne (show a ≠ g₀ + 1 + 1 by omega)]
    exact ht.frame.eq_of_lt hlt
  · wram_simp
    have h12 := hT.frame.trans_adj ht.frame (by unfold offAddr; omega)
      (by unfold offAddr tgtAddr; omega)
    exact h12.update (by omega) (by unfold tgtAddr; omega)

private theorem offsetsPhase_exec {w ts₀ ds₀ es₀ g₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (hdeg : Block.HoldsList ds₀ (adj.map List.length) m₀)
    (hds_disj : ds₀ + adj.length ≤ g₀)
    (hfit : Fits w (g₀ + graphSize adj.length ts.length (edgeCount adj)))
    {d₁ : Data 14} (hT : TermsInv adj ts ts₀ ds₀ es₀ g₀ m₀ ts.length d₁) :
    ∃ d₂, ExecWithin w offsetsPhase d₁ d₂ (8 * adj.length + 10) ∧
      BaseRegs adj.length ts.length ts₀ ds₀ es₀ g₀ d₂ ∧
      d₂.regs m = edgeCount adj ∧
      d₂.regs fr = tgtAddr g₀ adj.length ts.length ∧
      d₂.mem (g₀ + 2) = edgeCount adj ∧
      (∀ q, q ≤ adj.length → d₂.mem (offAddr g₀ adj.length ts.length + q) = fwdOffset adj q) ∧
      (∀ a, a ≠ g₀ + 2 → a < offAddr g₀ adj.length ts.length → d₂.mem a = d₁.mem a) ∧
      MemUnchangedOutside m₀ d₂.mem g₀ (tgtAddr g₀ adj.length ts.length) := by
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hdeg1 : Block.HoldsList ds₀ (adj.map List.length) d₁.mem :=
    holdsList_of_memUnchangedOutside_left hdeg hT.frame (by simp only [List.length_map]; omega)
  have hoff_eq : isTermAddr g₀ ts.length + adj.length = offAddr g₀ adj.length ts.length := by
    unfold isTermAddr offAddr; omega
  have hf_off : Fits w (isTermAddr g₀ ts.length + adj.length) :=
    hfit.of_le (by rw [hoff_eq]; unfold offAddr; omega)
  have hf_off1 : Fits w (offAddr g₀ adj.length ts.length + 1) :=
    hfit.of_le (by unfold offAddr; omega)
  have hf_g1 : Fits w (g₀ + 1) := hfit.of_le (by omega)
  have hf_g2 : Fits w (g₀ + 1 + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold offsetsPhase
  wram_exec [hT.base_eq, hT.regs.n_eq, hT.regs.zero_eq, hT.regs.one_eq, hf_off, hoff_eq, hf_off1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := adj.length) (T := 6)
    (index := idx) (limit := n) (body := offsetsBody)
    (OffInv adj ts ts₀ ds₀ es₀ g₀ d₁.mem) (fun _ hs => hs.regs.n_eq)
    (fun _ hs hlt => offsets_step hdeg1 hds_disj hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _) ?_) fun t ⟨ht, _⟩ => ?_
  · refine ⟨⟨by wram_simp [hT.regs.n_eq], by wram_simp [hT.regs.k_eq],
      by wram_simp [hT.regs.termSrc_eq], by wram_simp [hT.regs.degSrc_eq],
      by wram_simp [hT.regs.tgtSrc_eq], by wram_simp [hT.regs.g_eq],
      by wram_simp [hT.regs.zero_eq], by wram_simp [hT.regs.one_eq]⟩,
      by wram_simp [fwdOffset_zero], by wram_simp, ?_, ?_⟩
    · intro q hq
      wram_simp at hq; obtain rfl : q = 0 := by omega
      simp only [Data.set_mem, Data.write_mem, Nat.add_zero, Function.update_self, fwdOffset_zero]
    · wram_simp
      exact (MemUnchangedOutside.refl d₁.mem (offAddr g₀ adj.length ts.length)
        (tgtAddr g₀ adj.length ts.length)).update (by omega) (by unfold offAddr tgtAddr; omega)
  · wram_exec [ht.regs.g_eq, ht.regs.one_eq, ht.m_eq, fwdOffset_length, hf_g1, hf_g2]
    exact offsetsPhase_finish hT ht

private structure TgtInv (adj : List (List ℕ)) (ts : List ℕ) (ts₀ ds₀ es₀ g₀ : ℕ)
    (m₂ : ℕ → ℕ) (e : ℕ) (s : Data 14) : Prop where
  regs : BaseRegs adj.length ts.length ts₀ ds₀ es₀ g₀ s
  m_eq : s.regs m = edgeCount adj
  fr_eq : s.regs fr = tgtAddr g₀ adj.length ts.length + e
  targets : ∀ q, q < e → ∀ (hq : q < adj.flatten.length),
    s.mem (tgtAddr g₀ adj.length ts.length + q) = adj.flatten[q]
  frame : MemUnchangedOutside m₂ s.mem (tgtAddr g₀ adj.length ts.length)
    (g₀ + graphSize adj.length ts.length (edgeCount adj))

private theorem targets_step {w ts₀ ds₀ es₀ g₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₂ : ℕ → ℕ} (htgt : Block.HoldsList es₀ adj.flatten m₂)
    (hes_disj : es₀ + edgeCount adj ≤ g₀)
    (hfit : Fits w (g₀ + graphSize adj.length ts.length (edgeCount adj)))
    {s : Data 14} (hs : TgtInv adj ts ts₀ ds₀ es₀ g₀ m₂ (s.regs idx) s)
    (hlt : s.regs idx < edgeCount adj) :
    ∃ z, ExecWithin w targetsBody s z 5 ∧
      TgtInv adj ts ts₀ ds₀ es₀ g₀ m₂ (s.regs idx + 1) z ∧ z.regs idx = s.regs idx + 1 := by
  set e := s.regs idx with he_def
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have he_flat : e < adj.flatten.length := by rw [length_flatten_eq_edgeCount]; exact hlt
  have hread : s.mem (es₀ + e) = adj.flatten[e] := by
    rw [hs.frame.eq_of_lt (by unfold tgtAddr; omega)]; exact htgt.get e he_flat
  have hf_e : Fits w (es₀ + e) := hfit.of_le (by omega)
  have hf_fr1 : Fits w (tgtAddr g₀ adj.length ts.length + e + 1) :=
    hfit.of_le (by unfold tgtAddr; omega)
  have hf_e1 : Fits w (e + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold targetsBody
  wram_exec [← he_def, hs.regs.tgtSrc_eq, hs.regs.one_eq, hs.fr_eq, hread, hf_e, hf_fr1, hf_e1]
  refine ⟨⟨⟨by wram_simp [hs.regs.n_eq], by wram_simp [hs.regs.k_eq],
    by wram_simp [hs.regs.termSrc_eq], by wram_simp [hs.regs.degSrc_eq],
    by wram_simp [hs.regs.tgtSrc_eq], by wram_simp [hs.regs.g_eq],
    by wram_simp [hs.regs.zero_eq], by wram_simp [hs.regs.one_eq]⟩,
    by wram_simp [hs.m_eq], by wram_simp; omega, ?_, ?_⟩, by wram_simp⟩
  · intro q hq hqflat
    simp only [Data.set, Data.write]
    by_cases hqe : q = e
    · subst hqe; rw [Function.update_self]
    · rw [Function.update_of_ne (show tgtAddr g₀ adj.length ts.length + q ≠
        tgtAddr g₀ adj.length ts.length + e by omega)]
      exact hs.targets q (by omega) hqflat
  · wram_simp
    exact hs.frame.update (by omega) (by unfold tgtAddr; omega)

private theorem targetsPhase_exec {w ts₀ ds₀ es₀ g₀ : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {m₀ : ℕ → ℕ} (htgt : Block.HoldsList es₀ adj.flatten m₀)
    (hes_disj : es₀ + edgeCount adj ≤ g₀)
    (hfit : Fits w (g₀ + graphSize adj.length ts.length (edgeCount adj)))
    {d₂ : Data 14} (hregs : BaseRegs adj.length ts.length ts₀ ds₀ es₀ g₀ d₂)
    (hm : d₂.regs m = edgeCount adj) (hfr : d₂.regs fr = tgtAddr g₀ adj.length ts.length)
    (hframe2 : MemUnchangedOutside m₀ d₂.mem g₀ (tgtAddr g₀ adj.length ts.length)) :
    ∃ y, ExecWithin w targetsPhase d₂ y (7 * edgeCount adj + 3) ∧
      TgtInv adj ts ts₀ ds₀ es₀ g₀ d₂.mem (edgeCount adj) y := by
  have htgt2 : Block.HoldsList es₀ adj.flatten d₂.mem :=
    holdsList_of_memUnchangedOutside_left htgt hframe2 (by rw [length_flatten_eq_edgeCount]; omega)
  refine WP.exists_execWithin ?_
  unfold targetsPhase
  wram_exec
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := edgeCount adj) (T := 5)
    (index := idx) (limit := m) (body := targetsBody)
    (TgtInv adj ts ts₀ ds₀ es₀ g₀ d₂.mem) (fun _ hs => hs.m_eq)
    (fun _ hs hlt => targets_step htgt2 hes_disj hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _) ?_) fun y ⟨hy, _⟩ => ⟨by wram_simp; omega, hy⟩
  exact ⟨⟨by wram_simp [hregs.n_eq], by wram_simp [hregs.k_eq],
    by wram_simp [hregs.termSrc_eq], by wram_simp [hregs.degSrc_eq],
    by wram_simp [hregs.tgtSrc_eq], by wram_simp [hregs.g_eq],
    by wram_simp [hregs.zero_eq], by wram_simp [hregs.one_eq]⟩,
    by wram_simp [hm], by wram_simp [hfr], fun _ hi => by wram_simp at hi,
    by wram_simp; exact MemUnchangedOutside.refl d₂.mem _ _⟩

/-- `BuildGraph.program` builds `HoldsGraph y.mem (x.regs fr) adj ts` at the frontier in
`9 * ts.length + 8 * adj.length + 7 * edgeCount adj + 25` instructions. -/
theorem exec {w : ℕ} {adj : List (List ℕ)} {ts : List ℕ} (x : Data 14)
    (hn : x.regs n = adj.length) (hk : x.regs k = ts.length)
    (hterm : Block.HoldsList (x.regs termSrc) ts x.mem)
    (hdeg : Block.HoldsList (x.regs degSrc) (adj.map List.length) x.mem)
    (htgt : Block.HoldsList (x.regs tgtSrc) adj.flatten x.mem)
    (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hts_disj : x.regs termSrc + ts.length ≤ x.regs fr)
    (hds_disj : x.regs degSrc + adj.length ≤ x.regs fr)
    (hes_disj : x.regs tgtSrc + edgeCount adj ≤ x.regs fr)
    (hzero : ZeroAbove x.mem (x.regs fr))
    (hfit : Fits w (x.regs fr + graphSize adj.length ts.length (edgeCount adj))) :
    ∃ y, ExecWithin w program x y (9 * ts.length + 8 * adj.length + 7 * edgeCount adj + 25) ∧
      Spec x y adj ts := by
  obtain ⟨d₁, hd₁, hT⟩ := termsPhase_exec x hn hk hterm hts_lt hts_disj hzero hfit
  obtain ⟨d₂, hd₂, hregs2, hm2, hfr2, hmem_m, hoffs2, hbel2, hframe2⟩ :=
    offsetsPhase_exec hdeg hds_disj hfit hT
  obtain ⟨y, hy, hY⟩ := targetsPhase_exec htgt hes_disj hfit hregs2 hm2 hfr2 hframe2
  have hgs : graphSize adj.length ts.length (edgeCount adj) =
      4 + ts.length + 2 * adj.length + edgeCount adj := rfl
  have hframe_all : MemUnchangedOutside x.mem y.mem (x.regs fr)
      (x.regs fr + graphSize adj.length ts.length (edgeCount adj)) :=
    hframe2.trans_adj hY.frame (by unfold tgtAddr; omega) (by unfold tgtAddr; omega)
  have hbel_y : ∀ a, a ≠ x.regs fr + 2 → a < offAddr (x.regs fr) adj.length ts.length →
      y.mem a = d₁.mem a := fun a ha hlt =>
    (hY.frame.eq_of_lt (by unfold offAddr at hlt; unfold tgtAddr; omega)).trans (hbel2 a ha hlt)
  refine ⟨y, (hd₁.seq (hd₂.seq hy)).mono (by omega), ⟨?_, hY.regs.g_eq, hY.m_eq,
    by rw [hY.fr_eq]; unfold tgtAddr; omega, hY.regs.n_eq, hY.regs.k_eq, hY.regs.termSrc_eq,
    hY.regs.degSrc_eq, hY.regs.tgtSrc_eq, hframe_all,
    hzero.of_frontier_step hframe_all (by omega)⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbel_y _ (by omega) (by unfold offAddr; omega)]; exact hT.header_n
  · rw [hbel_y _ (by omega) (by unfold offAddr; omega)]; exact hT.header_k
  · rw [hY.frame.eq_of_lt (by unfold tgtAddr; omega)]; exact hmem_m
  · intro i hi
    rw [hbel_y _ (by unfold termAddr; omega) (by unfold termAddr offAddr; omega)]
    exact hT.terms i hi hi
  · intro u hu
    rw [hbel_y _ (by unfold isTermAddr; omega) (by unfold isTermAddr offAddr; omega)]
    simpa only [List.take_length] using hT.isTerm u hu
  · intro u hu
    rw [hY.frame.eq_of_lt (by unfold offAddr tgtAddr; omega)]
    exact hoffs2 u hu
  · intro e he
    exact hY.targets e (by rw [← length_flatten_eq_edgeCount]; exact he) he

end BuildGraph

end Papers.arxiv_2608_30945.RAM.IO
