/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.Defs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Index-array builder and compacted CSR graph builder for safe-edge removal

This file implements two flow-free word-RAM subroutines over a held `GLWState`
(`RAM.Weighted.HoldsState`):

* `BuildIndexArrays`: given a held state `S`, allocates `aliveIdx[0 .. n - 1]`,
  `termIdx[0 .. n - 1]`, and `nonterm[0 .. ntLen - 1]` at the frontier `fr` in
  `14 * S.alive.length + 7 * S.terminals.length + 29` instructions.
* `BuildCompactGraph`: given a held state `S`, `aliveIdx`, and an arc `(delA, delB)` (with
  `delA = S.adj.length` to delete no arc), constructs a contiguous `HoldsGraph` of
  `(compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive, compactTerminals S.alive S.terminals)`
  at the frontier `fr` in `11 * S.terminals.length + 13 * S.alive.length + 20 * numEdges S.adj + 45`
  instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## `BuildIndexArrays`: `aliveIdx`, `termIdx`, and `S.nonterminals` -/

namespace BuildIndexArrays

/-- Input: header address `st` of `HoldsState` (preserved). -/
abbrev rSt : Fin 16 := 0
/-- Input/output frontier address `fr`. -/
abbrev rFr : Fin 16 := 1
/-- Output: base address of `S.nonterminals`. -/
abbrev rNtBase : Fin 16 := 2
/-- Output: length `S.nonterminals.length`. -/
abbrev rNtLen : Fin 16 := 3
/-- Output: base address of `aliveIdx[0 .. n - 1]`. -/
abbrev rAliveIdx : Fin 16 := 4
/-- Output: base address of `termIdx[0 .. n - 1]`. -/
abbrev rTermIdx : Fin 16 := 5
/-- Constant `0`. -/
abbrev rZero : Fin 16 := 6
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 7
/-- Vertex count `n = S.adj.length`. -/
abbrev rN : Fin 16 := 8
/-- Loop bound. -/
abbrev rLim : Fin 16 := 9
/-- Source array base pointer. -/
abbrev rSrc : Fin 16 := 10
/-- Base pointer of `isTerm` flag array. -/
abbrev rIsTerm : Fin 16 := 11
/-- Loop index. -/
abbrev rIdx : Fin 16 := 12
/-- Loaded vertex `v` or `t`. -/
abbrev rVal : Fin 16 := 13
/-- Scratch address register. -/
abbrev rAddr : Fin 16 := 14
/-- Scratch terminal-flag register. -/
abbrev rFlag : Fin 16 := 15

/-- Loop 1 body: record `aliveIdx[v] = i` and append `v` to `nonterm` if `isTerm[v] = 0`. -/
@[expose] def aliveBody : Code .standard 16 := ram[
  rAddr ← rSrc + rIdx;
  rVal ← *rAddr;
  rAddr ← rAliveIdx + rVal;
  *rAddr ← rIdx;
  rAddr ← rIsTerm + rVal;
  rFlag ← *rAddr;
  if rFlag = rZero then [
    rAddr ← rNtBase + rNtLen;
    *rAddr ← rVal;
    rNtLen ← rNtLen + rOne
  ] else [
    rNtLen ← rNtLen
  ];
  rIdx ← rIdx + rOne ]

/-- Loop 2 body: record `termIdx[t] = j`. -/
@[expose] def termBody : Code .standard 16 := ram[
  rAddr ← rSrc + rIdx;
  rVal ← *rAddr;
  rAddr ← rTermIdx + rVal;
  *rAddr ← rIdx;
  rIdx ← rIdx + rOne ]

/-- Full routine building `aliveIdx`, `termIdx`, and `S.nonterminals` at the frontier `fr`. -/
@[expose] def program : Code .standard 16 := ram[
  rZero ← #0;
  rOne ← #1;
  rN ← *rSt;
  rAliveIdx ← rFr;
  rTermIdx ← rAliveIdx + rN;
  rNtBase ← rTermIdx + rN;
  rNtLen ← #0;
  rAddr ← #2;
  rAddr ← rSt + rAddr;
  rLim ← *rAddr;
  rAddr ← #3;
  rAddr ← rSt + rAddr;
  rSrc ← *rAddr;
  rAddr ← #7;
  rAddr ← rSt + rAddr;
  rIsTerm ← *rAddr;
  rIdx ← #0;
  while rIdx < rLim do [ ⟪aliveBody⟫ ];
  rAddr ← #5;
  rAddr ← rSt + rAddr;
  rLim ← *rAddr;
  rAddr ← #6;
  rAddr ← rSt + rAddr;
  rSrc ← *rAddr;
  rIdx ← #0;
  while rIdx < rLim do [ ⟪termBody⟫ ];
  rFr ← rNtBase + rNtLen ]

/-- `BuildIndexArrays.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `BuildIndexArrays.program`. -/
structure Spec (x y : Data 16) (S : Algorithm.GLWState) : Prop where
  /-- `rSt` is preserved. -/
  st_eq : y.regs rSt = x.regs rSt
  /-- `rAliveIdx` holds the initial frontier `fr`. -/
  alive_idx_eq : y.regs rAliveIdx = x.regs rFr
  /-- `rTermIdx` holds `fr + n`. -/
  term_idx_eq : y.regs rTermIdx = x.regs rFr + S.adj.length
  /-- `rNtBase` holds `fr + 2 * n`. -/
  nt_base_eq : y.regs rNtBase = x.regs rFr + 2 * S.adj.length
  /-- `rNtLen` holds `S.nonterminals.length`. -/
  nt_len_eq : y.regs rNtLen = S.nonterminals.length
  /-- Frontier advances to `fr + 2 * n + S.nonterminals.length`. -/
  fr_eq : y.regs rFr = x.regs rFr + 2 * S.adj.length + S.nonterminals.length
  /-- `aliveIdx[v] = S.alive.idxOf v` for every `v ∈ S.alive`. -/
  alive_idx_val : ∀ v ∈ S.alive, y.mem (y.regs rAliveIdx + v) = S.alive.idxOf v
  /-- `termIdx[t] = S.terminals.idxOf t` for every `t ∈ S.terminals`. -/
  term_idx_val : ∀ t ∈ S.terminals, y.mem (y.regs rTermIdx + t) = S.terminals.idxOf t
  /-- `S.nonterminals` is stored contiguously at `rNtBase`. -/
  nonterms : Block.HoldsList (y.regs rNtBase) S.nonterminals y.mem
  /-- Memory outside `[fr, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr)
  /-- Frontier zero invariant is preserved. -/
  zero_above : ZeroAbove y.mem (y.regs rFr)

/-- Loop invariant for scanning `S.alive` to fill `aliveIdx` and extract `S.nonterminals`. -/
private structure AliveInv (st f₀ : ℕ) (S : Algorithm.GLWState) (m₀ : ℕ → ℕ)
    (i : ℕ) (s : Data 16) : Prop where
  st_eq : s.regs rSt = st
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  n_eq : s.regs rN = S.adj.length
  lim_eq : s.regs rLim = S.alive.length
  src_eq : s.regs rSrc = aliveBase st
  is_term_eq : s.regs rIsTerm = isTermBase st S.adj.length
  alive_idx_eq : s.regs rAliveIdx = f₀
  term_idx_eq : s.regs rTermIdx = f₀ + S.adj.length
  nt_base_eq : s.regs rNtBase = f₀ + 2 * S.adj.length
  nt_len_eq : s.regs rNtLen = ((S.alive.take i).filter (· ∉ S.terminals)).length
  alive_idx_vals : ∀ j, j < i → (hjl : j < S.alive.length) → s.mem (f₀ + S.alive[j]) = j
  nonterms : Block.HoldsList (f₀ + 2 * S.adj.length)
    ((S.alive.take i).filter (· ∉ S.terminals)) s.mem
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 * S.adj.length + S.nonterminals.length)

/-- The number of elements satisfying `p` in `l.take i` is at most `i`. -/
private theorem length_filter_take_le (l : List ℕ) (p : ℕ → Bool) (i : ℕ) :
    ((l.take i).filter p).length ≤ (l.filter p).length := by
  have hsplit : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  conv_rhs => rw [hsplit]
  rw [List.filter_append, List.length_append]
  omega

/-- Helper: updates the `aliveIdx_vals` invariant after writing `i` at `f₀ + S.alive[i]`. -/
private theorem aliveIdx_vals_step {f₀ i : ℕ} {S : Algorithm.GLWState} {mem : ℕ → ℕ}
    (hwf : StateWellFormed S) (hlt : i < S.alive.length)
    (hprev : ∀ j < i, (hj : j < S.alive.length) → mem (f₀ + S.alive[j]) = j) :
    ∀ j < i + 1, (hj : j < S.alive.length) →
      Function.update mem (f₀ + S.alive[i]) i (f₀ + S.alive[j]) = j := by
  intro j hj hjl
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]
  · have hne_v : S.alive[j] ≠ S.alive[i] :=
      fun heq => hji ((List.Nodup.getElem_inj_iff hwf.alive_nodup).mp heq)
    rw [Function.update_of_ne (by omega)]
    exact hprev j (by omega) hjl

/-- Helper: re-establishes `AliveInv` on the non-terminal branch of `aliveBody`. -/
private theorem alive_step_nonterm {st f₀ i : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    {s : Data 16} (hwf : StateWellFormed S) (hs : AliveInv st f₀ S m₀ i s)
    (hlt : i < S.alive.length) (hv_nt : S.alive[i] ∉ S.terminals) :
    let v := S.alive[i]
    let pref := (S.alive.take i).filter (· ∉ S.terminals)
    let z := ((((((((s.set rAddr (aliveBase st + i)).set rVal v).set rAddr (f₀ + v)).write
      (f₀ + v) i).set rAddr (isTermBase st S.adj.length + v)).set rFlag 0).set
      rAddr (f₀ + 2 * S.adj.length + pref.length)).write (f₀ + 2 * S.adj.length + pref.length)
      v).set rNtLen (pref.length + 1) |>.set rIdx (i + 1)
    AliveInv st f₀ S m₀ (i + 1) z ∧ z.regs rIdx = i + 1 := by
  intro v pref z
  have hv_lt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hlt)
  have htake : S.alive.take (i + 1) = S.alive.take i ++ [v] :=
    List.take_succ_eq_append_getElem hlt
  have hfilt : (S.alive.take (i + 1)).filter (· ∉ S.terminals) = pref ++ [v] := by
    simp only [htake, List.filter_append, List.filter_cons, v, decide_eq_true hv_nt, ↓reduceIte,
      List.filter_nil, pref]
  have hpref_lt : pref.length < S.nonterminals.length := by
    have h2 := length_filter_take_le S.alive (· ∉ S.terminals) (i + 1)
    rw [hfilt, List.length_append, List.length_singleton] at h2
    unfold Algorithm.GLWState.nonterminals; omega
  refine ⟨⟨by wram_simp [z, hs.st_eq], by wram_simp [z, hs.zero_eq], by wram_simp [z, hs.one_eq],
    by wram_simp [z, hs.n_eq], by wram_simp [z, hs.lim_eq], by wram_simp [z, hs.src_eq],
    by wram_simp [z, hs.is_term_eq], by wram_simp [z, hs.alive_idx_eq],
    by wram_simp [z, hs.term_idx_eq], by wram_simp [z, hs.nt_base_eq],
    by wram_simp [z, hfilt, List.length_append, List.length_singleton],
    fun j hj hjl => by
      dsimp only [z]; simp only [Data.set, Data.write]
      rw [Function.update_of_ne (show f₀ + S.alive[j] ≠ f₀ + 2 * S.adj.length + pref.length by
        have := hwf.alive_lt S.alive[j] (List.getElem_mem hjl); omega)]
      exact aliveIdx_vals_step hwf hlt hs.alive_idx_vals j hj hjl, ?_,
    by dsimp only [z]; wram_simp
       exact (hs.frame.update (by omega) (by omega)).update (by omega) (by omega)⟩,
    by wram_simp [z]⟩
  rw [hfilt, Block.holdsList_append_iff]
  exact ⟨hs.nonterms.frame fun a ha1 ha2 => by
      dsimp only [z]; simp only [Data.set, Data.write]
      rw [Function.update_of_ne (by dsimp only [pref] at ha2 ⊢; omega),
        Function.update_of_ne (by omega : a ≠ f₀ + v)],
    Block.holdsList_cons_iff.mpr ⟨by
      dsimp only [z, pref]; simp only [Data.set, Data.write, Function.update_self],
      Block.holdsList_nil _ _⟩⟩

/-- Helper: re-establishes `AliveInv` on the terminal branch of `aliveBody`. -/
private theorem alive_step_term {st f₀ i : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    {s : Data 16} (hwf : StateWellFormed S) (hs : AliveInv st f₀ S m₀ i s)
    (hlt : i < S.alive.length) (hv_t : S.alive[i] ∈ S.terminals) :
    let v := S.alive[i]
    let pref := (S.alive.take i).filter (· ∉ S.terminals)
    let z := ((((((s.set rAddr (aliveBase st + i)).set rVal v).set rAddr (f₀ + v)).write
      (f₀ + v) i).set rAddr (isTermBase st S.adj.length + v)).set rFlag 1).set
      rNtLen pref.length |>.set rIdx (i + 1)
    AliveInv st f₀ S m₀ (i + 1) z ∧ z.regs rIdx = i + 1 := by
  intro v pref z
  have hv_lt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hlt)
  have htake : S.alive.take (i + 1) = S.alive.take i ++ [v] :=
    List.take_succ_eq_append_getElem hlt
  have hfilt : (S.alive.take (i + 1)).filter (· ∉ S.terminals) = pref := by
    simp only [htake, List.filter_append, List.filter_cons, v, decide_eq_false (not_not.mpr hv_t),
      Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, pref]
  exact ⟨⟨by wram_simp [z, hs.st_eq], by wram_simp [z, hs.zero_eq], by wram_simp [z, hs.one_eq],
    by wram_simp [z, hs.n_eq], by wram_simp [z, hs.lim_eq], by wram_simp [z, hs.src_eq],
    by wram_simp [z, hs.is_term_eq], by wram_simp [z, hs.alive_idx_eq],
    by wram_simp [z, hs.term_idx_eq], by wram_simp [z, hs.nt_base_eq],
    by wram_simp [z, hfilt],
    fun j hj hjl => by
      dsimp only [z]; simp only [Data.set, Data.write]
      exact aliveIdx_vals_step hwf hlt hs.alive_idx_vals j hj hjl,
    by rw [hfilt]; exact hs.nonterms.frame fun a ha1 _ => by
         dsimp only [z]; simp only [Data.set, Data.write]
         rw [Function.update_of_ne (by omega : a ≠ f₀ + v)],
    by dsimp only [z]; wram_simp; exact hs.frame.update (by omega) (by omega)⟩, by wram_simp [z]⟩

/-- One iteration of `aliveBody`: records `aliveIdx[v] = i` and appends `v` to `nonterms` if
`v ∉ S.terminals`. -/
private theorem alive_step {w st ℓ capE f₀ : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hS : HoldsState m₀ st ℓ capE f₀ S)
    (hfit : Fits w (f₀ + 2 * S.adj.length + S.nonterminals.length))
    {s : Data 16} (hs : AliveInv st f₀ S m₀ (s.regs rIdx) s) (hlt : s.regs rIdx < S.alive.length) :
    ∃ z, ExecWithin w aliveBody s z 12 ∧ AliveInv st f₀ S m₀ (s.regs rIdx + 1) z ∧
      z.regs rIdx = s.regs rIdx + 1 := by
  set i := s.regs rIdx with hi_def; set v := S.alive[i] with hv_def
  have hv_lt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hlt)
  have hse : stateEnd st S.adj.length capE ≤ f₀ := hS.state_end_le
  have hv_read : s.mem (aliveBase st + i) = v := by
    rw [hs.frame.eq_of_lt (by unfold aliveBase stateEnd at *; have := hwf.alive_length_le; omega)]
    exact hS.alive.get i hlt
  have hflag_read : s.mem (isTermBase st S.adj.length + v) = if v ∈ S.terminals then 1 else 0 := by
    rw [hs.frame.eq_of_lt (by unfold isTermBase stateEnd at *; omega)]
    exact hS.is_term v hv_lt
  have hpref_le : ((S.alive.take i).filter (· ∉ S.terminals)).length ≤ S.nonterminals.length :=
    length_filter_take_le S.alive (· ∉ S.terminals) i
  have hne_it : isTermBase st S.adj.length + v ≠ f₀ + v := by
    unfold isTermBase stateEnd at *; omega
  refine WP.exists_execWithin ?_; unfold aliveBody
  wram_exec [← hi_def, hs.src_eq, hs.alive_idx_eq, hs.is_term_eq, hs.zero_eq, hs.one_eq,
    hs.nt_base_eq, hs.nt_len_eq, hv_read, hflag_read,
    hfit.of_le (u := aliveBase st + i)
      (by unfold aliveBase stateEnd at *; have := hwf.alive_length_le; omega),
    hfit.of_le (u := f₀ + v) (by omega),
    hfit.of_le (u := isTermBase st S.adj.length + v) (by unfold isTermBase stateEnd at *; omega),
    hfit.of_le (u := i + 1) (by have := hwf.alive_length_le; omega), hne_it]
  · have hv_nt : v ∉ S.terminals := fun hm => by
      have hc : (if v ∈ S.terminals then 1 else 0) = 0 := ‹_›
      simp only [hm, ↓reduceIte, one_ne_zero] at hc
    simpa only [hv_nt, ↓reduceIte] using alive_step_nonterm hwf hs hlt hv_nt
  · have hv_t : v ∈ S.terminals := by
      have hc : (if v ∈ S.terminals then 1 else 0) ≠ 0 := ‹_›
      by_contra hnt; simp only [hnt, ↓reduceIte, ne_eq, not_true_eq_false] at hc
    simpa only [hv_t, ↓reduceIte] using alive_step_term hwf hs hlt hv_t

/-- Loop invariant for scanning `S.terminals` to populate the `termIdx` position table. -/
private structure TermInv (st f₀ : ℕ) (S : Algorithm.GLWState) (m₀ : ℕ → ℕ)
    (j : ℕ) (s : Data 16) : Prop where
  st_eq : s.regs rSt = st
  one_eq : s.regs rOne = 1
  lim_eq : s.regs rLim = S.terminals.length
  src_eq : s.regs rSrc = termBase st S.adj.length
  alive_idx_eq : s.regs rAliveIdx = f₀
  term_idx_eq : s.regs rTermIdx = f₀ + S.adj.length
  nt_base_eq : s.regs rNtBase = f₀ + 2 * S.adj.length
  nt_len_eq : s.regs rNtLen = S.nonterminals.length
  alive_idx_vals : ∀ i (hi : i < S.alive.length), s.mem (f₀ + S.alive[i]) = i
  term_idx_vals : ∀ i, i < j → (hil : i < S.terminals.length) →
    s.mem (f₀ + S.adj.length + S.terminals[i]) = i
  nonterms : Block.HoldsList (f₀ + 2 * S.adj.length) S.nonterminals s.mem
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 * S.adj.length + S.nonterminals.length)

/-- One iteration of the terminal-index loop writes `termIdx[S.terminals[j]] = j`. -/
private theorem term_step {w st ℓ capE f₀ : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hS : HoldsState m₀ st ℓ capE f₀ S)
    (hfit : Fits w (f₀ + 2 * S.adj.length + S.nonterminals.length))
    {s : Data 16} (hs : TermInv st f₀ S m₀ (s.regs rIdx) s)
    (hlt : s.regs rIdx < S.terminals.length) :
    ∃ z, ExecWithin w termBody s z 5 ∧ TermInv st f₀ S m₀ (s.regs rIdx + 1) z ∧
      z.regs rIdx = s.regs rIdx + 1 := by
  set j := s.regs rIdx with hj_def
  set t := S.terminals[j] with ht_def
  have ht_lt : t < S.adj.length := hwf.terminals_lt t (List.getElem_mem hlt)
  have hse : stateEnd st S.adj.length capE ≤ f₀ := hS.state_end_le
  have ht_read : s.mem (termBase st S.adj.length + j) = t := by
    rw [hs.frame.eq_of_lt (by
      unfold termBase stateEnd at *; have := hwf.terminals_length_le; omega)]
    exact hS.terms.get j hlt
  have hf_src : Fits w (termBase st S.adj.length + j) :=
    hfit.of_le (by unfold termBase stateEnd at *; have := hwf.terminals_length_le; omega)
  have hf_ti : Fits w (f₀ + S.adj.length + t) := hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by have := hwf.terminals_length_le; omega)
  refine WP.exists_execWithin ?_
  unfold termBody
  wram_exec [← hj_def, hs.src_eq, hs.term_idx_eq, hs.one_eq, ht_read, hf_src, hf_ti, hf_j1]
  refine ⟨⟨by wram_simp [hs.st_eq], by wram_simp [hs.one_eq], by wram_simp [hs.lim_eq],
    by wram_simp [hs.src_eq], by wram_simp [hs.alive_idx_eq], by wram_simp [hs.term_idx_eq],
    by wram_simp [hs.nt_base_eq], by wram_simp [hs.nt_len_eq], ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · intro i hi
    have hlt_a := hwf.alive_lt S.alive[i] (List.getElem_mem hi)
    simp only [Data.set, Data.write,
      Function.update_of_ne (by omega : f₀ + S.alive[i] ≠ f₀ + S.adj.length + t)]
    exact hs.alive_idx_vals i hi
  · intro i hi hil
    simp only [Data.set, Data.write]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · have hne : S.terminals[i] ≠ t :=
        fun heq => hij ((List.Nodup.getElem_inj_iff hwf.terminals_nodup).mp heq)
      rw [Function.update_of_ne (by omega)]
      exact hs.term_idx_vals i (by omega) hil
  · exact hs.nonterms.frame fun a ha1 _ => by
      simp only [Data.set, Data.write,
        Function.update_of_ne (by omega : a ≠ f₀ + S.adj.length + t)]
  · wram_simp
    exact hs.frame.update (by omega) (by omega)

/-- Helper: assembles `BuildIndexArrays.Spec` from the final `TermInv` state and frontier update. -/
private theorem spec_of_termInv {st ℓ capE : ℕ} {S : Algorithm.GLWState} {x z : Data 16}
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S) (hst : x.regs rSt = st)
    (hz : TermInv st (x.regs rFr) S x.mem S.terminals.length z) :
    Spec x (z.set rFr (x.regs rFr + 2 * S.adj.length + S.nonterminals.length)) S := by
  refine ⟨by wram_simp [hz.st_eq, hst], by wram_simp [hz.alive_idx_eq],
    by wram_simp [hz.term_idx_eq], by wram_simp [hz.nt_base_eq],
    by wram_simp [hz.nt_len_eq], by wram_simp, ?_, ?_,
    by wram_simp [hz.nt_base_eq]; exact hz.nonterms, by wram_simp; exact hz.frame, ?_⟩
  · intro v hv
    have hi := List.idxOf_lt_length_of_mem hv
    have hval := hz.alive_idx_vals (S.alive.idxOf v) hi
    rw [List.getElem_idxOf hi] at hval
    wram_simp [hz.alive_idx_eq, hval]
  · intro t ht
    have hi := List.idxOf_lt_length_of_mem ht
    have hval := hz.term_idx_vals (S.terminals.idxOf t) hi hi
    rw [List.getElem_idxOf hi] at hval
    wram_simp [hz.term_idx_eq, hval]
  · intro a ha
    wram_simp at ha ⊢
    rw [hz.frame.eq_of_ge ha]
    exact hS.zero_above a (by omega)

/-- `BuildIndexArrays.program` builds `aliveIdx`, `termIdx`, and `S.nonterminals` at `fr` in
`14 * S.alive.length + 7 * S.terminals.length + 29` instructions. -/
theorem exec {w st ℓ capE : ℕ} {S : Algorithm.GLWState} (x : Data 16)
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hst : x.regs rSt = st)
    (hfit : Fits w (x.regs rFr + 2 * S.adj.length + S.nonterminals.length)) :
    ∃ y, ExecWithin w program x y (14 * S.alive.length + 7 * S.terminals.length + 29) ∧
      Spec x y S := by
  set f₀ := x.regs rFr with hf₀_def
  have hse : stateEnd st S.adj.length capE ≤ f₀ := hS.state_end_le
  have hf16 : Fits w (st + 16) := hfit.of_le (by unfold stateEnd at hse; omega)
  have hf_n : Fits w (f₀ + S.adj.length) := hfit.of_le (by omega)
  have hf_2n : Fits w (f₀ + S.adj.length + S.adj.length) := hfit.of_le (by omega)
  have hN : x.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq
  refine WP.exists_execWithin ?_; unfold program
  wram_exec [hst, ← hf₀_def, hf16, hf_n, hf_2n, hN, hS.header.alive_len_eq,
    hS.header.alive_ptr_eq, hS.header.is_term_ptr_eq]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := S.alive.length) (T := 12)
    (index := rIdx) (limit := rLim) (body := aliveBody) (AliveInv st f₀ S x.mem)
    (fun _ hs => hs.lim_eq) (fun _ hs hlt => alive_step hwf hS hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hst], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega,
      by wram_simp [List.take_zero, List.filter_nil, List.length_nil],
      fun _ hi => by wram_simp at hi,
      by wram_simp [List.take_zero, List.filter_nil, Block.holdsList_nil],
      by wram_simp; exact MemUnchangedOutside.refl x.mem _ _⟩) fun u ⟨hu, _⟩ => ?_
  have hnt_full : (S.alive.take S.alive.length).filter (· ∉ S.terminals) = S.nonterminals := by
    rw [List.take_length]; rfl
  have hK : u.mem (st + 5) = S.terminals.length := by
    rw [hu.frame.eq_of_lt (by unfold stateEnd at hse; omega)]; exact hS.header.k_eq
  have hTp : u.mem (st + 6) = termBase st S.adj.length := by
    rw [hu.frame.eq_of_lt (by unfold stateEnd at hse; omega)]; exact hS.header.term_ptr_eq
  wram_exec [hu.st_eq, hf16, hK, hTp]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := S.terminals.length) (T := 5)
    (index := rIdx) (limit := rLim) (body := termBody) (TermInv st f₀ S x.mem)
    (fun _ hs => hs.lim_eq) (fun _ hs hlt => term_step hwf hS hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hu.st_eq], by wram_simp [hu.one_eq], by wram_simp, by wram_simp,
      by wram_simp [hu.alive_idx_eq], by wram_simp [hu.term_idx_eq], by wram_simp [hu.nt_base_eq],
      by wram_simp [hu.nt_len_eq, hnt_full], fun i hi => hu.alive_idx_vals i hi hi,
      fun _ hi => by wram_simp at hi, hnt_full ▸ hu.nonterms, hu.frame⟩) fun z ⟨hz, _⟩ => ?_
  wram_exec [hz.nt_base_eq, hz.nt_len_eq, hfit]
  exact spec_of_termInv hS hst hz

end BuildIndexArrays

/-! ## `BuildCompactGraph`: compacted CSR `HoldsGraph` for `G` or `G ∖ (delA, delB)` -/

namespace BuildCompactGraph

/-- Input: header address `st` of `HoldsState` (preserved). -/
abbrev rSt : Fin 24 := 0
/-- Input: base address of `aliveIdx[0 .. n - 1]` (preserved). -/
abbrev rAliveIdx : Fin 24 := 1
/-- Input: arc tail `delA` (`S.adj.length` to delete no arc, preserved). -/
abbrev rDelA : Fin 24 := 2
/-- Input: arc head `delB` (preserved). -/
abbrev rDelB : Fin 24 := 3
/-- Input/output frontier address `fr`. -/
abbrev rFr : Fin 24 := 4
/-- Output: base address `g` (initial `fr`) of the built `HoldsGraph`. -/
abbrev rG : Fin 24 := 5
/-- Constant `0`. -/
abbrev rZero : Fin 24 := 6
/-- Constant `1`. -/
abbrev rOne : Fin 24 := 7
/-- Compacted vertex count `n' = S.alive.length`. -/
abbrev rAliveLen : Fin 24 := 8
/-- Terminal count `k = S.terminals.length`. -/
abbrev rK : Fin 24 := 9
/-- Base pointer of `S.alive`. -/
abbrev rAlivePtr : Fin 24 := 10
/-- Base pointer of CSR `off`. -/
abbrev rOffPtr : Fin 24 := 11
/-- Base pointer of CSR `edge`. -/
abbrev rEdgePtr : Fin 24 := 12
/-- Destination CSR `offsets` base (`offAddr g n' k`). -/
abbrev rOffDst : Fin 24 := 13
/-- Destination CSR `targets` base (`tgtAddr g n' k`). -/
abbrev rTgtDst : Fin 24 := 14
/-- Loop index (`j` in term loop, `i` in vertex loop). -/
abbrev rIdx : Fin 24 := 15
/-- Running compacted edge count `curM`. -/
abbrev rCurM : Fin 24 := 16
/-- Current vertex `u` (or terminal `t`). -/
abbrev rU : Fin 24 := 17
/-- Inner edge cursor `p` (or `termAddr g` in term loop). -/
abbrev rP : Fin 24 := 18
/-- Inner edge upper bound `hi` (or `isTermAddr g k` in term loop). -/
abbrev rHi : Fin 24 := 19
/-- Loaded out-neighbour `w` (or `termBase st n` in term loop). -/
abbrev rW : Fin 24 := 20
/-- Flag `keep ∈ {0, 1}`. -/
abbrev rKeep : Fin 24 := 21
/-- Scratch address register. -/
abbrev rAddr : Fin 24 := 22
/-- Scratch value register. -/
abbrev rTmp : Fin 24 := 23

/-- Loop 1 body: copy compacted terminals `aliveIdx[ts[j]]` and set `isTerm` flags. -/
@[expose] def termBody : Code .standard 24 := ram[
  rAddr ← rW + rIdx;
  rU ← *rAddr;
  rAddr ← rAliveIdx + rU;
  rTmp ← *rAddr;
  rAddr ← rP + rIdx;
  *rAddr ← rTmp;
  rAddr ← rHi + rTmp;
  *rAddr ← rOne;
  rIdx ← rIdx + rOne ]

/-- Inner loop body of Loop 2: inspect edge `(u, w)` and emit `aliveIdx[w]` unless `(u, w) =
(delA, delB)`. -/
@[expose] def edgeBody : Code .standard 24 := ram[
  rAddr ← rEdgePtr + rP;
  rW ← *rAddr;
  rKeep ← #1;
  if rU = rDelA then [
    if rW = rDelB then [
      rKeep ← #0
    ] else [
      rKeep ← rKeep
    ]
  ] else [
    rKeep ← rKeep
  ];
  if rZero < rKeep then [
    rAddr ← rAliveIdx + rW;
    rTmp ← *rAddr;
    rAddr ← rTgtDst + rCurM;
    *rAddr ← rTmp;
    rCurM ← rCurM + rOne
  ] else [
    rCurM ← rCurM
  ];
  rP ← rP + rOne ]

/-- Outer loop body of Loop 2: scan outgoing edges of `alive[i]` and write `offsets[i + 1]`. -/
@[expose] def vertexBody : Code .standard 24 := ram[
  rAddr ← rAlivePtr + rIdx;
  rU ← *rAddr;
  rAddr ← rOffPtr + rU;
  rP ← *rAddr;
  rAddr ← rAddr + rOne;
  rHi ← *rAddr;
  while rP < rHi do [ ⟪edgeBody⟫ ];
  rIdx ← rIdx + rOne;
  rAddr ← rOffDst + rIdx;
  *rAddr ← rCurM ]

/-- Full routine building a compacted `HoldsGraph` of
`(compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive, compactTerminals S.alive S.terminals)`
at `fr`. -/
@[expose] def program : Code .standard 24 := ram[
  rZero ← #0;
  rOne ← #1;
  rG ← rFr;
  rAddr ← #2;
  rAddr ← rSt + rAddr;
  rAliveLen ← *rAddr;
  rAddr ← #3;
  rAddr ← rSt + rAddr;
  rAlivePtr ← *rAddr;
  rAddr ← #5;
  rAddr ← rSt + rAddr;
  rK ← *rAddr;
  rAddr ← #6;
  rAddr ← rSt + rAddr;
  rW ← *rAddr;
  rAddr ← #11;
  rAddr ← rSt + rAddr;
  rOffPtr ← *rAddr;
  rAddr ← #12;
  rAddr ← rSt + rAddr;
  rEdgePtr ← *rAddr;
  *rG ← rAliveLen;
  rAddr ← rG + rOne;
  *rAddr ← rK;
  rTmp ← #3;
  rP ← rG + rTmp;
  rHi ← rP + rK;
  rOffDst ← rHi + rAliveLen;
  rTgtDst ← rOffDst + rAliveLen;
  rTgtDst ← rTgtDst + rOne;
  rIdx ← #0;
  while rIdx < rK do [ ⟪termBody⟫ ];
  *rOffDst ← rZero;
  rCurM ← #0;
  rIdx ← #0;
  while rIdx < rAliveLen do [ ⟪vertexBody⟫ ];
  rTmp ← #2;
  rAddr ← rG + rTmp;
  *rAddr ← rCurM;
  rFr ← rTgtDst + rCurM ]

/-- `BuildCompactGraph.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `BuildCompactGraph.program`. -/
structure Spec (x y : Data 24) (S : Algorithm.GLWState) (delA delB : ℕ) : Prop where
  /-- `rSt` is preserved. -/
  st_eq : y.regs rSt = x.regs rSt
  /-- `rAliveIdx` is preserved. -/
  alive_idx_eq : y.regs rAliveIdx = x.regs rAliveIdx
  /-- `rDelA` is preserved. -/
  delA_eq : y.regs rDelA = delA
  /-- `rDelB` is preserved. -/
  delB_eq : y.regs rDelB = delB
  /-- `rG` holds the initial frontier `fr`. -/
  g_eq : y.regs rG = x.regs rFr
  /-- The new graph is held in `HoldsGraph` layout at `rG`. -/
  holdsGraph : HoldsGraph y.mem (y.regs rG)
    (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive)
    (compactTerminals S.alive S.terminals)
  /-- Frontier advances by `graphSize n' k m'`. -/
  fr_eq : y.regs rFr = x.regs rFr +
    graphSize S.alive.length S.terminals.length
      (edgeCount (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive))
  /-- Memory outside `[fr, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr)
  /-- Frontier zero invariant is preserved. -/
  zero_above : ZeroAbove y.mem (y.regs rFr)

/-- Row `u` of `deleteArc adj delA delB` erases `delB` when `u = delA` and stays unchanged
otherwise. -/
private theorem adj_row_deleteArc_getD {adj : List (List ℕ)} {u delA delB : ℕ}
    (hu : u < adj.length) :
    (Algorithm.deleteArc adj delA delB).getD u [] =
      if u = delA then adj[u].filter (· ≠ delB) else adj[u] := by
  unfold Algorithm.deleteArc
  have hu' : u < (adj.modify delA (fun row => row.filter (· ≠ delB))).length := by
    rw [List.length_modify]; exact hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some,
    List.getElem_modify]
  by_cases h : u = delA
  · subst h; simp only [↓reduceIte]
  · have h' : delA ≠ u := fun heq => h heq.symm
    simp only [h, h', ↓reduceIte]

/-- Total degree of the first `i` live vertices is bounded by `numEdges S.adj`. -/
private theorem sum_take_alive_deg_le {S : Algorithm.GLWState} (hS : IsValidWState S) (i : ℕ) :
    ((S.alive.take i).map fun u => (S.adj.getD u []).length).sum ≤ Algorithm.numEdges S.adj := by
  have h1 : ((S.alive.take i).map fun u => (S.adj.getD u []).length).sum ≤
      (S.alive.map fun u => (S.adj.getD u []).length).sum := by
    have hsp := (List.take_append_drop i S.alive).symm
    conv_rhs => rw [hsp]
    rw [List.map_append, List.sum_append]
    omega
  have h2 : (S.alive.map fun u => (S.adj.getD u []).length).sum =
      edgeCount (compactAdj S.adj S.alive) := by
    simp only [edgeCount, compactAdj, List.map_map, Function.comp_def, List.length_map]
  rw [h2, edgeCount_compactAdj hS.isLiveAdj hS.alive_nodup hS.alive_lt] at h1
  exact h1

/-- Fixed base registers (`0..14` except `rFr`) preserved across all loops of
`BuildCompactGraph`. -/
private structure BaseRegs (st aiBase delA delB g : ℕ) (S : Algorithm.GLWState)
    (s : Data 24) : Prop where
  st_eq : s.regs rSt = st
  alive_idx_eq : s.regs rAliveIdx = aiBase
  delA_eq : s.regs rDelA = delA
  delB_eq : s.regs rDelB = delB
  g_eq : s.regs rG = g
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  alive_len_eq : s.regs rAliveLen = S.alive.length
  k_eq : s.regs rK = S.terminals.length
  alive_ptr_eq : s.regs rAlivePtr = aliveBase st
  off_ptr_eq : s.regs rOffPtr = offBase st S.adj.length
  edge_ptr_eq : s.regs rEdgePtr = edgeBase st S.adj.length
  off_dst_eq : s.regs rOffDst = offAddr g S.alive.length S.terminals.length
  tgt_dst_eq : s.regs rTgtDst = tgtAddr g S.alive.length S.terminals.length

/-- Preserves `BaseRegs` whenever every register `< 15` (other than `rFr`) is unchanged. -/
private theorem BaseRegs.of_eq {st aiBase delA delB g : ℕ} {S : Algorithm.GLWState}
    {s s' : Data 24} (h : BaseRegs st aiBase delA delB g S s)
    (heq : ∀ r : Fin 24, r.val < 15 → r ≠ rFr → s'.regs r = s.regs r) :
    BaseRegs st aiBase delA delB g S s' := by
  have e (r : Fin 24) (h1 : r.val < 15 := by decide) (h2 : r ≠ rFr := by decide) := heq r h1 h2
  exact ⟨(e rSt).trans h.st_eq, (e rAliveIdx).trans h.alive_idx_eq, (e rDelA).trans h.delA_eq,
    (e rDelB).trans h.delB_eq, (e rG).trans h.g_eq, (e rZero).trans h.zero_eq,
    (e rOne).trans h.one_eq, (e rAliveLen).trans h.alive_len_eq, (e rK).trans h.k_eq,
    (e rAlivePtr).trans h.alive_ptr_eq, (e rOffPtr).trans h.off_ptr_eq,
    (e rEdgePtr).trans h.edge_ptr_eq, (e rOffDst).trans h.off_dst_eq,
    (e rTgtDst).trans h.tgt_dst_eq⟩

/-- Setting any register `r` with `15 ≤ r.val` preserves `BaseRegs`. -/
private theorem BaseRegs.set_ge {st aiBase delA delB g v : ℕ} {S : Algorithm.GLWState}
    {s : Data 24} {r : Fin 24} (h : BaseRegs st aiBase delA delB g S s) (hr : 15 ≤ r.val) :
    BaseRegs st aiBase delA delB g S (s.set r v) :=
  h.of_eq fun _ hq _ => Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Memory writes preserve `BaseRegs`. -/
private theorem BaseRegs.write {st aiBase delA delB g a v : ℕ} {S : Algorithm.GLWState}
    {s : Data 24} (h : BaseRegs st aiBase delA delB g S s) :
    BaseRegs st aiBase delA delB g S (s.write a v) :=
  h.of_eq fun _ _ _ => rfl

/-- Loop invariant for writing compact terminal indices into the `HoldsGraph` header. -/
private structure TermLoopInv (st aiBase delA delB g : ℕ) (S : Algorithm.GLWState)
    (m₀ : ℕ → ℕ) (j : ℕ) (s : Data 24) : Prop where
  base : BaseRegs st aiBase delA delB g S s
  p_eq : s.regs rP = termAddr g
  hi_eq : s.regs rHi = isTermAddr g S.terminals.length
  w_eq : s.regs rW = termBase st S.adj.length
  hdr_n_eq : s.mem g = S.alive.length
  hdr_k_eq : s.mem (g + 1) = S.terminals.length
  terms : ∀ q, q < j → (hql : q < S.terminals.length) →
    s.mem (termAddr g + q) = S.alive.idxOf S.terminals[q]
  is_term : ∀ u' < S.alive.length,
    s.mem (isTermAddr g S.terminals.length + u') =
      if u' ∈ (S.terminals.take j).map (S.alive.idxOf ·) then 1 else 0
  frame : MemUnchangedOutside m₀ s.mem g (offAddr g S.alive.length S.terminals.length)

/-- Helper: updates memory invariants of `TermLoopInv` after writing `terms[j]` and
`isTerm[aliveIdx[t]]`. -/
private theorem termLoop_post_mem {st aiBase delA delB g j : ℕ} {S : Algorithm.GLWState}
    {m₀ : ℕ → ℕ} {s : Data 24} (hV : IsValidWState S)
    (hs : TermLoopInv st aiBase delA delB g S m₀ j s) (hlt : j < S.terminals.length) :
    let t := S.terminals[j]
    let mem' := Function.update
      (Function.update s.mem (termAddr g + j) (S.alive.idxOf t))
      (isTermAddr g S.terminals.length + S.alive.idxOf t) 1
    mem' g = S.alive.length ∧ mem' (g + 1) = S.terminals.length ∧
    (∀ q, q < j + 1 → (hql : q < S.terminals.length) →
      mem' (termAddr g + q) = S.alive.idxOf S.terminals[q]) ∧
    (∀ u' < S.alive.length,
      mem' (isTermAddr g S.terminals.length + u') =
        if u' ∈ (S.terminals.take (j + 1)).map (S.alive.idxOf ·) then 1 else 0) ∧
    MemUnchangedOutside m₀ mem' g (offAddr g S.alive.length S.terminals.length) := by
  intro t mem'
  have ht'_lt : S.alive.idxOf t < S.alive.length :=
    List.idxOf_lt_length_of_mem (hV.terminals_subset t (List.getElem_mem hlt))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [mem']
    rw [Function.update_of_ne (by unfold isTermAddr; omega),
      Function.update_of_ne (by unfold termAddr; omega)]
    exact hs.hdr_n_eq
  · dsimp only [mem']
    rw [Function.update_of_ne (by unfold isTermAddr; omega),
      Function.update_of_ne (by unfold termAddr; omega)]
    exact hs.hdr_k_eq
  · intro q hq hql; dsimp only [mem']
    rw [Function.update_of_ne (by unfold termAddr isTermAddr; omega)]
    by_cases hqj : q = j
    · subst hqj; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hs.terms q (by omega) hql
  · intro u' hu'
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
    dsimp only [mem']
    by_cases heq : u' = S.alive.idxOf t
    · subst heq
      rw [Function.update_self, ite_eq_left (by
        simp only [List.mem_append, List.mem_singleton, t, or_true])]
    · rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by unfold termAddr isTermAddr; omega)]
      simp only [List.mem_append, List.mem_singleton, t, heq, or_false]
      exact hs.is_term u' hu'
  · exact (hs.frame.update (by unfold termAddr; omega) (by unfold termAddr offAddr; omega)).update
      (by unfold isTermAddr; omega) (by unfold isTermAddr offAddr; omega)

/-- One iteration of the compact-terminal copy loop writes `aliveIdx[S.terminals[j]]`. -/
private theorem termLoop_step {w st ℓ capE aiBase delA delB g : ℕ} {S : Algorithm.GLWState}
    {m₀ : ℕ → ℕ} (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState m₀ st ℓ capE g S)
    (hai : ∀ v ∈ S.alive, m₀ (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g)
    (hfit : Fits w (g + graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)))
    {s : Data 24} (hs : TermLoopInv st aiBase delA delB g S m₀ (s.regs rIdx) s)
    (hlt : s.regs rIdx < S.terminals.length) :
    ∃ z, ExecWithin w termBody s z 9 ∧
      TermLoopInv st aiBase delA delB g S m₀ (s.regs rIdx + 1) z ∧
      z.regs rIdx = s.regs rIdx + 1 := by
  set j := s.regs rIdx with hj_def
  set t := S.terminals[j] with ht_def
  have ht_mem : t ∈ S.terminals := List.getElem_mem hlt
  have ht_live : t ∈ S.alive := hV.terminals_subset t ht_mem
  have ht_lt : t < S.adj.length := hwf.terminals_lt t ht_mem
  have ht'_lt : S.alive.idxOf t < S.alive.length := List.idxOf_lt_length_of_mem ht_live
  have hse : stateEnd st S.adj.length capE ≤ g := hS.state_end_le
  have ht_read : s.mem (termBase st S.adj.length + j) = t := by
    rw [hs.frame.eq_of_lt (by
      unfold termBase stateEnd at *; have := hwf.terminals_length_le; omega)]
    exact hS.terms.get j hlt
  have ht'_read : s.mem (aiBase + t) = S.alive.idxOf t := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hai t ht_live
  have hgs : graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) =
      4 + S.terminals.length + 2 * S.alive.length + Algorithm.numEdges S.adj := rfl
  refine WP.exists_execWithin ?_; unfold termBody
  wram_exec [← hj_def, hs.w_eq, hs.base.alive_idx_eq, hs.p_eq, hs.hi_eq, hs.base.one_eq,
    ht_read, ht'_read,
    hfit.of_le (u := termBase st S.adj.length + j)
      (by unfold termBase stateEnd at *; have := hwf.terminals_length_le; omega),
    hfit.of_le (u := aiBase + t) (by omega),
    hfit.of_le (u := termAddr g + j) (by unfold termAddr; omega),
    hfit.of_le (u := isTermAddr g S.terminals.length + S.alive.idxOf t)
      (by unfold isTermAddr; omega),
    hfit.of_le (u := j + 1) (by omega)]
  obtain ⟨hn, hk, hterms, his, hframe⟩ := termLoop_post_mem hV hs hlt
  refine ⟨⟨by repeat first
      | exact hs.base | apply BaseRegs.set_ge _ (by decide) | apply BaseRegs.write,
    by wram_simp [hs.p_eq], by wram_simp [hs.hi_eq], by wram_simp [hs.w_eq],
    hn, hk, hterms, his, hframe⟩, by wram_simp⟩

/-- Inner-loop invariant for compacting the outgoing CSR edges of live vertex `u = S.alive[i]`. -/
private structure EdgeLoopInv (st aiBase delA delB g i u baseM : ℕ) (S : Algorithm.GLWState)
    (m₀ : ℕ → ℕ) (k : ℕ) (s : Data 24) : Prop where
  base : BaseRegs st aiBase delA delB g S s
  idx_eq : s.regs rIdx = i
  u_eq : s.regs rU = u
  hi_eq : s.regs rHi = csrOffset S.adj u + (S.adj.getD u []).length
  p_eq : s.regs rP = csrOffset S.adj u + k
  cur_m_eq : s.regs rCurM = baseM +
    (((S.adj.getD u []).take k).filter (fun w => !(u == delA && w == delB))).length
  tgts : Block.HoldsList (tgtAddr g S.alive.length S.terminals.length + baseM)
    ((((S.adj.getD u []).take k).filter (fun w => !(u == delA && w == delB))).map
      (S.alive.idxOf ·)) s.mem
  frame : MemUnchangedOutside m₀ s.mem
    (tgtAddr g S.alive.length S.terminals.length + baseM)
    (tgtAddr g S.alive.length S.terminals.length + baseM +
      (((S.adj.getD u []).take k).filter (fun w => !(u == delA && w == delB))).length)

/-- Helper: updates `tgts` and `frame` for `EdgeLoopInv` when arc `(u, wv)` is emitted. -/
private theorem edgeBody_emit_tgts_frame {g u delA delB baseM k wv : ℕ} {S : Algorithm.GLWState}
    {m₀ mem : ℕ → ℕ}
    (htake : (S.adj.getD u []).take (k + 1) = (S.adj.getD u []).take k ++ [wv])
    (hpred : (!(u == delA && wv == delB)) = true)
    (htgts : Block.HoldsList (tgtAddr g S.alive.length S.terminals.length + baseM)
      (((S.adj.getD u []).take k).filter (fun w => !(u == delA && w == delB)) |>.map
        (S.alive.idxOf ·)) mem)
    (hframe : MemUnchangedOutside m₀ mem (tgtAddr g S.alive.length S.terminals.length + baseM)
      (tgtAddr g S.alive.length S.terminals.length + baseM +
        (((S.adj.getD u []).take k).filter (fun w => !(u == delA && w == delB))).length)) :
    let pref := ((S.adj.getD u []).take k).filter (fun x => !(u == delA && x == delB))
    let mem' := Function.update mem (tgtAddr g S.alive.length S.terminals.length +
      (baseM + pref.length)) (S.alive.idxOf wv)
    (((S.adj.getD u []).take (k + 1)).filter (fun x => !(u == delA && x == delB))).length =
      pref.length + 1 ∧
    Block.HoldsList (tgtAddr g S.alive.length S.terminals.length + baseM)
      (((S.adj.getD u []).take (k + 1)).filter (fun w => !(u == delA && w == delB)) |>.map
        (S.alive.idxOf ·)) mem' ∧
    MemUnchangedOutside m₀ mem' (tgtAddr g S.alive.length S.terminals.length + baseM)
      (tgtAddr g S.alive.length S.terminals.length + baseM +
        (((S.adj.getD u []).take (k + 1)).filter (fun w => !(u == delA && w == delB))).length) := by
  intro pref mem'
  have hfilt : ((S.adj.getD u []).take (k + 1)).filter (fun x => !(u == delA && x == delB)) =
      pref ++ [wv] := by
    simp only [htake, List.filter_append, List.filter_cons, hpred, ↓reduceIte, List.filter_nil,
      pref]
  have hplen : (((S.adj.getD u []).take (k + 1)).filter
      (fun x => !(u == delA && x == delB))).length = pref.length + 1 := by
    rw [hfilt, List.length_append, List.length_singleton]
  refine ⟨hplen, ?_, by
    rw [hplen]
    exact (hframe.mono le_rfl (by dsimp only [pref]; omega)).update (by omega) (by omega)⟩
  rw [hfilt, List.map_append, List.map_singleton, Block.holdsList_append_iff, List.length_map]
  exact ⟨htgts.frame fun a ha1 ha2 => by
      rw [List.length_map] at ha2; dsimp only [mem', pref]
      rw [Function.update_of_ne (by omega)],
    Block.holdsList_cons_iff.mpr ⟨by
      dsimp only [mem']
      rw [show tgtAddr g S.alive.length S.terminals.length + baseM + pref.length =
          tgtAddr g S.alive.length S.terminals.length + (baseM + pref.length) by omega,
        Function.update_self], Block.holdsList_nil _ _⟩⟩

/-- Helper: re-establishes `EdgeLoopInv` on either emitting branch of `edgeBody`. -/
private theorem edgeBody_emit_inv {st aiBase delA delB g i u baseM k wv : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ} {s : Data 24}
    (hs : EdgeLoopInv st aiBase delA delB g i u baseM S m₀ k s)
    (htake : (S.adj.getD u []).take (k + 1) = (S.adj.getD u []).take k ++ [wv])
    (hpred : (!(u == delA && wv == delB)) = true) :
    let pref := ((S.adj.getD u []).take k).filter (fun x => !(u == delA && x == delB))
    EdgeLoopInv st aiBase delA delB g i u baseM S m₀ (k + 1)
      ((((((((((s.set rAddr (edgeBase st S.adj.length + (csrOffset S.adj u + k))).set
        rW wv).set rKeep 1).set rKeep 1).set rAddr (aiBase + wv)).set
        rTmp (S.alive.idxOf wv)).set rAddr
          (tgtAddr g S.alive.length S.terminals.length + (baseM + pref.length))).write
        (tgtAddr g S.alive.length S.terminals.length + (baseM + pref.length))
          (S.alive.idxOf wv)).set rCurM (baseM + pref.length + 1)).set
        rP (csrOffset S.adj u + k + 1)) := by
  intro pref
  obtain ⟨hplen, htgts', hframe'⟩ := edgeBody_emit_tgts_frame htake hpred hs.tgts hs.frame
  exact ⟨by repeat first
      | exact hs.base | apply BaseRegs.set_ge _ (by decide) | apply BaseRegs.write,
    by wram_simp [hs.idx_eq], by wram_simp [hs.u_eq], by wram_simp [hs.hi_eq],
    by wram_simp; omega, by wram_simp [hplen, pref]; omega,
    by simp only [Data.set, Data.write]; exact htgts', by wram_simp; exact hframe'⟩

/-- One iteration of `edgeBody`: copies out-neighbour `S.adj[u][k]` (compacted via `aliveIdx`)
unless `(u, S.adj[u][k]) = (delA, delB)`. -/
private theorem edgeBody_step {w st capE aiBase delA delB g i u baseM : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hCapE : Algorithm.numEdges S.adj ≤ capE) (hse : stateEnd st S.adj.length capE ≤ g)
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hai : ∀ v ∈ S.alive, m₀ (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g) (hu_lt : u < S.adj.length)
    (hbase_le : baseM + (S.adj.getD u []).length ≤ Algorithm.numEdges S.adj)
    (hfit : Fits w (g + graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)))
    {s : Data 24} {k : ℕ} (hs : EdgeLoopInv st aiBase delA delB g i u baseM S m₀ k s)
    (hklt : k < (S.adj.getD u []).length) :
    ∃ z, ExecWithin w edgeBody s z 18 ∧
      EdgeLoopInv st aiBase delA delB g i u baseM S m₀ (k + 1) z := by
  have hrow_eq : S.adj.getD u [] = S.adj[u] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some]
  have hklt' : k < S.adj[u].length := hrow_eq ▸ hklt
  set wv := S.adj[u][k] with hwv_def
  have hwv_live : wv ∈ S.alive :=
    hV.isLiveAdj.mem_live S.adj[u] (List.getElem_mem hu_lt) wv (List.getElem_mem hklt')
  have hwv_lt : wv < S.adj.length := hwf.alive_lt wv hwv_live
  have hgs : graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) =
      4 + S.terminals.length + 2 * S.alive.length + Algorithm.numEdges S.adj := rfl
  have hcsr_lt : csrOffset S.adj u + k < Algorithm.numEdges S.adj := by
    have h1 := csrOffset_succ hu_lt
    have h2 := csrOffset_le_numEdges (adj := S.adj) (u := u + 1) (by omega); omega
  have hw_read : s.mem (edgeBase st S.adj.length + (csrOffset S.adj u + k)) = wv := by
    rw [hs.frame.eq_of_lt (by unfold edgeBase tgtAddr stateEnd at *; omega),
      show edgeBase st S.adj.length + (csrOffset S.adj u + k) =
        edgeBase st S.adj.length + csrOffset S.adj u + k by omega]
    exact hCSR.edge u hu_lt k hklt'
  have hw'_read : s.mem (aiBase + wv) = S.alive.idxOf wv := by
    rw [hs.frame.eq_of_lt (by unfold tgtAddr; omega)]; exact hai wv hwv_live
  set pref :=
    ((S.adj.getD u []).take k).filter (fun x => !(u == delA && x == delB)) with hpref_def
  have hpref_le : pref.length ≤ k := (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have htake : (S.adj.getD u []).take (k + 1) = (S.adj.getD u []).take k ++ [wv] := by
    rw [List.take_succ_eq_append_getElem hklt]; simp only [hrow_eq, hwv_def]
  have hf_td := hfit.of_le (u := tgtAddr g S.alive.length S.terminals.length +
    (baseM + pref.length)) (by unfold tgtAddr; omega)
  have hf_cm1 := hfit.of_le (u := baseM + pref.length + 1) (by omega)
  rw [hpref_def] at hf_td hf_cm1
  refine WP.exists_execWithin ?_; unfold edgeBody
  wram_exec [hs.base.edge_ptr_eq, hs.p_eq, hs.u_eq, hs.base.delA_eq, hs.base.delB_eq,
    hs.base.zero_eq, hs.base.one_eq, hs.base.alive_idx_eq, hs.base.tgt_dst_eq, hs.cur_m_eq,
    hw_read, hw'_read,
    hfit.of_le (u := edgeBase st S.adj.length + (csrOffset S.adj u + k))
      (by unfold edgeBase stateEnd at *; omega),
    hfit.of_le (u := csrOffset S.adj u + k + 1) (by omega),
    hfit.of_le (u := aiBase + wv) (by omega), hf_td, hf_cm1, hfit.of_le (u := 1) (by omega)]
  · have hpred : (!(u == delA && wv == delB)) = false := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq]; exact ⟨‹_›, ‹_›⟩
    have hfilt : ((S.adj.getD u []).take (k + 1)).filter (fun x => !(u == delA && x == delB)) =
        pref := by
      simp only [htake, List.filter_append, List.filter_cons, hpred, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil, pref]
    exact ⟨by repeat first | exact hs.base | apply BaseRegs.set_ge _ (by decide),
      by wram_simp [hs.idx_eq], by wram_simp [hs.u_eq], by wram_simp [hs.hi_eq],
      by wram_simp; omega, by wram_simp [hfilt]; rfl,
      by rw [hfilt]; exact hs.tgts, by rw [hfilt]; exact hs.frame⟩
  · exact edgeBody_emit_inv hs htake (by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Or.inr ‹_›)
  · exact edgeBody_emit_inv hs htake (by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Or.inl ‹_›)

/-- Inner-loop specification: emits all compacted outgoing arcs of `u`, skipping `(delA, delB)`. -/
private theorem edgeLoop_exec {w st capE aiBase delA delB g i u baseM : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hCapE : Algorithm.numEdges S.adj ≤ capE)
    (hse : stateEnd st S.adj.length capE ≤ g)
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hai : ∀ v ∈ S.alive, m₀ (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g)
    (hu_lt : u < S.adj.length)
    (hbase_le : baseM + (S.adj.getD u []).length ≤ Algorithm.numEdges S.adj)
    (hfit : Fits w (g + graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)))
    {s : Data 24} (hs : EdgeLoopInv st aiBase delA delB g i u baseM S m₀ 0 s) :
    ∃ z, ExecWithin w (.loop (.lt rP rHi) edgeBody) s z (20 * (S.adj.getD u []).length + 2) ∧
      EdgeLoopInv st aiBase delA delB g i u baseM S m₀ (S.adj.getD u []).length z := by
  let I (t : Data 24) : Prop :=
    ∃ k ≤ (S.adj.getD u []).length, EdgeLoopInv st aiBase delA delB g i u baseM S m₀ k t
  have hstep : ∀ t, I t → (Cond.lt rP rHi).Holds t →
      ∃ z, ExecWithin w edgeBody t z 18 ∧ I z ∧
        (S.adj.getD u []).length - (z.regs rP - csrOffset S.adj u) <
          (S.adj.getD u []).length - (t.regs rP - csrOffset S.adj u) := by
    intro t ⟨k, hkle, hinv⟩ hc
    have hklt : k < (S.adj.getD u []).length := by
      have hlt : t.regs rP < t.regs rHi := Cond.holds_lt.mp hc
      rw [hinv.p_eq, hinv.hi_eq] at hlt; omega
    obtain ⟨z, hz, hinv'⟩ :=
      edgeBody_step hwf hV hCapE hse hCSR hai hai_lt hu_lt hbase_le hfit hinv hklt
    exact ⟨z, hz, ⟨k + 1, by omega, hinv'⟩, by rw [hinv.p_eq, hinv'.p_eq]; omega⟩
  obtain ⟨z, hz, ⟨k, hkle, hinv⟩, hstop⟩ :=
    ExecWithin.loop_invariant (T := 18) I
      (fun t => (S.adj.getD u []).length - (t.regs rP - csrOffset S.adj u))
      hstep ⟨0, Nat.zero_le _, hs⟩
  have hkeq : k = (S.adj.getD u []).length := by
    have hge : ¬ z.regs rP < z.regs rHi := fun h => hstop (Cond.holds_lt.mpr h)
    rw [hinv.p_eq, hinv.hi_eq] at hge; omega
  subst hkeq
  refine ⟨z, hz.mono ?_, hinv⟩
  rw [hs.p_eq]; omega

/-- Outer-loop invariant for compacting all live vertices into CSR offsets and targets. -/
private structure VertexLoopInv (st aiBase delA delB g : ℕ) (S : Algorithm.GLWState)
    (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 24) : Prop where
  base : BaseRegs st aiBase delA delB g S s
  idx_eq : s.regs rIdx = i
  cur_m_eq : s.regs rCurM =
    fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) i
  offsets : ∀ q ≤ i, s.mem (offAddr g S.alive.length S.terminals.length + q) =
    fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) q
  tgts : Block.HoldsList (tgtAddr g S.alive.length S.terminals.length)
    ((compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive).take i).flatten s.mem
  frame : MemUnchangedOutside m₀ s.mem
    (offAddr g S.alive.length S.terminals.length)
    (tgtAddr g S.alive.length S.terminals.length +
      fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) i)

/-- Compacting row `u` equals filtering out `delB` (if `u = delA`) and mapping through `idxOf`. -/
private theorem compactRow_eq_filter {adj : List (List ℕ)} {alive : List ℕ}
    {delA delB i : ℕ} (hi : i < alive.length) (hu : alive[i] < adj.length) :
    (compactAdj (Algorithm.deleteArc adj delA delB) alive)[i]'(by
      rw [compactAdj_length]; exact hi) =
      ((adj.getD alive[i] []).filter (fun w => !(alive[i] == delA && w == delB))).map
        (alive.idxOf ·) := by
  rw [compactAdj_getElem hi, adj_row_deleteArc_getD hu]
  have hrow : adj.getD alive[i] [] = adj[alive[i]] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  rw [hrow]
  congr 1
  by_cases h : alive[i] = delA
  · rw [ite_eq_left h]
    refine List.filter_congr fun w _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [h, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne,
      decide_eq_true_eq]
  · rw [ite_eq_right h]
    symm
    refine List.filter_eq_self.mpr fun w _ => ?_
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inl h

/-- Pointwise `≤` on two lists implies the sum of the first is at most the sum of the second. -/
private theorem sum_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (fun x y => x ≤ y) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih => simp only [List.sum_cons]; omega

/-- Helper: bounds `fwdOffset cAdj i + deg(S.alive[i]) ≤ Algorithm.numEdges S.adj`. -/
private theorem fwdOffset_deleteArc_add_deg_le {delA delB i : ℕ} {S : Algorithm.GLWState}
    (hwf : StateWellFormed S) (hV : IsValidWState S) (hilt : i < S.alive.length) :
    fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) i +
      (S.adj.getD S.alive[i] []).length ≤ Algorithm.numEdges S.adj := by
  have h1 : fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) i ≤
      ((S.alive.take i).map fun v => (S.adj.getD v []).length).sum := by
    unfold fwdOffset compactAdj; rw [← List.map_take, List.map_map]
    refine sum_le_of_forall₂
      (List.forall₂_iff_get.mpr ⟨by simp only [List.length_map], fun q hq _ => ?_⟩)
    simp only [List.length_map] at hq
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_def, List.length_map]
    have hql : (S.alive.take i)[q] < S.adj.length :=
      hwf.alive_lt _ (List.mem_of_mem_take (List.getElem_mem hq))
    rw [adj_row_deleteArc_getD hql, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hql, Option.getD_some]
    split_ifs
    · exact List.length_filter_le _ _
    · exact le_rfl
  have h2 : ((S.alive.take i).map fun v => (S.adj.getD v []).length).sum +
      (S.adj.getD S.alive[i] []).length =
      ((S.alive.take (i + 1)).map fun v => (S.adj.getD v []).length).sum := by
    rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
  have h3 := sum_take_alive_deg_le hV (i + 1); omega

/-- Helper: updates `offsets`, `tgts`, and `frame` of `VertexLoopInv` after `edgeLoop_exec` and
writing `offDst[i + 1] := curM`. -/
private theorem vertexBody_post_mem {st aiBase delA delB g i : ℕ} {S : Algorithm.GLWState}
    {m₀ : ℕ → ℕ} {s mid e : Data 24}
    (hwf : StateWellFormed S) (hilt : i < S.alive.length)
    (hs : VertexLoopInv st aiBase delA delB g S m₀ i s)
    (hm_eq : mid.mem = s.mem)
    (he : EdgeLoopInv st aiBase delA delB g i S.alive[i]
      (fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) i) S mid.mem
      (S.adj.getD S.alive[i] []).length e) :
    let cAdj := compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive
    let mem' := Function.update e.mem (offAddr g S.alive.length S.terminals.length + (i + 1))
      (fwdOffset cAdj (i + 1))
    (∀ q ≤ i + 1, mem' (offAddr g S.alive.length S.terminals.length + q) = fwdOffset cAdj q) ∧
    Block.HoldsList (tgtAddr g S.alive.length S.terminals.length) (cAdj.take (i + 1)).flatten mem' ∧
    MemUnchangedOutside m₀ mem' (offAddr g S.alive.length S.terminals.length)
      (tgtAddr g S.alive.length S.terminals.length + fwdOffset cAdj (i + 1)) := by
  intro cAdj mem'
  have hu_lt : S.alive[i] < S.adj.length := hwf.alive_lt _ (List.getElem_mem hilt)
  have hi_c : i < cAdj.length := by rw [compactAdj_length]; exact hilt
  have hrow_c : cAdj[i]'hi_c =
      ((S.adj.getD S.alive[i] []).filter (fun w => !(S.alive[i] == delA && w == delB))).map
        (S.alive.idxOf ·) := compactRow_eq_filter hilt hu_lt
  have hsucc_off : fwdOffset cAdj (i + 1) = fwdOffset cAdj i + (cAdj[i]'hi_c).length :=
    fwdOffset_succ hi_c
  have hframe_e : MemUnchangedOutside m₀ e.mem (offAddr g S.alive.length S.terminals.length)
      (tgtAddr g S.alive.length S.terminals.length + fwdOffset cAdj (i + 1)) := by
    have hhi_e : tgtAddr g S.alive.length S.terminals.length + fwdOffset cAdj i +
        (((S.adj.getD S.alive[i] []).take (S.adj.getD S.alive[i] []).length).filter
          (fun w => !(S.alive[i] == delA && w == delB))).length =
        tgtAddr g S.alive.length S.terminals.length + fwdOffset cAdj (i + 1) := by
      rw [List.take_length, hsucc_off, hrow_c, List.length_map]; omega
    have h1 := he.frame.mono (lo' := offAddr g S.alive.length S.terminals.length)
      (hi' := tgtAddr g S.alive.length S.terminals.length + fwdOffset cAdj (i + 1))
      (by unfold offAddr tgtAddr; omega) (by dsimp only [cAdj] at hhi_e ⊢; omega)
    rw [hm_eq] at h1
    exact (hs.frame.trans h1).mono (by rw [min_self])
      (by rw [max_eq_right (by dsimp only [cAdj] at hsucc_off ⊢; omega)])
  refine ⟨fun q hq => ?_, ?_, hframe_e.update (by omega) (by unfold offAddr tgtAddr; omega)⟩
  · dsimp only [mem']
    by_cases hqi : q = i + 1
    · subst hqi; exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega), he.frame.eq_of_lt (by unfold offAddr tgtAddr; omega),
        hm_eq]
      exact hs.offsets q (by omega)
  · rw [List.take_succ_eq_append_getElem hi_c, List.flatten_append, List.flatten_singleton,
      Block.holdsList_append_iff]
    have hlen_flat : (cAdj.take i).flatten.length = fwdOffset cAdj i := by
      simp only [List.length_flatten, fwdOffset]
    refine ⟨hs.tgts.frame fun a ha1 ha2 => ?_, ?_⟩
    · dsimp only [mem']
      rw [Function.update_of_ne (by unfold offAddr tgtAddr at *; omega),
        he.frame.eq_of_lt (by dsimp only [cAdj] at hlen_flat ⊢; omega), hm_eq]
    · rw [hlen_flat, hrow_c]
      have htg := he.tgts; rw [List.take_length] at htg
      exact htg.frame fun a ha1 _ => by
        dsimp only [mem']
        rw [Function.update_of_ne
          (show a ≠ offAddr g S.alive.length S.terminals.length + (i + 1) by
            unfold offAddr tgtAddr at *; omega)]

/-- Helper: sets up `EdgeLoopInv` at `k = 0` and framed `HoldsCSR` / `aliveIdx` before running
`edgeLoop_exec` inside `vertexBody_step`. -/
private theorem vertexBody_init_edge {st capE aiBase delA delB g i : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ} {s mid : Data 24}
    (hwf : StateWellFormed S) (hCapE : Algorithm.numEdges S.adj ≤ capE)
    (hse : stateEnd st S.adj.length capE ≤ g)
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hai : ∀ v ∈ S.alive, m₀ (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g) (hilt : i < S.alive.length)
    (hs : VertexLoopInv st aiBase delA delB g S m₀ i s)
    (hmid : mid = ((((((s.set rAddr (aliveBase st + i)).set rU S.alive[i]).set
      rAddr (offBase st S.adj.length + S.alive[i])).set rP (csrOffset S.adj S.alive[i])).set
      rAddr (offBase st S.adj.length + S.alive[i] + 1)).set
      rHi (csrOffset S.adj S.alive[i] + (S.adj.getD S.alive[i] []).length))) :
    HoldsCSR mid.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj ∧
    (∀ v ∈ S.alive, mid.mem (aiBase + v) = S.alive.idxOf v) ∧
    EdgeLoopInv st aiBase delA delB g i S.alive[i]
      (fwdOffset (compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive) i) S mid.mem 0 mid := by
  have hlt_off : stateEnd st S.adj.length capE ≤ offAddr g S.alive.length S.terminals.length := by
    unfold offAddr; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hmid]; wram_simp
    exact hCSR.frame (fun q hq => hs.frame.eq_of_lt (by unfold offBase stateEnd at *; omega))
      (fun p hp => hs.frame.eq_of_lt (by unfold edgeBase stateEnd at *; omega))
  · intro v hv; rw [hmid]; wram_simp
    rw [hs.frame.eq_of_lt (by unfold offAddr; have := hwf.alive_lt v hv; omega)]; exact hai v hv
  · rw [hmid]
    exact ⟨by repeat first | exact hs.base | apply BaseRegs.set_ge _ (by decide),
      by wram_simp [hs.idx_eq], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hs.cur_m_eq, List.take_zero, List.filter_nil, List.length_nil],
      by wram_simp [List.take_zero, List.filter_nil, List.map_nil, Block.holdsList_nil],
      by wram_simp [List.take_zero, List.filter_nil, List.length_nil]
         exact MemUnchangedOutside.refl _ _ _⟩

/-- One outer iteration of `vertexBody`: copies all non-deleted edges out of `S.alive[i]` and
records `offDst[i + 1]`. -/
private theorem vertexBody_step {w st capE aiBase delA delB g : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hCapE : Algorithm.numEdges S.adj ≤ capE) (hse : stateEnd st S.adj.length capE ≤ g)
    (hAlive : Block.HoldsList (aliveBase st) S.alive m₀)
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hai : ∀ v ∈ S.alive, m₀ (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g)
    (hfit : Fits w (g + graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)))
    {s : Data 24} {i : ℕ} (hs : VertexLoopInv st aiBase delA delB g S m₀ i s)
    (hilt : i < S.alive.length) :
    ∃ z, ExecWithin w vertexBody s z (20 * (S.adj.getD S.alive[i] []).length + 11) ∧
      VertexLoopInv st aiBase delA delB g S m₀ (i + 1) z := by
  set u := S.alive[i] with hu_def
  have hu_lt : u < S.adj.length := hwf.alive_lt u (List.getElem_mem hilt)
  have hgs : graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) =
      4 + S.terminals.length + 2 * S.alive.length + Algorithm.numEdges S.adj := rfl
  have hlt_off : stateEnd st S.adj.length capE ≤ offAddr g S.alive.length S.terminals.length := by
    unfold offAddr; omega
  have hu_read : s.mem (aliveBase st + i) = u := by
    rw [hs.frame.eq_of_lt (by unfold aliveBase stateEnd at *; have := hwf.alive_length_le; omega)]
    exact hAlive.get i hilt
  have hlo_read : s.mem (offBase st S.adj.length + u) = csrOffset S.adj u := by
    rw [hs.frame.eq_of_lt (by unfold offBase stateEnd at *; omega)]
    exact hCSR.off u (le_of_lt hu_lt)
  have hhi_read : s.mem (offBase st S.adj.length + u + 1) =
      csrOffset S.adj u + (S.adj.getD u []).length := by
    rw [hs.frame.eq_of_lt (by unfold offBase stateEnd at *; omega),
      show offBase st S.adj.length + u + 1 = offBase st S.adj.length + (u + 1) by omega,
      hCSR.off (u + 1) (by omega), csrOffset_succ hu_lt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some]
  set cAdj := compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive
  have hbase_le := fwdOffset_deleteArc_add_deg_le (delA := delA) (delB := delB) hwf hV hilt
  have hi_c : i < cAdj.length := by rw [compactAdj_length]; exact hilt
  have hsucc_off : fwdOffset cAdj (i + 1) = fwdOffset cAdj i + (cAdj[i]'hi_c).length :=
    fwdOffset_succ hi_c
  refine WP.exists_execWithin ?_; unfold vertexBody
  wram_exec [hs.base.alive_ptr_eq, hs.idx_eq, hs.base.off_ptr_eq, hs.base.one_eq,
    hu_read, hlo_read, hhi_read,
    hfit.of_le (u := aliveBase st + i)
      (by unfold aliveBase stateEnd at *; have := hwf.alive_length_le; omega),
    hfit.of_le (u := offBase st S.adj.length + u) (by unfold offBase stateEnd at *; omega),
    hfit.of_le (u := offBase st S.adj.length + u + 1) (by unfold offBase stateEnd at *; omega)]
  refine WP.name fun mid hmid => ?_
  obtain ⟨hCSR_mid, hai_mid, hE0⟩ :=
    vertexBody_init_edge hwf hCapE hse hCSR hai hai_lt hilt hs hmid
  refine WP.of_spec (edgeLoop_exec hwf hV hCapE hse hCSR_mid hai_mid hai_lt hu_lt hbase_le hfit hE0)
    fun e he => ?_
  have hcurM_e : e.regs rCurM = fwdOffset cAdj (i + 1) := by
    rw [he.cur_m_eq, List.take_length, hsucc_off, compactRow_eq_filter hilt hu_lt, List.length_map]
  wram_exec [he.idx_eq, he.base.one_eq, he.base.off_dst_eq, hcurM_e,
    hfit.of_le (u := i + 1) (by omega),
    hfit.of_le (u := offAddr g S.alive.length S.terminals.length + (i + 1))
      (by unfold offAddr; omega)]
  obtain ⟨hoff', htgts', hframe'⟩ :=
    vertexBody_post_mem hwf hilt hs (by rw [hmid]; wram_simp) he
  exact ⟨by repeat first
      | exact he.base | apply BaseRegs.set_ge _ (by decide) | apply BaseRegs.write,
    by wram_simp, by wram_simp [hcurM_e]; rfl,
    fun q hq => by simp only [Data.set, Data.write]; exact hoff' q hq,
    by simp only [Data.set, Data.write]; exact htgts', by wram_simp; exact hframe'⟩

/-- Outer-loop specification: builds the compacted CSR offsets and edge targets for all live
vertices. -/
private theorem vertexLoop_exec {w st capE aiBase delA delB g : ℕ}
    {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hCapE : Algorithm.numEdges S.adj ≤ capE)
    (hse : stateEnd st S.adj.length capE ≤ g)
    (hAlive : Block.HoldsList (aliveBase st) S.alive m₀)
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hai : ∀ v ∈ S.alive, m₀ (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g)
    (hfit : Fits w (g + graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj)))
    {s : Data 24} (hs : VertexLoopInv st aiBase delA delB g S m₀ 0 s) :
    ∃ z, ExecWithin w (.loop (.lt rIdx rAliveLen) vertexBody) s z
        (13 * S.alive.length + 20 * Algorithm.numEdges S.adj + 2) ∧
      VertexLoopInv st aiBase delA delB g S m₀ S.alive.length z := by
  let pot (i : ℕ) : ℕ :=
    13 * (S.alive.length - i) +
      20 * (Algorithm.numEdges S.adj - ((S.alive.take i).map fun v => (S.adj.getD v []).length).sum)
  let I (t : Data 24) : Prop :=
    t.regs rIdx ≤ S.alive.length ∧ VertexLoopInv st aiBase delA delB g S m₀ (t.regs rIdx) t
  have hstep : ∀ t, I t → (Cond.lt rIdx rAliveLen).Holds t →
      ∃ z T, ExecWithin w vertexBody t z T ∧ I z ∧
        T + 2 + pot (z.regs rIdx) ≤ pot (t.regs rIdx) := by
    intro t ⟨hle, hinv⟩ hc
    have hilt : t.regs rIdx < S.alive.length := by
      have h := Cond.holds_lt.mp hc
      rw [hinv.base.alive_len_eq] at h; exact h
    obtain ⟨z, hz, hinv'⟩ :=
      vertexBody_step hwf hV hCapE hse hAlive hCSR hai hai_lt hfit hinv hilt
    have hsum_succ :
        ((S.alive.take (t.regs rIdx + 1)).map fun v => (S.adj.getD v []).length).sum =
        ((S.alive.take (t.regs rIdx)).map fun v => (S.adj.getD v []).length).sum +
          (S.adj.getD S.alive[t.regs rIdx] []).length := by
      rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hsum_le := sum_take_alive_deg_le hV (t.regs rIdx + 1)
    refine ⟨z, 20 * (S.adj.getD S.alive[t.regs rIdx] []).length + 11, hz,
      ⟨by rw [hinv'.idx_eq]; omega, hinv'.idx_eq.symm ▸ hinv'⟩, ?_⟩
    rw [hinv'.idx_eq]
    dsimp only [pot]
    rw [hsum_succ] at hsum_le ⊢
    omega
  obtain ⟨z, hz, ⟨hle, hinv⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := w) (cond := .lt rIdx rAliveLen) (body := vertexBody)
      I (fun t => pot (t.regs rIdx)) hstep
      ⟨by rw [hs.idx_eq]; exact Nat.zero_le _, hs.idx_eq.symm ▸ hs⟩
  have hge : S.alive.length ≤ z.regs rIdx := by
    have h := mt Cond.holds_lt.mpr hstop
    rw [hinv.base.alive_len_eq] at h; omega
  have heq : z.regs rIdx = S.alive.length := Nat.le_antisymm hle hge
  refine ⟨z, hz.mono ?_, heq ▸ hinv⟩
  rw [hs.idx_eq]
  dsimp only [pot]
  simp only [Nat.sub_zero, List.take_zero, List.map_nil, List.sum_nil]
  omega

/-- Helper: combines the memory frames of `TermLoopInv`, the initial `offsets[0] := 0` write,
`VertexLoopInv`, and the final `mem[g + 2] := edgeCount cAdj` write. -/
private theorem buildCompactGraph_frame {st aiBase delA delB g : ℕ} {S : Algorithm.GLWState}
    {m₀ : ℕ → ℕ} {u v z : Data 24}
    (hu : TermLoopInv st aiBase delA delB g S m₀ S.terminals.length u)
    (hv_mem : v.mem = Function.update u.mem (offAddr g S.alive.length S.terminals.length) 0)
    (hz : VertexLoopInv st aiBase delA delB g S v.mem S.alive.length z) :
    let cAdj := compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive
    MemUnchangedOutside m₀ (Function.update z.mem (g + 2) (edgeCount cAdj)) g
      (g + graphSize S.alive.length S.terminals.length (edgeCount cAdj)) := by
  intro cAdj
  have hfr_eq : tgtAddr g S.alive.length S.terminals.length + edgeCount cAdj =
      g + graphSize S.alive.length S.terminals.length (edgeCount cAdj) := by
    unfold tgtAddr graphSize; omega
  have hvu : MemUnchangedOutside m₀ v.mem g
      (offAddr g S.alive.length S.terminals.length + 1) := by
    rw [hv_mem]
    exact (hu.frame.mono le_rfl (by omega)).update (by unfold offAddr; omega) (by omega)
  have hhz : MemUnchangedOutside v.mem z.mem (offAddr g S.alive.length S.terminals.length)
      (g + graphSize S.alive.length S.terminals.length (edgeCount cAdj)) := by
    have hlen_c : fwdOffset cAdj S.alive.length = edgeCount cAdj := by
      rw [← compactAdj_length (Algorithm.deleteArc S.adj delA delB) S.alive, fwdOffset_length]
    have h1 := hz.frame; rw [hlen_c, hfr_eq] at h1; exact h1
  exact ((hvu.trans hhz).mono (by rw [min_eq_left (by unfold offAddr; omega)])
    (by rw [max_eq_right (by unfold offAddr graphSize; omega)])).update
    (by omega) (by unfold graphSize; omega)

/-- Helper: constructs `HoldsGraph` and the combined memory frame after `termBody` and
`vertexLoop_exec` finish and `mem[g + 2] := edgeCount cAdj` is written. -/
private theorem buildCompactGraph_post {st aiBase delA delB g : ℕ} {S : Algorithm.GLWState}
    {m₀ : ℕ → ℕ} {u v z : Data 24}
    (hu : TermLoopInv st aiBase delA delB g S m₀ S.terminals.length u)
    (hv_mem : v.mem = Function.update u.mem (offAddr g S.alive.length S.terminals.length) 0)
    (hz : VertexLoopInv st aiBase delA delB g S v.mem S.alive.length z) :
    let cAdj := compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive
    let mem' := Function.update z.mem (g + 2) (edgeCount cAdj)
    HoldsGraph mem' g cAdj (compactTerminals S.alive S.terminals) ∧
    MemUnchangedOutside m₀ mem' g
      (g + graphSize S.alive.length S.terminals.length (edgeCount cAdj)) := by
  intro cAdj mem'
  have hz_lt_off : ∀ a, a < offAddr g S.alive.length S.terminals.length → z.mem a = u.mem a :=
    fun a ha => by rw [hz.frame.eq_of_lt ha, hv_mem, Function.update_of_ne (by omega)]
  refine ⟨⟨?_, ?_, Function.update_self _ _ _, ?_, ?_, ?_, ?_⟩,
    buildCompactGraph_frame hu hv_mem hz⟩
  · dsimp only [mem']
    rw [Function.update_of_ne (by omega : g ≠ g + 2), hz_lt_off g (by unfold offAddr; omega),
      hu.hdr_n_eq, compactAdj_length]
  · dsimp only [mem']
    rw [Function.update_of_ne (by omega : g + 1 ≠ g + 2),
      hz_lt_off (g + 1) (by unfold offAddr; omega), hu.hdr_k_eq, compactTerminals_length]
  · intro q hq; dsimp only [mem']
    have hql : q < S.terminals.length := by rw [compactTerminals_length] at hq; exact hq
    rw [Function.update_of_ne (by unfold termAddr; omega : termAddr g + q ≠ g + 2),
      hz_lt_off (termAddr g + q) (by unfold termAddr offAddr; omega),
      hu.terms q hql hql]
    simp only [compactTerminals, List.getElem_map]
  · intro u' hu'; dsimp only [mem']
    have hu'l : u' < S.alive.length := by rw [compactAdj_length] at hu'; exact hu'
    rw [compactTerminals_length,
      Function.update_of_ne (by unfold isTermAddr; omega :
        isTermAddr g S.terminals.length + u' ≠ g + 2),
      hz_lt_off (isTermAddr g S.terminals.length + u') (by unfold isTermAddr offAddr; omega),
      hu.is_term u' hu'l, List.take_length]; rfl
  · intro q hq; dsimp only [mem']
    have hql : q ≤ S.alive.length := by rw [compactAdj_length] at hq; exact hq
    rw [compactAdj_length, compactTerminals_length,
      Function.update_of_ne (by unfold offAddr; omega :
        offAddr g S.alive.length S.terminals.length + q ≠ g + 2), hz.offsets q hql]
  · intro e he; dsimp only [mem']
    have hflat_eq : (cAdj.take S.alive.length).flatten = cAdj.flatten := by
      rw [← compactAdj_length (Algorithm.deleteArc S.adj delA delB) S.alive, List.take_length]
    have hget := hz.tgts.get e (by rw [hflat_eq]; exact he)
    rw [compactAdj_length, compactTerminals_length,
      Function.update_of_ne (by unfold tgtAddr; omega :
        tgtAddr g S.alive.length S.terminals.length + e ≠ g + 2)]
    dsimp only [cAdj] at hflat_eq ⊢
    simpa only [hflat_eq] using hget

/-- Helper: sets up `VertexLoopInv` at `i = 0` and framed `alive`, `csr`, `aliveIdx` inputs before
running `vertexLoop_exec` inside `BuildCompactGraph.exec`. -/
private theorem exec_init_vertexLoop {st ℓ capE aiBase delA delB g : ℕ} {S : Algorithm.GLWState}
    {x u v : Data 24} (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE g S)
    (hai : ∀ v ∈ S.alive, x.mem (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ g)
    (hu : TermLoopInv st aiBase delA delB g S x.mem S.terminals.length u)
    (hv : v = (((u.write (offAddr g S.alive.length S.terminals.length) 0).set rCurM 0).set
      rIdx 0)) :
    Block.HoldsList (aliveBase st) S.alive v.mem ∧
    HoldsCSR v.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj ∧
    (∀ w ∈ S.alive, v.mem (aiBase + w) = S.alive.idxOf w) ∧
    VertexLoopInv st aiBase delA delB g S v.mem 0 v := by
  have hse : stateEnd st S.adj.length capE ≤ g := hS.state_end_le
  have hv_lt_g : ∀ p < g, v.mem p = x.mem p := fun p hp => by
    rw [hv]; wram_simp; simp only [Data.write,
      Function.update_of_ne (by unfold offAddr; omega :
        p ≠ offAddr g S.alive.length S.terminals.length)]
    exact hu.frame.eq_of_lt hp
  refine ⟨hS.alive.frame fun p _ hp => hv_lt_g p
      (by unfold aliveBase stateEnd at *; have := hwf.alive_length_le; omega),
    hS.csr.frame (fun q hq => hv_lt_g _ (by unfold offBase stateEnd at *; omega))
      (fun p hp => hv_lt_g _ (by unfold edgeBase stateEnd at *; have := hS.edges_le_cap; omega)),
    fun x' hx' => (hv_lt_g _ (by have := hwf.alive_lt x' hx'; omega)).trans (hai x' hx'), ?_⟩
  rw [hv]
  exact ⟨by repeat first
      | exact hu.base | apply BaseRegs.set_ge _ (by decide) | apply BaseRegs.write,
    by wram_simp, by wram_simp [fwdOffset_zero],
    fun q hq => by obtain rfl : q = 0 := by omega
                   simp only [Nat.add_zero, Data.set, Data.write, Function.update_self,
                     fwdOffset_zero],
    by simp only [List.take_zero, List.flatten_nil, Block.holdsList_nil],
    MemUnchangedOutside.refl _ _ _⟩

/-- Helper: assembles `BuildCompactGraph.Spec` after `mem[g + 2] := edgeCount cAdj` and
`rFr := tgtDst + curM`. -/
private theorem exec_build_spec {st ℓ capE aiBase delA delB : ℕ} {S : Algorithm.GLWState}
    {x u v z : Data 24} (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hst : x.regs rSt = st) (hai_r : x.regs rAliveIdx = aiBase)
    (hu : TermLoopInv st aiBase delA delB (x.regs rFr) S x.mem S.terminals.length u)
    (hv_mem : v.mem = Function.update u.mem (offAddr (x.regs rFr) S.alive.length S.terminals.length)
      0)
    (hz : VertexLoopInv st aiBase delA delB (x.regs rFr) S v.mem S.alive.length z) :
    let g := x.regs rFr
    let cAdj := compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive
    Spec x ((((z.set rTmp 2).set rAddr (g + 2)).write (g + 2) (edgeCount cAdj)).set rFr
      (tgtAddr g S.alive.length S.terminals.length + edgeCount cAdj)) S delA delB := by
  intro g cAdj
  have hfr_eq : tgtAddr g S.alive.length S.terminals.length + edgeCount cAdj =
      g + graphSize S.alive.length S.terminals.length (edgeCount cAdj) := by
    unfold tgtAddr graphSize; omega
  obtain ⟨hGraph, hframe_all⟩ := buildCompactGraph_post hu hv_mem hz
  exact ⟨by wram_simp [hz.base.st_eq, hst], by wram_simp [hz.base.alive_idx_eq, hai_r],
    by wram_simp [hz.base.delA_eq], by wram_simp [hz.base.delB_eq],
    by wram_simp [hz.base.g_eq], by wram_simp [hz.base.g_eq, Data.write]; exact hGraph,
    by wram_simp [hfr_eq]; rfl, by wram_simp [hfr_eq]; exact hframe_all, fun a ha => by
      wram_simp [hfr_eq] at ha
      rw [show ((((z.set rTmp 2).set rAddr (g + 2)).write (g + 2) (edgeCount cAdj)).set rFr
        (tgtAddr g S.alive.length S.terminals.length + edgeCount cAdj)).mem a =
          Function.update z.mem (g + 2) (edgeCount cAdj) a from rfl, hframe_all.eq_of_ge ha]
      exact hS.zero_above a (by unfold graphSize at ha; omega)⟩

/-- `BuildCompactGraph.program` builds `HoldsGraph` of the compacted live graph (optionally with
arc `(delA, delB)` deleted) at `fr` in
`11 * S.terminals.length + 13 * S.alive.length + 20 * Algorithm.numEdges S.adj + 45` instructions.
-/
theorem exec {w st ℓ capE aiBase delA delB : ℕ} {S : Algorithm.GLWState} (x : Data 24)
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hai : ∀ v ∈ S.alive, x.mem (aiBase + v) = S.alive.idxOf v)
    (hai_lt : aiBase + S.adj.length ≤ x.regs rFr)
    (hst : x.regs rSt = st) (hai_r : x.regs rAliveIdx = aiBase)
    (hda : x.regs rDelA = delA) (hdb : x.regs rDelB = delB)
    (hfit : Fits w (x.regs rFr +
      graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj))) :
    ∃ y, ExecWithin w program x y
        (11 * S.terminals.length + 13 * S.alive.length + 20 * Algorithm.numEdges S.adj + 45) ∧
      Spec x y S delA delB := by
  set g := x.regs rFr with hg_def
  have hse : stateEnd st S.adj.length capE ≤ g := hS.state_end_le
  have hgs : graphSize S.alive.length S.terminals.length (Algorithm.numEdges S.adj) =
      4 + S.terminals.length + 2 * S.alive.length + Algorithm.numEdges S.adj := rfl
  have hf16 : Fits w (st + 16) := hfit.of_le (by unfold stateEnd at hse; omega)
  have hf_td : Fits w (tgtAddr g S.alive.length S.terminals.length) :=
    hfit.of_le (by unfold tgtAddr; omega)
  refine WP.exists_execWithin ?_; unfold program
  wram_exec [hst, hai_r, hda, hdb, ← hg_def, hf16, hf_td,
    hS.header.alive_len_eq, hS.header.alive_ptr_eq, hS.header.k_eq, hS.header.term_ptr_eq,
    hS.header.off_ptr_eq, hS.header.edge_ptr_eq]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := S.terminals.length) (T := 9)
    (index := rIdx) (limit := rK) (body := termBody)
    (TermLoopInv st aiBase delA delB g S x.mem) (fun _ hs => hs.base.k_eq)
    (fun _ hs hlt => termLoop_step hwf hV hS hai hai_lt hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _)
    ⟨⟨by wram_simp [hst], by wram_simp [hai_r], by wram_simp [hda], by wram_simp [hdb],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [offAddr], by wram_simp [tgtAddr]; omega⟩,
      by wram_simp [termAddr], by wram_simp [isTermAddr], by wram_simp,
      by simp only [Data.set, Data.write, Function.update_of_ne (by omega : g ≠ g + 1),
        Function.update_self], by simp only [Data.set, Data.write, Function.update_self],
      fun _ hi => by wram_simp at hi, fun u' hu' => by
        wram_simp [Data.write, Function.update_of_ne (by unfold isTermAddr; omega :
          isTermAddr g S.terminals.length + u' ≠ g + 1), Function.update_of_ne
          (by unfold isTermAddr; omega : isTermAddr g S.terminals.length + u' ≠ g)]
        exact hS.zero_above _ (by unfold isTermAddr; omega),
      by wram_simp; exact ((MemUnchangedOutside.refl x.mem g _).update (by omega)
           (by unfold offAddr; omega)).update (by omega) (by unfold offAddr; omega)⟩)
    fun u ⟨hu, _⟩ => ?_
  wram_exec [hu.base.off_dst_eq, hu.base.zero_eq]
  refine WP.name fun v hv => ?_
  obtain ⟨hAl_v, hCSR_v, hai_v, hV0⟩ := exec_init_vertexLoop hwf hS hai hai_lt hu hv
  refine WP.of_spec (vertexLoop_exec hwf hV hS.edges_le_cap hse hAl_v hCSR_v hai_v hai_lt hfit hV0)
    fun z hz => ?_
  set cAdj := compactAdj (Algorithm.deleteArc S.adj delA delB) S.alive
  have hm_eq : z.regs rCurM = edgeCount cAdj := by
    rw [hz.cur_m_eq, ← compactAdj_length (Algorithm.deleteArc S.adj delA delB) S.alive,
      fwdOffset_length]
  have hm_le : edgeCount cAdj ≤ Algorithm.numEdges S.adj := by
    rw [edgeCount_compactAdj (hV.isLiveAdj.deleteArc delA delB) hwf.alive_nodup
      (fun u' hu' => by
        dsimp only [Algorithm.deleteArc]; rw [List.length_modify]; exact hwf.alive_lt u' hu')]
    exact numEdges_deleteArc_le S.adj delA delB
  wram_exec [hz.base.g_eq, hz.base.tgt_dst_eq, hm_eq, hfit.of_le (u := g + 2) (by omega),
    hfit.of_le (u := tgtAddr g S.alive.length S.terminals.length + edgeCount cAdj)
      (by unfold tgtAddr; omega)]
  exact exec_build_spec hS hst hai_r hu (by rw [hv]; rfl) hz

end BuildCompactGraph

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
