/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.HallOpsBase

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Flow-free initialization and singleton test for `hallDeficientSetWith`

Re-exports `copyArrayCode`, `buildCandCode`, `extractPsCode`, and `markPredCode` from
`RAM/Matching/HallOpsBase.lean` and completes `hallInitCode`:

* `findSingletonOrInitDCode : Code .standard 20`: scans `S.terminals` for the first terminal with
  no pre-terminal in-neighbour (writing `[t]` if found) and otherwise copies `S.terminals` into
  `curD` and reserves `candD`.
* `hallInitCode : Code .standard 20`: full flow-free initialization and singleton check in
  `O(n + m + 1)` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM Papers.arxiv_2608_30945.RAM.Weighted CopyArrReg BuildCandReg HallInitReg

/-! ## `findSingletonOrInitDCode` and `hallInitCode` -/

/-- Phase C of `hallInitCode`: scan `S.terminals` for the first terminal with `hasPred[t] = 0`;
if found, write `[t]` and set `hiFoundSingle = 1`; otherwise copy `S.terminals` into `curD` and
reserve `candD`. -/
@[expose] def findSingletonOrInitDCode : Code .standard 20 :=
  .seq ram[
      hiA ← #6; hiA ← hiSt + hiA; hiCandPtr ← *hiA;
      hiFoundSingle ← #0; hiIdx ← #0
    ]
    (.seq
      (.loop (.lt hiIdx hiK)
        ram[
          hiA ← hiCandPtr + hiIdx;
          hiA ← *hiA;
          hiB ← hiOutPtr + hiA;
          hiB ← *hiB;
          if hiB = hiZero then [
            hiFoundSingle ← #1;
            hiOutPtr ← hiOutPtr + hiN;
            *hiOutPtr ← hiA;
            hiOutLen ← #1;
            hiFr ← hiOutPtr + hiOne;
            hiIdx ← hiK
          ] else [
            hiIdx ← hiIdx + hiOne
          ]
        ])
      (.branch (.eq hiFoundSingle hiZero)
        (.seq ram[hiCurPtr ← hiOutPtr + hiN; hiIdx ← #0]
          (.seq
            (.loop (.lt hiIdx hiK)
              ram[
                hiA ← hiCandPtr + hiIdx;
                hiA ← *hiA;
                hiB ← hiCurPtr + hiIdx;
                *hiB ← hiA;
                hiIdx ← hiIdx + hiOne
              ])
            ram[
              hiDLen ← hiK;
              hiCandPtr ← hiCurPtr + hiK;
              hiOutPtr ← hiCurPtr;
              hiOutLen ← hiK;
              hiFr ← hiCandPtr + hiK
            ]))
        (.op (.copy hiA hiA))))

/-- Complete flow-free initialization and singleton test for `hallDeficientSetWith`. -/
@[expose] def hallInitCode : Code .standard 20 :=
  .seq extractPsCode (.seq markPredCode findSingletonOrInitDCode)

/-- `hallInitCode` contains no `rand` instruction. -/
theorem isRandFree_hallInitCode : hallInitCode.IsRandFree := by decide +kernel

/-- Postcondition of `hallInitCode` on a well-formed held state `S`. -/
structure HallInitPost (st ℓ capE fr : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 20) : Prop where
  /-- State pointer and graph header registers. -/
  st_eq : y.regs hiSt = st
  /-- Vertex count register. -/
  n_eq : y.regs hiN = S.adj.length
  /-- CSR offset array base register. -/
  off_eq : y.regs hiOff = offBase st S.adj.length
  /-- CSR edge array base register. -/
  edge_eq : y.regs hiEdge = edgeBase st S.adj.length
  /-- Terminal count register. -/
  k_eq : y.regs hiK = S.terminals.length
  /-- Nonterminals array base register. -/
  psPtr_eq : y.regs hiPsPtr = fr
  /-- Nonterminals array length register. -/
  psLen_eq : y.regs hiPsLen = S.nonterminals.length
  /-- Frontier does not move backward. -/
  fr_ge : fr ≤ y.regs hiFr
  /-- Frontier stays within the Phase A–C scratch budget. -/
  fr_le : y.regs hiFr ≤ fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 1
  /-- Memory strictly below `fr` is preserved. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above the new frontier remains zero. -/
  zero_above : ∀ a, y.regs hiFr ≤ a → y.mem a = 0
  /-- Held `GLWState` invariant is preserved at the new frontier. -/
  holdsState : HoldsState y.mem st ℓ capE (y.regs hiFr) S
  /-- Outcome matching `S.terminals.find?` on vertices with no pre-terminal in-neighbour. -/
  outcome :
    (∃ t, S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) = some t ∧
      y.regs hiFoundSingle = 1 ∧
      y.regs hiOutPtr = fr + S.nonterminals.length + S.adj.length ∧
      y.regs hiOutLen = 1 ∧
      y.regs hiFr = fr + S.nonterminals.length + S.adj.length + 1 ∧
      Block.HoldsList (y.regs hiOutPtr) [t] y.mem) ∨
    (S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) = none ∧
      y.regs hiFoundSingle = 0 ∧
      Block.HoldsList (y.regs hiPsPtr) S.nonterminals y.mem ∧
      y.regs hiCurPtr = fr + S.nonterminals.length + S.adj.length ∧
      y.regs hiDLen = S.terminals.length ∧
      Block.HoldsList (y.regs hiCurPtr) S.terminals y.mem ∧
      y.regs hiCandPtr = fr + S.nonterminals.length + S.adj.length + S.terminals.length ∧
      y.regs hiFr = fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length ∧
      S.terminals.length ≤ edgeCount S.adj)

/-! ## Proofs for `findSingletonOrInitDCode` and `hallInitCode` -/

open Classical in
/-- Loop invariant for the singleton-search loop of `findSingletonOrInitDCode`. -/
private structure FindSingletonInv (st fr predPtr outBase : ℕ) (S : Algorithm.GLWState)
    (mem₂ : ℕ → ℕ) (d : Data 20) : Prop where
  st_eq : d.regs hiSt = st
  n_eq : d.regs hiN = S.adj.length
  off_eq : d.regs hiOff = offBase st S.adj.length
  edge_eq : d.regs hiEdge = edgeBase st S.adj.length
  k_eq : d.regs hiK = S.terminals.length
  psPtr_eq : d.regs hiPsPtr = fr
  psLen_eq : d.regs hiPsLen = S.nonterminals.length
  cand_eq : d.regs hiCandPtr = termBase st S.adj.length
  one_eq : d.regs hiOne = 1
  zero_eq : d.regs hiZero = 0
  idx_le : d.regs hiIdx ≤ S.terminals.length
  found_zero_or_one : d.regs hiFoundSingle = 0 ∨ d.regs hiFoundSingle = 1
  found_zero : d.regs hiFoundSingle = 0 →
    d.regs hiOutPtr = predPtr ∧ d.mem = mem₂ ∧
    (S.terminals.take (d.regs hiIdx)).find?
      (fun u => S.nonterminals.all fun p => decide (u ∉ S.adj.getD p [])) = none
  found_one : d.regs hiFoundSingle = 1 →
    d.regs hiIdx = S.terminals.length ∧ d.regs hiOutPtr = outBase ∧
    d.regs hiOutLen = 1 ∧ d.regs hiFr = outBase + 1 ∧
    (∃ t, S.terminals.find?
        (fun u => S.nonterminals.all fun p => decide (u ∉ S.adj.getD p [])) = some t ∧
      Block.HoldsList outBase [t] d.mem) ∧
    (∀ a < outBase, d.mem a = mem₂ a) ∧ (∀ a, outBase + 1 ≤ a → d.mem a = 0)

open Classical in
/-- Helper: singleton-found branch of `findSingleton_step`. -/
private theorem findSingleton_step_found {w st fr predPtr outBase : ℕ}
    {S : Algorithm.GLWState} {mem₂ : ℕ → ℕ} {d : Data 20}
    (houtBase : outBase = predPtr + S.adj.length)
    (hfit : outBase + 2 * S.terminals.length + 2 < 2 ^ w)
    (h2_zero_out : ∀ a, outBase ≤ a → mem₂ a = 0)
    (hd : FindSingletonInv st fr predPtr outBase S mem₂ d)
    (hi : d.regs hiIdx < S.terminals.length)
    (hdOutP : d.regs hiOutPtr = predPtr) (hdMem : d.mem = mem₂)
    (hpre_none : (S.terminals.take (d.regs hiIdx)).find?
      (fun u => S.nonterminals.all fun p => decide (u ∉ S.adj.getD p [])) = none)
    (hex : ¬∃ p ∈ S.nonterminals, S.terminals[d.regs hiIdx] ∈ S.adj.getD p [])
    (htm : d.mem (termBase st S.adj.length + d.regs hiIdx) = S.terminals[d.regs hiIdx])
    (hpm : d.mem (predPtr + S.terminals[d.regs hiIdx]) = 0)
    (hfT : Fits w (termBase st S.adj.length + d.regs hiIdx))
    (hfP : Fits w (predPtr + S.terminals[d.regs hiIdx])) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiOutPtr + hiA; hiB ← *hiB;
          if hiB = hiZero then [
            hiFoundSingle ← #1; hiOutPtr ← hiOutPtr + hiN; *hiOutPtr ← hiA;
            hiOutLen ← #1; hiFr ← hiOutPtr + hiOne; hiIdx ← hiK
          ] else [ hiIdx ← hiIdx + hiOne ]
        ] d z 11 ∧ FindSingletonInv st fr predPtr outBase S mem₂ z ∧
      S.terminals.length - z.regs hiIdx < S.terminals.length - d.regs hiIdx := by
  set i := d.regs hiIdx; set t := S.terminals[i]
  have hf1 : Fits w 1 := fits_iff.mpr (by omega)
  have hfOB : Fits w (predPtr + S.adj.length) := fits_iff.mpr (by omega)
  have hfOB1 : Fits w (predPtr + S.adj.length + 1) := fits_iff.mpr (by omega)
  have hfind_t : S.terminals.find?
      (fun u => S.nonterminals.all fun p => decide (u ∉ S.adj.getD p [])) = some t := by
    have hnp_t : (S.nonterminals.all fun p => decide (t ∉ S.adj.getD p [])) = true :=
      List.all_eq_true.mpr fun p hp => decide_eq_true fun h => hex ⟨p, hp, h⟩
    rw [← List.take_append_drop i S.terminals, List.find?_append, hpre_none,
      List.drop_eq_getElem_cons hi, List.find?_cons, hnp_t]; rfl
  refine WP.exists_execWithin ?_
  wram_exec [hd.cand_eq, hdOutP, hd.n_eq, hd.k_eq, hd.zero_eq, hd.one_eq, htm, hpm,
    hfT, hfP, hf1, hfOB, hfOB1]
  refine ⟨⟨by wram_simp [hd.st_eq], by wram_simp [hd.n_eq], by wram_simp [hd.off_eq],
    by wram_simp [hd.edge_eq], by wram_simp [hd.k_eq], by wram_simp [hd.psPtr_eq],
    by wram_simp [hd.psLen_eq], by wram_simp [hd.cand_eq], by wram_simp [hd.one_eq],
    by wram_simp [hd.zero_eq], by wram_simp; exact le_refl _, Or.inr (by wram_simp),
    fun h => by wram_simp at h, fun _ => ⟨by wram_simp, by wram_simp [houtBase],
      by wram_simp, by wram_simp [houtBase], ⟨t, hfind_t, ?_⟩, ?_, ?_⟩⟩, by wram_simp; omega⟩
  · rw [Block.holdsList_cons_iff]
    refine ⟨by simp only [Data.set, Data.write, houtBase, Function.update_self], ?_⟩
    intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega
  · intro a ha; simp only [Data.set, Data.write, hdMem]; rw [Function.update_of_ne (by omega)]
  · intro a ha; simp only [Data.set, Data.write, hdMem]
    rw [Function.update_of_ne (by omega)]; exact h2_zero_out a (by omega)

open Classical in
/-- Helper: one iteration of the singleton-search loop in `findSingletonOrInitDCode`. -/
private theorem findSingleton_step {w st ℓ capE fr predPtr outBase : ℕ}
    {S : Algorithm.GLWState} {mem₀ mem₂ : ℕ → ℕ} {d : Data 20}
    (hpredPtr : predPtr = fr + S.nonterminals.length)
    (houtBase : outBase = predPtr + S.adj.length)
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : outBase + 2 * S.terminals.length + 2 < 2 ^ w)
    (h2_below_fr : ∀ a < fr, mem₂ a = mem₀ a)
    (h2_zero_out : ∀ a, outBase ≤ a → mem₂ a = 0)
    (h2Pred : ∀ u < S.adj.length, mem₂ (predPtr + u) =
      if ∃ p ∈ S.nonterminals, u ∈ S.adj.getD p [] then 1 else 0)
    (hd : FindSingletonInv st fr predPtr outBase S mem₂ d)
    (hc : (Cond.lt hiIdx hiK).Holds d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiOutPtr + hiA; hiB ← *hiB;
          if hiB = hiZero then [
            hiFoundSingle ← #1; hiOutPtr ← hiOutPtr + hiN; *hiOutPtr ← hiA;
            hiOutLen ← #1; hiFr ← hiOutPtr + hiOne; hiIdx ← hiK
          ] else [ hiIdx ← hiIdx + hiOne ]
        ] d z 11 ∧ FindSingletonInv st fr predPtr outBase S mem₂ z ∧
      S.terminals.length - z.regs hiIdx < S.terminals.length - d.regs hiIdx := by
  have hse := hstate.state_end_le; have htl := hwf.terminals_length_le
  have hi : d.regs hiIdx < S.terminals.length := by simpa only [Cond.holds_lt, hd.k_eq] using hc
  have hfs0 : d.regs hiFoundSingle = 0 := by
    rcases hd.found_zero_or_one with h0' | h1'
    · exact h0'
    · exfalso; have := (hd.found_one h1').left; omega
  obtain ⟨hdOutP, hdMem, hpre_none⟩ := hd.found_zero hfs0
  set i := d.regs hiIdx with hi_eq; set t := S.terminals[i]
  have ht_lt : t < S.adj.length := hwf.terminals_lt t (List.getElem_mem hi)
  have htm : d.mem (termBase st S.adj.length + i) = t := by
    rw [hdMem, h2_below_fr _ (by dsimp only [termBase, stateEnd] at hse ⊢; omega)]
    exact hstate.terms.get i hi
  have hpm : d.mem (predPtr + t) =
      if ∃ p ∈ S.nonterminals, t ∈ S.adj.getD p [] then 1 else 0 := by
    rw [hdMem]; exact h2Pred t ht_lt
  have hfT : Fits w (termBase st S.adj.length + i) :=
    fits_iff.mpr (by dsimp only [termBase, stateEnd] at hse ⊢; omega)
  have hfP : Fits w (predPtr + t) := fits_iff.mpr (by omega)
  by_cases hex : ∃ p ∈ S.nonterminals, t ∈ S.adj.getD p []
  · have hf_i1 : Fits w (i + 1) := fits_iff.mpr (by omega)
    have hnp_f : (S.nonterminals.all fun p => decide (t ∉ S.adj.getD p [])) = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, hp, htp⟩ := hex
        have := List.all_eq_true.mp h p hp
        simp only [decide_eq_true_eq] at this; exact this htp
    refine WP.exists_execWithin ?_
    wram_exec [hd.cand_eq, hdOutP, hd.zero_eq, hd.one_eq, hi_eq.symm, htm, hpm, ite_eq_left hex,
      hfT, hfP, hf_i1]
    exact ⟨⟨by wram_simp [hd.st_eq], by wram_simp [hd.n_eq], by wram_simp [hd.off_eq],
      by wram_simp [hd.edge_eq], by wram_simp [hd.k_eq], by wram_simp [hd.psPtr_eq],
      by wram_simp [hd.psLen_eq], by wram_simp [hd.cand_eq], by wram_simp [hd.one_eq],
      by wram_simp [hd.zero_eq], by wram_simp; omega, Or.inl (by wram_simp [hfs0]),
      fun _ => ⟨by wram_simp [hdOutP], by wram_simp [hdMem], by
        wram_simp; rw [List.take_succ_eq_append_getElem hi, List.find?_append, hpre_none,
          List.find?_singleton, hnp_f]; rfl⟩,
      fun h => by wram_simp [hfs0] at h⟩, by wram_simp; omega⟩
  · exact findSingleton_step_found houtBase hfit h2_zero_out hd hi hdOutP hdMem hpre_none hex htm
      (by rw [hpm, ite_eq_right hex]) hfT hfP

open Classical in
/-- Specification of the singleton-search loop in `findSingletonOrInitDCode`. -/
private theorem findSingletonLoop_spec {w st ℓ capE fr predPtr outBase : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {y₂ y₃₀ : Data 20}
    (hpredPtr : predPtr = fr + S.nonterminals.length)
    (houtBase : outBase = predPtr + S.adj.length)
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : outBase + 2 * S.terminals.length + 2 < 2 ^ w)
    (h30St : y₃₀.regs hiSt = st) (h30N : y₃₀.regs hiN = S.adj.length)
    (h30Off : y₃₀.regs hiOff = offBase st S.adj.length)
    (h30Edge : y₃₀.regs hiEdge = edgeBase st S.adj.length)
    (h30K : y₃₀.regs hiK = S.terminals.length) (h30PsP : y₃₀.regs hiPsPtr = fr)
    (h30PsL : y₃₀.regs hiPsLen = S.nonterminals.length)
    (h30OutP : y₃₀.regs hiOutPtr = predPtr)
    (h30TermP : y₃₀.regs hiCandPtr = termBase st S.adj.length)
    (h30FS : y₃₀.regs hiFoundSingle = 0) (h30Idx : y₃₀.regs hiIdx = 0)
    (h30One : y₃₀.regs hiOne = 1) (h30Zero : y₃₀.regs hiZero = 0)
    (h30Mem : y₃₀.mem = y₂.mem)
    (h2_below_fr : ∀ a < fr, y₂.mem a = mem₀ a)
    (h2_zero_out : ∀ a, outBase ≤ a → y₂.mem a = 0)
    (h2Pred : ∀ u < S.adj.length, y₂.mem (predPtr + u) =
      if ∃ p ∈ S.nonterminals, u ∈ S.adj.getD p [] then 1 else 0) :
    ∃ y₃, ExecWithin (B := .standard) w
        (.loop (.lt hiIdx hiK)
          ram[
            hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiOutPtr + hiA; hiB ← *hiB;
            if hiB = hiZero then [
              hiFoundSingle ← #1; hiOutPtr ← hiOutPtr + hiN; *hiOutPtr ← hiA;
              hiOutLen ← #1; hiFr ← hiOutPtr + hiOne; hiIdx ← hiK
            ] else [ hiIdx ← hiIdx + hiOne ]
          ]) y₃₀ y₃ (13 * S.terminals.length + 2) ∧
      y₃.regs hiSt = st ∧ y₃.regs hiN = S.adj.length ∧
      y₃.regs hiOff = offBase st S.adj.length ∧ y₃.regs hiEdge = edgeBase st S.adj.length ∧
      y₃.regs hiK = S.terminals.length ∧ y₃.regs hiPsPtr = fr ∧
      y₃.regs hiPsLen = S.nonterminals.length ∧ y₃.regs hiCandPtr = termBase st S.adj.length ∧
      y₃.regs hiOne = 1 ∧ y₃.regs hiZero = 0 ∧
      ((y₃.regs hiFoundSingle = 0 ∧ y₃.regs hiOutPtr = predPtr ∧ y₃.mem = y₂.mem ∧
          S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) = none) ∨
        (y₃.regs hiFoundSingle = 1 ∧ y₃.regs hiOutPtr = outBase ∧ y₃.regs hiOutLen = 1 ∧
          y₃.regs hiFr = outBase + 1 ∧
          (∃ t, S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) =
              some t ∧ Block.HoldsList outBase [t] y₃.mem) ∧
          (∀ a < outBase, y₃.mem a = y₂.mem a) ∧ (∀ a, outBase + 1 ≤ a → y₃.mem a = 0))) := by
  have hinitS : FindSingletonInv st fr predPtr outBase S y₂.mem y₃₀ :=
    ⟨h30St, h30N, h30Off, h30Edge, h30K, h30PsP, h30PsL, h30TermP, h30One, h30Zero, by omega,
     Or.inl h30FS, fun _ => ⟨h30OutP, h30Mem, by rw [h30Idx, List.take_zero, List.find?_nil]⟩,
     fun h => by omega⟩
  obtain ⟨y₃, h3b, hyi, hncS⟩ := ExecWithin.loop_invariant (T := 11)
    (FindSingletonInv st fr predPtr outBase S y₂.mem) (fun d => S.terminals.length - d.regs hiIdx)
    (fun _ hd hc => findSingleton_step hpredPtr houtBase hwf hstate hfit h2_below_fr h2_zero_out
      h2Pred hd hc) hinitS
  have hgeS : S.terminals.length ≤ y₃.regs hiIdx := by
    simpa only [Cond.holds_lt, hyi.k_eq, not_lt] using hncS
  have heqS : y₃.regs hiIdx = S.terminals.length := by have := hyi.idx_le; omega
  refine ⟨y₃, h3b.mono (by rw [h30Idx]; omega), hyi.st_eq, hyi.n_eq, hyi.off_eq, hyi.edge_eq,
    hyi.k_eq, hyi.psPtr_eq, hyi.psLen_eq, hyi.cand_eq, hyi.one_eq, hyi.zero_eq, ?_⟩
  rcases hyi.found_zero_or_one with hfs0 | hfs1
  · obtain ⟨h3OutP, h3Mem, hfind_none⟩ := hyi.found_zero hfs0
    rw [heqS, List.take_length] at hfind_none
    exact Or.inl ⟨hfs0, h3OutP, h3Mem, by convert hfind_none⟩
  · obtain ⟨_, h3OutP, h3OutL, h3Fr_eq, ⟨t, hfind_t, htH⟩, h3Below, h3Zero⟩ := hyi.found_one hfs1
    exact Or.inr ⟨hfs1, h3OutP, h3OutL, h3Fr_eq, ⟨t, by convert hfind_t, htH⟩, h3Below, h3Zero⟩

/-- Loop invariant for copying `S.terminals` into `[outBase, outBase + k)`. -/
private structure CopyTermsInv (st fr outBase : ℕ) (S : Algorithm.GLWState) (mem₂ : ℕ → ℕ)
    (d : Data 20) : Prop where
  st_eq : d.regs hiSt = st
  n_eq : d.regs hiN = S.adj.length
  off_eq : d.regs hiOff = offBase st S.adj.length
  edge_eq : d.regs hiEdge = edgeBase st S.adj.length
  k_eq : d.regs hiK = S.terminals.length
  psPtr_eq : d.regs hiPsPtr = fr
  psLen_eq : d.regs hiPsLen = S.nonterminals.length
  cur_eq : d.regs hiCurPtr = outBase
  cand_eq : d.regs hiCandPtr = termBase st S.adj.length
  found_eq : d.regs hiFoundSingle = 0
  one_eq : d.regs hiOne = 1
  idx_le : d.regs hiIdx ≤ S.terminals.length
  held : Block.HoldsList outBase (S.terminals.take (d.regs hiIdx)) d.mem
  frame_below : ∀ a < outBase, d.mem a = mem₂ a
  zero_above : ∀ a, outBase + d.regs hiIdx ≤ a → d.mem a = 0

/-- Helper: one iteration of the terminal-copying loop in `copyTerminalsLoop_spec`. -/
private theorem copyTerminals_step {w st ℓ capE fr predPtr outBase : ℕ}
    {S : Algorithm.GLWState} {mem₀ mem₂ : ℕ → ℕ} {d : Data 20}
    (hpredPtr : predPtr = fr + S.nonterminals.length)
    (houtBase : outBase = predPtr + S.adj.length)
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : outBase + 2 * S.terminals.length + 2 < 2 ^ w)
    (h2_below_fr : ∀ a < fr, mem₂ a = mem₀ a)
    (hd : CopyTermsInv st fr outBase S mem₂ d) (hc : (Cond.lt hiIdx hiK).Holds d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiCurPtr + hiIdx;
          *hiB ← hiA; hiIdx ← hiIdx + hiOne] d z 5 ∧
      CopyTermsInv st fr outBase S mem₂ z ∧
      S.terminals.length - z.regs hiIdx < S.terminals.length - d.regs hiIdx := by
  have hse := hstate.state_end_le; have htl := hwf.terminals_length_le
  have hi : d.regs hiIdx < S.terminals.length := by simpa only [Cond.holds_lt, hd.k_eq] using hc
  set i := d.regs hiIdx with hi_eq
  have htm : d.mem (termBase st S.adj.length + i) = S.terminals[i] := by
    rw [hd.frame_below _ (by dsimp only [termBase, stateEnd] at hse ⊢; omega),
      h2_below_fr _ (by dsimp only [termBase, stateEnd] at hse ⊢; omega)]
    exact hstate.terms.get i hi
  have hfT : Fits w (termBase st S.adj.length + i) :=
    fits_iff.mpr (by dsimp only [termBase, stateEnd] at hse ⊢; omega)
  have hfD : Fits w (outBase + i) := fits_iff.mpr (by omega)
  have hf1 : Fits w (i + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hd.cand_eq, hd.cur_eq, hd.one_eq, hi_eq.symm, htm, hfT, hfD, hf1]
  refine ⟨⟨by wram_simp [hd.st_eq], by wram_simp [hd.n_eq], by wram_simp [hd.off_eq],
    by wram_simp [hd.edge_eq], by wram_simp [hd.k_eq], by wram_simp [hd.psPtr_eq],
    by wram_simp [hd.psLen_eq], by wram_simp [hd.cur_eq], by wram_simp [hd.cand_eq],
    by wram_simp [hd.found_eq], by wram_simp [hd.one_eq], by wram_simp; omega, ?_, ?_, ?_⟩,
    by wram_simp; omega⟩
  · wram_simp; rw [List.take_succ_eq_append_getElem hi, Block.holdsList_append_iff]
    have hlen_t : (S.terminals.take i).length = i := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    refine ⟨hd.held.frame fun a _ ha2 => by
        rw [hlen_t] at ha2; exact Function.update_of_ne (by omega) _ _, ?_⟩
    rw [hlen_t, Block.holdsList_cons_iff]
    refine ⟨Function.update_self _ _ _, ?_⟩
    intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega
  · intro a ha; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hd.frame_below a ha
  · intro a ha; wram_simp at ha; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hd.zero_above a (by omega)

/-- Copies `S.terminals` into `[outBase, outBase + k)` when no singleton Hall-deficient terminal
was found. Inlined in `hallInitCode` rather than calling `copyArrayCode` because `hallInitCode`
reuses `hiA` for both address and value (2 scratch registers instead of 3) and tracks the
`ZeroAbove` invariant directly. -/
private theorem copyTerminalsLoop_spec {w st ℓ capE fr predPtr outBase : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {y₂ y₄₀ : Data 20}
    (hpredPtr : predPtr = fr + S.nonterminals.length)
    (houtBase : outBase = predPtr + S.adj.length)
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : outBase + 2 * S.terminals.length + 2 < 2 ^ w)
    (h40St : y₄₀.regs hiSt = st) (h40N : y₄₀.regs hiN = S.adj.length)
    (h40Off : y₄₀.regs hiOff = offBase st S.adj.length)
    (h40Edge : y₄₀.regs hiEdge = edgeBase st S.adj.length)
    (h40K : y₄₀.regs hiK = S.terminals.length) (h40PsP : y₄₀.regs hiPsPtr = fr)
    (h40PsL : y₄₀.regs hiPsLen = S.nonterminals.length) (h40Cur : y₄₀.regs hiCurPtr = outBase)
    (h40TermP : y₄₀.regs hiCandPtr = termBase st S.adj.length)
    (h40FS : y₄₀.regs hiFoundSingle = 0) (h40Idx : y₄₀.regs hiIdx = 0)
    (h40One : y₄₀.regs hiOne = 1) (h40Mem : y₄₀.mem = y₂.mem)
    (h2_below_fr : ∀ a < fr, y₂.mem a = mem₀ a)
    (h2_zero_out : ∀ a, outBase ≤ a → y₂.mem a = 0) :
    ∃ y₄, ExecWithin (B := .standard) w
        (.loop (.lt hiIdx hiK)
          ram[hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiCurPtr + hiIdx;
            *hiB ← hiA; hiIdx ← hiIdx + hiOne])
        y₄₀ y₄ (7 * S.terminals.length + 2) ∧
      y₄.regs hiSt = st ∧ y₄.regs hiN = S.adj.length ∧
      y₄.regs hiOff = offBase st S.adj.length ∧ y₄.regs hiEdge = edgeBase st S.adj.length ∧
      y₄.regs hiK = S.terminals.length ∧ y₄.regs hiPsPtr = fr ∧
      y₄.regs hiPsLen = S.nonterminals.length ∧ y₄.regs hiCurPtr = outBase ∧
      y₄.regs hiFoundSingle = 0 ∧
      Block.HoldsList outBase S.terminals y₄.mem ∧
      (∀ a < outBase, y₄.mem a = y₂.mem a) ∧
      (∀ a, outBase + S.terminals.length ≤ a → y₄.mem a = 0) := by
  have hinitC : CopyTermsInv st fr outBase S y₂.mem y₄₀ :=
    ⟨h40St, h40N, h40Off, h40Edge, h40K, h40PsP, h40PsL, h40Cur, h40TermP, h40FS, h40One, by omega,
     by rw [h40Idx, List.take_zero]; intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega,
     fun _ _ => by rw [h40Mem],
     fun a ha => by rw [h40Idx, Nat.add_zero] at ha; rw [h40Mem]; exact h2_zero_out a ha⟩
  obtain ⟨y₄, h4b, hyi, hncC⟩ := ExecWithin.loop_invariant (T := 5)
    (CopyTermsInv st fr outBase S y₂.mem) (fun d => S.terminals.length - d.regs hiIdx)
    (fun _ hd hc => copyTerminals_step hpredPtr houtBase hwf hstate hfit h2_below_fr hd hc) hinitC
  have hgeC : S.terminals.length ≤ y₄.regs hiIdx := by
    simpa only [Cond.holds_lt, hyi.k_eq, not_lt] using hncC
  have heqC : y₄.regs hiIdx = S.terminals.length := by have := hyi.idx_le; omega
  have h4H := hyi.held; have h4ZeroM := hyi.zero_above
  rw [heqC, List.take_length] at h4H; rw [heqC] at h4ZeroM
  exact ⟨y₄, h4b.mono (by rw [h40Idx]; omega), hyi.st_eq, hyi.n_eq, hyi.off_eq, hyi.edge_eq,
    hyi.k_eq, hyi.psPtr_eq, hyi.psLen_eq, hyi.cur_eq, hyi.found_eq, h4H, hyi.frame_below, h4ZeroM⟩

/-- Specification of the non-singleton branch of `findSingletonOrInitDCode`: initializes `curD`
with `S.terminals` and reserves `candD`. -/
private theorem copyTerminalsBranch_spec {w st ℓ capE fr predPtr outBase : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {y₂ y₃ : Data 20}
    (hpredPtr : predPtr = fr + S.nonterminals.length)
    (houtBase : outBase = predPtr + S.adj.length)
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : outBase + 2 * S.terminals.length + 2 < 2 ^ w)
    (h3St : y₃.regs hiSt = st) (h3N : y₃.regs hiN = S.adj.length)
    (h3Off : y₃.regs hiOff = offBase st S.adj.length)
    (h3Edge : y₃.regs hiEdge = edgeBase st S.adj.length)
    (h3K : y₃.regs hiK = S.terminals.length) (h3PsP : y₃.regs hiPsPtr = fr)
    (h3PsL : y₃.regs hiPsLen = S.nonterminals.length) (h3OutP : y₃.regs hiOutPtr = predPtr)
    (h3TermP : y₃.regs hiCandPtr = termBase st S.adj.length)
    (hfs0 : y₃.regs hiFoundSingle = 0) (h3One : y₃.regs hiOne = 1) (h3Mem : y₃.mem = y₂.mem)
    (h2_below_fr : ∀ a < fr, y₂.mem a = mem₀ a)
    (h2_zero_out : ∀ a, outBase ≤ a → y₂.mem a = 0) :
    ∃ y, ExecWithin (B := .standard) w
        (.seq ram[hiCurPtr ← hiOutPtr + hiN; hiIdx ← #0]
          (.seq
            (.loop (.lt hiIdx hiK)
              ram[hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiCurPtr + hiIdx;
                *hiB ← hiA; hiIdx ← hiIdx + hiOne])
            ram[hiDLen ← hiK; hiCandPtr ← hiCurPtr + hiK; hiOutPtr ← hiCurPtr;
              hiOutLen ← hiK; hiFr ← hiCandPtr + hiK]))
        y₃ y (7 * S.terminals.length + 9) ∧
      y.regs hiSt = st ∧ y.regs hiN = S.adj.length ∧
      y.regs hiOff = offBase st S.adj.length ∧ y.regs hiEdge = edgeBase st S.adj.length ∧
      y.regs hiK = S.terminals.length ∧ y.regs hiPsPtr = fr ∧
      y.regs hiPsLen = S.nonterminals.length ∧ y.regs hiCurPtr = outBase ∧
      y.regs hiDLen = S.terminals.length ∧ y.regs hiCandPtr = outBase + S.terminals.length ∧
      y.regs hiFoundSingle = 0 ∧ y.regs hiOutPtr = outBase ∧
      y.regs hiOutLen = S.terminals.length ∧ y.regs hiFr = outBase + 2 * S.terminals.length ∧
      Block.HoldsList outBase S.terminals y.mem ∧
      (∀ a < outBase, y.mem a = y₂.mem a) ∧
      (∀ a, outBase + S.terminals.length ≤ a → y.mem a = 0) := by
  have hpreCp : ∃ y₄₀, ExecWithin (B := .standard) w ram[hiCurPtr ← hiOutPtr + hiN; hiIdx ← #0]
      y₃ y₄₀ 2 ∧
      y₄₀.regs hiSt = st ∧ y₄₀.regs hiN = S.adj.length ∧
      y₄₀.regs hiOff = offBase st S.adj.length ∧ y₄₀.regs hiEdge = edgeBase st S.adj.length ∧
      y₄₀.regs hiK = S.terminals.length ∧ y₄₀.regs hiPsPtr = fr ∧
      y₄₀.regs hiPsLen = S.nonterminals.length ∧ y₄₀.regs hiCurPtr = outBase ∧
      y₄₀.regs hiCandPtr = termBase st S.adj.length ∧ y₄₀.regs hiFoundSingle = 0 ∧
      y₄₀.regs hiIdx = 0 ∧ y₄₀.regs hiOne = 1 ∧ y₄₀.mem = y₂.mem := by
    have hf0 : Fits w 0 := fits_iff.mpr (by omega)
    have hfOB : Fits w (predPtr + S.adj.length) := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_; wram_exec [h3OutP, h3N, hf0, hfOB]
    exact ⟨by wram_simp [h3St], by wram_simp [h3N], by wram_simp [h3Off], by wram_simp [h3Edge],
      by wram_simp [h3K], by wram_simp [h3PsP], by wram_simp [h3PsL], by wram_simp [houtBase],
      by wram_simp [h3TermP], by wram_simp [hfs0], by wram_simp, by wram_simp [h3One],
      by wram_simp [h3Mem]⟩
  obtain ⟨y₄₀, h4a, h40St, h40N, h40Off, h40Edge, h40K, h40PsP, h40PsL, h40Cur, h40TermP,
    h40FS, h40Idx, h40One, h40Mem⟩ := hpreCp
  obtain ⟨y₄, h4b, h4St, h4N, h4Off, h4Edge, h4K, h4PsP, h4PsL, h4Cur, h4FS,
    h4H, h4Fr, h4ZeroM⟩ := copyTerminalsLoop_spec (w := w) hpredPtr houtBase hwf hstate hfit
      h40St h40N h40Off h40Edge h40K h40PsP h40PsL h40Cur h40TermP h40FS h40Idx h40One h40Mem
      h2_below_fr h2_zero_out
  have htail : ∃ y, ExecWithin (B := .standard) w
      ram[hiDLen ← hiK; hiCandPtr ← hiCurPtr + hiK; hiOutPtr ← hiCurPtr;
        hiOutLen ← hiK; hiFr ← hiCandPtr + hiK] y₄ y 5 ∧
      y.regs hiSt = st ∧ y.regs hiN = S.adj.length ∧
      y.regs hiOff = offBase st S.adj.length ∧ y.regs hiEdge = edgeBase st S.adj.length ∧
      y.regs hiK = S.terminals.length ∧ y.regs hiPsPtr = fr ∧
      y.regs hiPsLen = S.nonterminals.length ∧ y.regs hiCurPtr = outBase ∧
      y.regs hiDLen = S.terminals.length ∧ y.regs hiCandPtr = outBase + S.terminals.length ∧
      y.regs hiFoundSingle = 0 ∧ y.regs hiOutPtr = outBase ∧
      y.regs hiOutLen = S.terminals.length ∧ y.regs hiFr = outBase + 2 * S.terminals.length ∧
      y.mem = y₄.mem := by
    have hf1 : Fits w (outBase + S.terminals.length) := fits_iff.mpr (by omega)
    have hf2 : Fits w (outBase + S.terminals.length + S.terminals.length) := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_; wram_exec [h4K, h4Cur, hf1, hf2]
    exact ⟨by wram_simp [h4St], by wram_simp [h4N], by wram_simp [h4Off], by wram_simp [h4Edge],
      by wram_simp [h4K], by wram_simp [h4PsP], by wram_simp [h4PsL], by wram_simp [h4Cur],
      by wram_simp, by wram_simp, by wram_simp [h4FS], by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp⟩
  obtain ⟨y, h4c, hySt, hyN, hyOff, hyEdge, hyK, hyPsP, hyPsL, hyCur, hyDL, hyCand,
    hyFS, hyOutP, hyOutL, hyFr, hyMem⟩ := htail
  exact ⟨y, (h4a.seq (h4b.seq h4c)).mono (by omega), hySt, hyN, hyOff, hyEdge, hyK,
    hyPsP, hyPsL, hyCur, hyDL, hyCand, hyFS, hyOutP, hyOutL, hyFr, hyMem ▸ h4H,
    fun a ha => (congrFun hyMem a).trans (h4Fr a ha),
    fun a ha => (congrFun hyMem a).trans (h4ZeroM a ha)⟩

open Classical in
/-- Helper: builds `HallInitPost` in the no-singleton branch of `findSingletonOrInitDCode`. -/
private theorem findSingletonOrInitD_none {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    {mem₀ : ℕ → ℕ} {y₂ y₃ : Data 20} (hwf : StateWellFormed S)
    (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 2 < 2 ^ w)
    (h3St : y₃.regs hiSt = st) (h3N : y₃.regs hiN = S.adj.length)
    (h3Off : y₃.regs hiOff = offBase st S.adj.length)
    (h3Edge : y₃.regs hiEdge = edgeBase st S.adj.length)
    (h3K : y₃.regs hiK = S.terminals.length) (h3PsP : y₃.regs hiPsPtr = fr)
    (h3PsL : y₃.regs hiPsLen = S.nonterminals.length)
    (h3OutP : y₃.regs hiOutPtr = fr + S.nonterminals.length)
    (h3TermP : y₃.regs hiCandPtr = termBase st S.adj.length)
    (hfs0 : y₃.regs hiFoundSingle = 0) (h3One : y₃.regs hiOne = 1) (h3Zero : y₃.regs hiZero = 0)
    (h3Mem : y₃.mem = y₂.mem) (h2_psH : Block.HoldsList fr S.nonterminals y₂.mem)
    (h2_below_fr : ∀ a < fr, y₂.mem a = mem₀ a)
    (h2_zero_out : ∀ a, fr + S.nonterminals.length + S.adj.length ≤ a → y₂.mem a = 0)
    (hfind_none :
      S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) = none) :
    ∃ y, ExecWithin (B := .standard) w
        (.branch (.eq hiFoundSingle hiZero)
          (.seq ram[hiCurPtr ← hiOutPtr + hiN; hiIdx ← #0]
            (.seq
              (.loop (.lt hiIdx hiK)
                ram[hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiCurPtr + hiIdx;
                  *hiB ← hiA; hiIdx ← hiIdx + hiOne])
              ram[hiDLen ← hiK; hiCandPtr ← hiCurPtr + hiK; hiOutPtr ← hiCurPtr;
                hiOutLen ← hiK; hiFr ← hiCandPtr + hiK]))
          (.op (.copy hiA hiA))) y₃ y (7 * S.terminals.length + 10) ∧
      HallInitPost st ℓ capE fr S mem₀ y := by
  have hbr : (Cond.eq hiFoundSingle hiZero).Holds y₃ := by simp only [Cond.holds_eq, hfs0, h3Zero]
  have hall_pred : ∀ t ∈ S.terminals, ∃ p ∈ S.nonterminals, t ∈ S.adj.getD p [] := by
    intro t ht; have hnp := List.find?_eq_none.mp hfind_none t ht; by_contra hno
    exact hnp (List.all_eq_true.mpr fun p hp => decide_eq_true fun h => hno ⟨p, hp, h⟩)
  have hk_le_m : S.terminals.length ≤ edgeCount S.adj :=
    terminals_length_le_edgeCount_of_all_pred hwf hall_pred
  obtain ⟨y, h4, hySt, hyN, hyOff, hyEdge, hyK, hyPsP, hyPsL, hyCur, hyDL, hyCand, hyFS,
    hyOutP, hyOutL, hyFr, hyH, hyBelowOB, hyZeroOB⟩ :=
    copyTerminalsBranch_spec (w := w) rfl rfl hwf hstate (by omega) h3St h3N h3Off h3Edge h3K
      h3PsP h3PsL h3OutP h3TermP hfs0 h3One h3Mem h2_below_fr h2_zero_out
  have hyFr_ge : fr ≤ y.regs hiFr := by rw [hyFr]; omega
  have hyFr_le :
      y.regs hiFr ≤ fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 1 := by
    rw [hyFr]; exact Nat.le_succ _
  have hyBelow : ∀ a < fr, y.mem a = mem₀ a := fun a ha =>
    (hyBelowOB a (by omega)).trans (h2_below_fr a ha)
  have hyZero : ∀ a, y.regs hiFr ≤ a → y.mem a = 0 := fun a ha => by
    rw [hyFr] at ha; exact hyZeroOB a (by omega)
  exact ⟨y, (ExecWithin.branch_pos hbr h4).mono (by omega),
    ⟨hySt, hyN, hyOff, hyEdge, hyK, hyPsP, hyPsL, hyFr_ge, hyFr_le, hyBelow, hyZero,
      hstate.frame_above_fr hwf hyFr_ge hyBelow hyZero,
      Or.inr ⟨hfind_none, hyFS,
        hyPsP ▸ h2_psH.frame fun a _ ha2 => hyBelowOB a (by omega),
        hyCur, hyDL, hyCur ▸ hyH, hyCand, hyFr, hk_le_m⟩⟩⟩

open Classical in
/-- Helper: builds `HallInitPost` in the singleton-found branch of `findSingletonOrInitDCode`. -/
private theorem findSingletonOrInitD_some {w st ℓ capE fr t : ℕ} {S : Algorithm.GLWState}
    {mem₀ mem₂ : ℕ → ℕ} {y₃ : Data 20} (hwf : StateWellFormed S)
    (hstate : HoldsState mem₀ st ℓ capE fr S)
    (h3St : y₃.regs hiSt = st) (h3N : y₃.regs hiN = S.adj.length)
    (h3Off : y₃.regs hiOff = offBase st S.adj.length)
    (h3Edge : y₃.regs hiEdge = edgeBase st S.adj.length)
    (h3K : y₃.regs hiK = S.terminals.length) (h3PsP : y₃.regs hiPsPtr = fr)
    (h3PsL : y₃.regs hiPsLen = S.nonterminals.length)
    (h3Zero : y₃.regs hiZero = 0) (hfs1 : y₃.regs hiFoundSingle = 1)
    (h3OutP : y₃.regs hiOutPtr = fr + S.nonterminals.length + S.adj.length)
    (h3OutL : y₃.regs hiOutLen = 1)
    (h3Fr_eq : y₃.regs hiFr = fr + S.nonterminals.length + S.adj.length + 1)
    (hfind_t :
      S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) = some t)
    (htH : Block.HoldsList (fr + S.nonterminals.length + S.adj.length) [t] y₃.mem)
    (h3Below : ∀ a < fr + S.nonterminals.length + S.adj.length, y₃.mem a = mem₂ a)
    (h3ZeroM : ∀ a, fr + S.nonterminals.length + S.adj.length + 1 ≤ a → y₃.mem a = 0)
    (h2_below_fr : ∀ a < fr, mem₂ a = mem₀ a) :
    ∃ y, ExecWithin (B := .standard) w
        (.branch (.eq hiFoundSingle hiZero)
          (.seq ram[hiCurPtr ← hiOutPtr + hiN; hiIdx ← #0]
            (.seq
              (.loop (.lt hiIdx hiK)
                ram[hiA ← hiCandPtr + hiIdx; hiA ← *hiA; hiB ← hiCurPtr + hiIdx;
                  *hiB ← hiA; hiIdx ← hiIdx + hiOne])
              ram[hiDLen ← hiK; hiCandPtr ← hiCurPtr + hiK; hiOutPtr ← hiCurPtr;
                hiOutLen ← hiK; hiFr ← hiCandPtr + hiK]))
          (.op (.copy hiA hiA))) y₃ y 3 ∧
      HallInitPost st ℓ capE fr S mem₀ y := by
  have hbr : ¬(Cond.eq hiFoundSingle hiZero).Holds y₃ := by
    simp only [Cond.holds_eq, hfs1, h3Zero]; exact Nat.one_ne_zero
  let y := y₃.set hiA (y₃.regs hiA)
  have h4 : ExecWithin (B := .standard) w (.op (.copy hiA hiA)) y₃ y 1 := ExecWithin.copy
  have hne : ∀ r : Fin 20, r ≠ hiA → y.regs r = y₃.regs r := fun r hr => by
    simp only [y, Data.set_regs, Function.update_of_ne hr]
  have hyFr : y.regs hiFr = fr + S.nonterminals.length + S.adj.length + 1 :=
    (hne hiFr (by decide)).trans h3Fr_eq
  have hyFr_ge : fr ≤ y.regs hiFr := by rw [hyFr]; omega
  have hyFr_le :
      y.regs hiFr ≤ fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 1 := by
    rw [hyFr]; omega
  have hyBelow : ∀ a < fr, y.mem a = mem₀ a := fun a ha => by
    rw [show y.mem a = y₃.mem a from rfl, h3Below a (by omega), h2_below_fr a ha]
  have hyZero : ∀ a, y.regs hiFr ≤ a → y.mem a = 0 := fun a ha => by
    rw [show y.mem a = y₃.mem a from rfl]; rw [hyFr] at ha; exact h3ZeroM a ha
  exact ⟨y, (ExecWithin.branch_neg hbr h4).mono (by omega),
    ⟨(hne hiSt (by decide)).trans h3St, (hne hiN (by decide)).trans h3N,
      (hne hiOff (by decide)).trans h3Off, (hne hiEdge (by decide)).trans h3Edge,
      (hne hiK (by decide)).trans h3K, (hne hiPsPtr (by decide)).trans h3PsP,
      (hne hiPsLen (by decide)).trans h3PsL, hyFr_ge, hyFr_le,
      hyBelow, hyZero, hstate.frame_above_fr hwf hyFr_ge hyBelow hyZero,
      Or.inl ⟨t, hfind_t, (hne hiFoundSingle (by decide)).trans hfs1,
        (hne hiOutPtr (by decide)).trans h3OutP, (hne hiOutLen (by decide)).trans h3OutL, hyFr,
        by rw [(hne hiOutPtr (by decide)).trans h3OutP]; exact htH⟩⟩⟩

open Classical in
/-- Specification of `findSingletonOrInitDCode`: scans for a singleton deficient terminal or
initializes `curD`/`candD`, in `20 * k + 20` instructions. -/
private theorem findSingletonOrInitDCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    {mem₀ : ℕ → ℕ} {y₂ : Data 20}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 2 < 2 ^ w)
    (h2St : y₂.regs hiSt = st) (h2N : y₂.regs hiN = S.adj.length)
    (h2Off : y₂.regs hiOff = offBase st S.adj.length)
    (h2Edge : y₂.regs hiEdge = edgeBase st S.adj.length)
    (h2K : y₂.regs hiK = S.terminals.length) (h2PsP : y₂.regs hiPsPtr = fr)
    (h2PsL : y₂.regs hiPsLen = S.nonterminals.length)
    (h2OutP : y₂.regs hiOutPtr = fr + S.nonterminals.length)
    (h2One : y₂.regs hiOne = 1) (h2Zero : y₂.regs hiZero = 0)
    (h2_psH : Block.HoldsList fr S.nonterminals y₂.mem)
    (h2Pred : ∀ u < S.adj.length, y₂.mem (fr + S.nonterminals.length + u) =
      if ∃ p ∈ S.nonterminals, u ∈ S.adj.getD p [] then 1 else 0)
    (h2_below_fr : ∀ a < fr, y₂.mem a = mem₀ a)
    (h2_zero_out : ∀ a, fr + S.nonterminals.length + S.adj.length ≤ a → y₂.mem a = 0) :
    ∃ y, ExecWithin w findSingletonOrInitDCode y₂ y (20 * S.terminals.length + 20) ∧
      HallInitPost st ℓ capE fr S mem₀ y := by
  have hse := hstate.state_end_le
  have hm6 : y₂.mem (st + 6) = termBase st S.adj.length := by
    rw [h2_below_fr _ (by dsimp only [stateEnd] at hse; omega)]; exact hstate.header.term_ptr_eq
  have hpreC : ∃ y₃₀, ExecWithin (B := .standard) w
      ram[hiA ← #6; hiA ← hiSt + hiA; hiCandPtr ← *hiA; hiFoundSingle ← #0; hiIdx ← #0]
      y₂ y₃₀ 5 ∧
      y₃₀.regs hiSt = st ∧ y₃₀.regs hiN = S.adj.length ∧
      y₃₀.regs hiOff = offBase st S.adj.length ∧ y₃₀.regs hiEdge = edgeBase st S.adj.length ∧
      y₃₀.regs hiK = S.terminals.length ∧ y₃₀.regs hiPsPtr = fr ∧
      y₃₀.regs hiPsLen = S.nonterminals.length ∧
      y₃₀.regs hiOutPtr = fr + S.nonterminals.length ∧
      y₃₀.regs hiCandPtr = termBase st S.adj.length ∧
      y₃₀.regs hiFoundSingle = 0 ∧ y₃₀.regs hiIdx = 0 ∧
      y₃₀.regs hiOne = 1 ∧ y₃₀.regs hiZero = 0 ∧ y₃₀.mem = y₂.mem := by
    have hf0 : Fits w 0 := fits_iff.mpr (by omega)
    have hf6 : Fits w 6 := fits_iff.mpr (by dsimp only [stateEnd] at hse; omega)
    have hfs6 : Fits w (st + 6) := fits_iff.mpr (by dsimp only [stateEnd] at hse; omega)
    refine WP.exists_execWithin ?_; wram_exec [h2St, hm6, hf0, hf6, hfs6]
    exact ⟨by wram_simp [h2St], by wram_simp [h2N], by wram_simp [h2Off], by wram_simp [h2Edge],
      by wram_simp [h2K], by wram_simp [h2PsP], by wram_simp [h2PsL], by wram_simp [h2OutP],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [h2One], by wram_simp [h2Zero],
      by wram_simp⟩
  obtain ⟨y₃₀, h3a, h30St, h30N, h30Off, h30Edge, h30K, h30PsP, h30PsL, h30OutP, h30TermP,
    h30FS, h30Idx, h30One, h30Zero, h30Mem⟩ := hpreC
  obtain ⟨y₃, h3b, h3St, h3N, h3Off, h3Edge, h3K, h3PsP, h3PsL, h3TermP, h3One, h3Zero, hout⟩ :=
    findSingletonLoop_spec (w := w) rfl rfl hwf hstate (by omega) h30St h30N h30Off h30Edge h30K
      h30PsP h30PsL h30OutP h30TermP h30FS h30Idx h30One h30Zero h30Mem
      h2_below_fr h2_zero_out h2Pred
  rcases hout with ⟨hfs0, h3OutP, h3Mem, hfind_none⟩ |
      ⟨hfs1, h3OutP, h3OutL, h3Fr_eq, ⟨t, hfind_t, htH⟩, h3Below, h3ZeroM⟩
  · obtain ⟨y, h4, hpost⟩ := findSingletonOrInitD_none (w := w) hwf hstate hfit h3St h3N h3Off
      h3Edge h3K h3PsP h3PsL h3OutP h3TermP hfs0 h3One h3Zero h3Mem h2_psH h2_below_fr
      h2_zero_out hfind_none
    exact ⟨y, (h3a.seq (h3b.seq h4)).mono (by omega), hpost⟩
  · obtain ⟨y, h4, hpost⟩ := findSingletonOrInitD_some (w := w) hwf hstate h3St h3N h3Off h3Edge
      h3K h3PsP h3PsL h3Zero hfs1 h3OutP h3OutL h3Fr_eq hfind_t htH h3Below h3ZeroM h2_below_fr
    exact ⟨y, (h3a.seq (h3b.seq h4)).mono (by omega), hpost⟩

open Classical in
/-- Specification of `hallInitCode`: extracts `ps = S.nonterminals`, tests for a singleton
deficient terminal, and otherwise initializes `curD = S.terminals` and `candD`, in
`11 * |alive| + 11 * |ps| + 7 * psDegSum + 20 * k + 50` instructions. -/
theorem hallInitCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data 20}
    (hSt : x.regs hiSt = st) (hFr : x.regs hiFr = fr)
    (hwf : StateWellFormed S) (hstate : HoldsState x.mem st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 2 < 2 ^ w) :
    ∃ y, ExecWithin w hallInitCode x y
        (11 * S.alive.length + 11 * S.nonterminals.length + 7 * psDegSum S.adj S.nonterminals +
          20 * S.terminals.length + 50) ∧
      HallInitPost st ℓ capE fr S x.mem y := by
  obtain ⟨y₁, h1, ⟨h1St, h1N, h1Off, h1Edge, h1K, h1PsP, h1PsL, h1One, h1Zero,
    h1PsH, h1Fr, h1ZeroM⟩⟩ := extractPsCode_spec (w := w) hSt hFr hwf hstate (by omega)
  obtain ⟨y₂, h2, ⟨h2St, h2N, h2Off, h2Edge, h2K, h2PsP, h2PsL, h2OutP, h2One, h2Zero,
    h2_psH, h2Pred, h2_below_fr, h2_zero_out⟩⟩ :=
    markPredCode_spec (w := w) hwf hstate (by omega) h1St h1N h1Off h1Edge h1K h1PsP h1PsL
      h1One h1Zero h1PsH h1Fr h1ZeroM
  obtain ⟨y, h3, hpost⟩ := findSingletonOrInitDCode_spec (w := w) hwf hstate hfit
    h2St h2N h2Off h2Edge h2K h2PsP h2PsL h2OutP h2One h2Zero h2_psH h2Pred
    h2_below_fr h2_zero_out
  exact ⟨y, (h1.seq (h2.seq h3)).mono (by omega), hpost⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
