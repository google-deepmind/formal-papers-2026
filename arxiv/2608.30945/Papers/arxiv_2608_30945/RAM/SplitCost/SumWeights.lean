/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumAdd
public import Papers.arxiv_2608_30945.RAM.Lib.NumBasic
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Total non-terminal weight summation on the word RAM

This file implements `SumWeights`: given a held non-terminal list `ps` and a weight pointer array
`HoldsWtPtrs`, it computes `W = (ps.map weight).sum` and `-W` in base `2 ^ ℓ` at the frontier via
`WriteZero`, `AddNum`, and `NegateNum` in
`(21 * numDigits ℓ W + 42) * ps.length + 7 * numDigits ℓ W + 34` instructions. Unlike
`RAM.Lib.SumNums` (which sums a contiguous array of number pointers and returns only `W`),
`SumWeights` dereferences weights indirectly through `ps` (`wtPtr[ps[i]]`) and also negates the
sum to return `-W`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure arithmetic helpers -/

/-- Prefix sums of `ps.map weight` are bounded by `(ps.map weight).sum`. -/
private theorem sum_take_map_le {ps : List ℕ} {weight : ℕ → ℕ} (j : ℕ) :
    ((ps.take j).map weight).sum ≤ (ps.map weight).sum := by
  conv_rhs => rw [← List.take_append_drop j ps, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- Each element `weight ps[j]` is bounded by `(ps.map weight).sum`. -/
private theorem getElem_weight_le_sum {ps : List ℕ} {weight : ℕ → ℕ} {j : ℕ}
    (hj : j < ps.length) : weight ps[j] ≤ (ps.map weight).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))

/-- Extending `ps.take j` by one element adds `weight ps[j]` to the mapped sum. -/
private theorem sum_take_succ_map {ps : List ℕ} {weight : ℕ → ℕ} {j : ℕ} (hj : j < ps.length) :
    ((ps.take (j + 1)).map weight).sum = ((ps.take j).map weight).sum + weight ps[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]

/-! ## `SumWeights`: compute `W = ∑_{v ∈ ps} weight v` and `-W` at the frontier -/

namespace SumWeights

/-- Number of non-terminals `|ps|` (preserved). -/
abbrev psLen : Fin 25 := 0
/-- Base address of the non-terminal list `ps` (preserved). -/
abbrev psAddr : Fin 25 := 1
/-- Base address of the weight pointer array `wtPtr` (preserved). -/
abbrev wtPtr : Fin 25 := 2
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 25 := 3
/-- Frontier address (advanced as numbers are allocated). -/
abbrev fr : Fin 25 := 4
/-- Output address holding `W`. -/
abbrev wAddr : Fin 25 := 5
/-- Output address holding `-W`. -/
abbrev negWAddr : Fin 25 := 6
/-- Constant `1`. -/
abbrev one : Fin 25 := 7
/-- Loop index over `0 .. psLen - 1`. -/
abbrev idx : Fin 25 := 8

/-- Register bank for `WriteZero` (`9..12`). -/
@[expose] def wzBank : Fin 4 → Fin 25 := fun r => ⟨9 + r.1, by omega⟩
/-- Register bank for `AddNum` (`9..24`). -/
@[expose] def addBank : Fin 16 → Fin 25 := fun r => ⟨9 + r.1, by omega⟩
/-- Register bank for `NegateNum` (`9..18`). -/
@[expose] def negBank : Fin 10 → Fin 25 := fun r => ⟨9 + r.1, by omega⟩

private theorem wzBank_injective : Function.Injective wzBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [wzBank] at this; omega)

private theorem addBank_injective : Function.Injective addBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [addBank] at this; omega)

private theorem negBank_injective : Function.Injective negBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [negBank] at this; omega)

/-- `WriteZero.fr` in the caller register file. -/
abbrev wzFr : Fin 25 := wzBank WriteZero.fr
/-- `WriteZero.outAddr` in the caller register file. -/
abbrev wzOut : Fin 25 := wzBank WriteZero.outAddr
/-- `AddNum.a` in the caller register file. -/
abbrev addA : Fin 25 := addBank AddNum.a
/-- `AddNum.b` in the caller register file. -/
abbrev addB : Fin 25 := addBank AddNum.b
/-- `AddNum.ell` in the caller register file. -/
abbrev addEll : Fin 25 := addBank AddNum.ell
/-- `AddNum.fr` in the caller register file. -/
abbrev addFr : Fin 25 := addBank AddNum.fr
/-- `AddNum.outAddr` in the caller register file. -/
abbrev addOut : Fin 25 := addBank AddNum.outAddr
/-- `NegateNum.src` in the caller register file. -/
abbrev negSrc : Fin 25 := negBank NegateNum.src
/-- `NegateNum.fr` in the caller register file. -/
abbrev negFr : Fin 25 := negBank NegateNum.fr
/-- `NegateNum.outAddr` in the caller register file. -/
abbrev negOut : Fin 25 := negBank NegateNum.outAddr

/-- Initialize the running sum `wAddr` to `0` at the frontier. -/
@[expose] def init : Code .standard 25 := ram[
  ⟪ram[ one ← #1; wzFr ← fr ]⟫;
  ⟪WriteZero.program.rename wzBank⟫;
  ⟪ram[ wAddr ← wzOut; fr ← wzFr; idx ← #0 ]⟫ ]

/-- One loop step: add `weight ps[idx]` to the running sum at `wAddr`. -/
@[expose] def body : Code .standard 25 := ram[
  ⟪ram[ addA ← wAddr; addB ← psAddr + idx; addB ← *addB; addB ← wtPtr + addB;
        addB ← *addB; addEll ← ell; addFr ← fr ]⟫;
  ⟪AddNum.program.rename addBank⟫;
  ⟪ram[ wAddr ← addOut; fr ← addFr; idx ← idx + one ]⟫ ]

/-- Negate the final sum `W` to write `-W` at `negWAddr`. -/
@[expose] def finish : Code .standard 25 := ram[
  ⟪ram[ negSrc ← wAddr; negFr ← fr ]⟫;
  ⟪NegateNum.program.rename negBank⟫;
  ⟪ram[ negWAddr ← negOut; fr ← negFr ]⟫ ]

/-- Compute `W = (ps.map weight).sum` at `wAddr` and `-W` at `negWAddr`. -/
@[expose] def program : Code .standard 25 := ram[
  ⟪init⟫;
  while idx < psLen do [ ⟪body⟫ ];
  ⟪finish⟫ ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `SumWeights.program`. -/
structure Spec (x y : Data 25) (ps : List ℕ) (weight : ℕ → ℕ) : Prop where
  /-- `psLen` is preserved. -/
  psLen_eq : y.regs psLen = x.regs psLen
  /-- `psAddr` is preserved. -/
  psAddr_eq : y.regs psAddr = x.regs psAddr
  /-- `wtPtr` is preserved. -/
  wtPtr_eq : y.regs wtPtr = x.regs wtPtr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- `wAddr` holds `W = (ps.map weight).sum`. -/
  holds_W : HoldsNum y.mem (y.regs wAddr) (x.regs ell) (ps.map weight).sum
  /-- The encoding of `W` lies below the final frontier. -/
  wAddr_le : y.regs wAddr + (encodeNum (x.regs ell) (ps.map weight).sum).length ≤ y.regs fr
  /-- `negWAddr` holds `-W`. -/
  holds_negW : HoldsInt y.mem (y.regs negWAddr) (x.regs ell) (-((ps.map weight).sum : ℤ))
  /-- The encoding of `-W` lies below the final frontier. -/
  negWAddr_le :
    y.regs negWAddr + (MinCostFlow.encodeInt (x.regs ell) (-((ps.map weight).sum : ℤ))).length ≤
      y.regs fr
  /-- Frontier does not decrease. -/
  fr_ge : x.regs fr ≤ y.regs fr
  /-- Frontier growth bound. -/
  fr_le : y.regs fr ≤
    x.regs fr + 2 + (ps.length + 1) * (2 + numDigits (x.regs ell) (ps.map weight).sum)
  /-- Memory outside `[x.regs fr, y.regs fr)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (y.regs fr)

private structure LoopInv (pAddr wPtr ℓ f₀ : ℕ) (ps : List ℕ) (weight : ℕ → ℕ)
    (m₀ : ℕ → ℕ) (j : ℕ) (s : Data 25) : Prop where
  psLen_eq : s.regs psLen = ps.length
  psAddr_eq : s.regs psAddr = pAddr
  wtPtr_eq : s.regs wtPtr = wPtr
  ell_eq : s.regs ell = ℓ
  one_eq : s.regs one = 1
  holds_w : HoldsNum s.mem (s.regs wAddr) ℓ ((ps.take j).map weight).sum
  wAddr_end : s.regs wAddr + 2 + numDigits ℓ ((ps.take j).map weight).sum = s.regs fr
  f0_le_fr : f₀ ≤ s.regs fr
  fr_le : s.regs fr ≤ f₀ + 2 + j * (2 + numDigits ℓ (ps.map weight).sum)
  frame : MemUnchangedOutside m₀ s.mem f₀ (s.regs fr)

/-- Execute `SumWeights.init` in 12 instructions and establish `LoopInv 0`. -/
private theorem init_spec {w ℓ : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {x : Data 25}
    (hpsLen : x.regs psLen = ps.length) (hell : x.regs ell = ℓ)
    (hfit1 : Fits w 1) (hfit2 : Fits w (x.regs fr + 2)) :
    ∃ s, ExecWithin w init x s 12 ∧
      LoopInv (x.regs psAddr) (x.regs wtPtr) ℓ (x.regs fr) ps weight x.mem 0 s ∧
      s.regs idx = 0 := by
  have hp1 : ∃ s₁, ExecWithin w (ram[ one ← #1; wzFr ← fr ] : Code .standard 25) x s₁ 2 ∧
      s₁.mem = x.mem ∧ s₁.regs wzFr = x.regs fr ∧ s₁.regs one = 1 ∧
      s₁.regs psLen = ps.length ∧ s₁.regs psAddr = x.regs psAddr ∧
      s₁.regs wtPtr = x.regs wtPtr ∧ s₁.regs ell = ℓ := by
    refine WP.exists_execWithin ?_
    wram_exec [hfit1]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp [hpsLen], by wram_simp,
      by wram_simp, by wram_simp [hell]⟩
  obtain ⟨s₁, hs1, hs1_mem, hs1_fr, hs1_one, hs1_pl, hs1_pa, hs1_wp, hs1_ell⟩ := hp1
  have hwz := WriteZero.exec (w := w) ℓ (s₁.comap wzBank)
    (by rw [Data.comap_regs]; exact hs1_fr ▸ hfit2)
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post wzBank_injective hwz
  have hlow : ∀ r : Fin 25, r.1 < 9 → s₂.regs r = s₁.regs r := fun r hr =>
    hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [wzBank] at this; omega
  have hwz_out : s₂.regs wzOut = x.regs fr := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.out_eq
  have hwz_fr : s₂.regs wzFr = x.regs fr + 2 := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.fr_eq
  have hwz_holds : HoldsNum s₂.mem (x.regs fr) ℓ 0 := by
    simpa only [Data.comap_mem, Data.comap_regs, hs1_fr] using hs2_spec.holds
  have hwz_frame : MemUnchangedOutside x.mem s₂.mem (x.regs fr) (x.regs fr + 2) := by
    simpa only [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr] using hs2_spec.frame
  have hp3 : ∃ s₃, ExecWithin w (ram[ wAddr ← wzOut; fr ← wzFr; idx ← #0 ] : Code .standard 25)
      s₂ s₃ 3 ∧
      LoopInv (x.regs psAddr) (x.regs wtPtr) ℓ (x.regs fr) ps weight x.mem 0 s₃ ∧
      s₃.regs idx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hwz_out, hwz_fr]
    refine ⟨⟨by wram_simp [hlow psLen (by decide), hs1_pl],
      by wram_simp [hlow psAddr (by decide), hs1_pa],
      by wram_simp [hlow wtPtr (by decide), hs1_wp],
      by wram_simp [hlow ell (by decide), hs1_ell],
      by wram_simp [hlow one (by decide), hs1_one], ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp [List.take_zero, List.map_nil, List.sum_nil]
      exact hwz_holds
    · wram_simp [List.take_zero, List.map_nil, List.sum_nil, numDigits_zero]
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; exact hwz_frame
  obtain ⟨s₃, hs3, hinv, hidx⟩ := hp3
  exact ⟨s₃, (hs1.seq (hs2.seq hs3)).mono (by omega), hinv, hidx⟩

/-- Phase 1 of `SumWeights.body`: load `wAddr`, `wtPtr[ps[j]]`, `ell`, and `fr` into `AddNum`. -/
private theorem body_phase1 {w pAddr wPtr ℓ f₀ : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s : Data 25} (hs : LoopInv pAddr wPtr ℓ f₀ ps weight m₀ (s.regs idx) s)
    (hj : s.regs idx < ps.length)
    (hp_read : s.mem (pAddr + s.regs idx) = ps[s.regs idx]'hj)
    (hw_read : s.mem (wPtr + ps[s.regs idx]'hj) = m₀ (wPtr + ps[s.regs idx]'hj))
    (hf_p : Fits w (pAddr + s.regs idx)) (hf_w : Fits w (wPtr + ps[s.regs idx]'hj)) :
    ∃ s₁, ExecWithin w
      (ram[ addA ← wAddr; addB ← psAddr + idx; addB ← *addB; addB ← wtPtr + addB;
            addB ← *addB; addEll ← ell; addFr ← fr ] : Code .standard 25) s s₁ 7 ∧
      s₁.mem = s.mem ∧ s₁.regs addA = s.regs wAddr ∧
      s₁.regs addB = m₀ (wPtr + ps[s.regs idx]'hj) ∧
      s₁.regs addEll = ℓ ∧ s₁.regs addFr = s.regs fr ∧
      (∀ r : Fin 25, r.1 < 9 → s₁.regs r = s.regs r) := by
  refine WP.exists_execWithin ?_
  wram_exec [hs.psAddr_eq, hs.wtPtr_eq, hs.ell_eq, hp_read, hw_read, hf_p, hf_w]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
  have h1 : r ≠ addA := fun h => by subst h; simp only [addA, addBank, AddNum.a] at hr; omega
  have h2 : r ≠ addB := fun h => by subst h; simp only [addB, addBank, AddNum.b] at hr; omega
  have h3 : r ≠ addEll := fun h => by subst h; simp only [addEll, addBank, AddNum.ell] at hr; omega
  have h4 : r ≠ addFr := fun h => by subst h; simp only [addFr, addBank, AddNum.fr] at hr; omega
  wram_simp [h1, h2, h3, h4]

/-- Phase 3 of `SumWeights.body`: update `wAddr`, `fr`, and `idx` from `AddNum`'s outputs. -/
private theorem body_phase3 {w pAddr wPtr ℓ f₀ j : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s s₂ : Data 25} (hℓ : 1 ≤ ℓ) (hj : j < ps.length)
    (hs : LoopInv pAddr wPtr ℓ f₀ ps weight m₀ j s) (hidx_eq : s.regs idx = j)
    (hs2_low : ∀ r : Fin 25, r.1 < 9 → s₂.regs r = s.regs r)
    (hs2_holds : HoldsNum s₂.mem (s.regs fr) ℓ (((ps.take j).map weight).sum + weight ps[j]))
    (hs2_out : s₂.regs addOut = s.regs fr)
    (hs2_fr : s₂.regs addFr = s.regs fr + 2 +
      numDigits ℓ (((ps.take j).map weight).sum + weight ps[j]))
    (hs2_frame : MemUnchangedOutside s.mem s₂.mem (s.regs fr)
      (s.regs fr + 2 + numDigits ℓ (((ps.take j).map weight).sum + weight ps[j])))
    (hf_j1 : Fits w (j + 1)) :
    ∃ z, ExecWithin w (ram[ wAddr ← addOut; fr ← addFr; idx ← idx + one ] : Code .standard 25)
      s₂ z 3 ∧ LoopInv pAddr wPtr ℓ f₀ ps weight m₀ (j + 1) z ∧ z.regs idx = j + 1 := by
  have hS1 : ((ps.take (j + 1)).map weight).sum = ((ps.take j).map weight).sum + weight ps[j] :=
    sum_take_succ_map hj
  have hnd_le : numDigits ℓ ((ps.take (j + 1)).map weight).sum ≤
      numDigits ℓ (ps.map weight).sum := numDigits_le_of_le hℓ (sum_take_map_le (j + 1))
  have h2pl : s₂.regs psLen = ps.length := (hs2_low psLen (by decide)).trans hs.psLen_eq
  have h2pa : s₂.regs psAddr = pAddr := (hs2_low psAddr (by decide)).trans hs.psAddr_eq
  have h2wp : s₂.regs wtPtr = wPtr := (hs2_low wtPtr (by decide)).trans hs.wtPtr_eq
  have h2ell : s₂.regs ell = ℓ := (hs2_low ell (by decide)).trans hs.ell_eq
  have h2one : s₂.regs one = 1 := (hs2_low one (by decide)).trans hs.one_eq
  have h2idx : s₂.regs idx = j := (hs2_low idx (by decide)).trans hidx_eq
  refine WP.exists_execWithin ?_
  wram_exec [h2one, h2idx, hs2_out, hs2_fr, hf_j1]
  refine ⟨⟨by wram_simp [h2pl], by wram_simp [h2pa], by wram_simp [h2wp], by wram_simp [h2ell],
    by wram_simp [h2one], ?_, ?_, ?_, ?_, ?_⟩, by wram_simp [h2idx]⟩
  · wram_simp [hS1]; exact hs2_holds
  · wram_simp [hS1]
  · wram_simp; have := hs.f0_le_fr; omega
  · wram_simp; rw [← hS1]; have := hs.fr_le; rw [Nat.succ_mul]; omega
  · wram_simp
    exact hs.frame.trans_adj hs2_frame hs.f0_le_fr (by omega)

/-- Phase 2 of `SumWeights.body`: invoke `AddNum.program` on `s₁` to add `weight ps[j]`. -/
private theorem body_phase2 {w pAddr wPtr ℓ f₀ j : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s s₁ : Data 25} (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hj : j < ps.length)
    (hs : LoopInv pAddr wPtr ℓ f₀ ps weight m₀ j s)
    (hwt_v : HoldsNum m₀ (m₀ (wPtr + ps[j])) ℓ (weight ps[j]) ∧
      m₀ (wPtr + ps[j]) + (encodeNum ℓ (weight ps[j])).length ≤ f₀)
    (hfit : Fits w (f₀ + 3 + (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum)))
    (hs1_mem : s₁.mem = s.mem) (hs1_a : s₁.regs addA = s.regs wAddr)
    (hs1_b : s₁.regs addB = m₀ (wPtr + ps[j])) (hs1_ell : s₁.regs addEll = ℓ)
    (hs1_fr : s₁.regs addFr = s.regs fr)
    (hs1_low : ∀ r : Fin 25, r.1 < 9 → s₁.regs r = s.regs r) :
    ∃ s₂, ExecWithin w (AddNum.program.rename addBank) s₁ s₂
        (21 * numDigits ℓ (ps.map weight).sum + 30) ∧
      (∀ r : Fin 25, r.1 < 9 → s₂.regs r = s.regs r) ∧
      HoldsNum s₂.mem (s.regs fr) ℓ (((ps.take j).map weight).sum + weight ps[j]) ∧
      s₂.regs addOut = s.regs fr ∧
      s₂.regs addFr = s.regs fr + 2 +
        numDigits ℓ (((ps.take j).map weight).sum + weight ps[j]) ∧
      MemUnchangedOutside s.mem s₂.mem (s.regs fr)
        (s.regs fr + 2 + numDigits ℓ (((ps.take j).map weight).sum + weight ps[j])) := by
  have hmax_le : max (numDigits ℓ ((ps.take j).map weight).sum) (numDigits ℓ (weight ps[j])) ≤
      numDigits ℓ (ps.map weight).sum :=
    max_le (numDigits_le_of_le hℓ (sum_take_map_le j))
      (numDigits_le_of_le hℓ (getElem_weight_le_sum hj))
  have hfit_add : Fits w (s.regs fr + 3 +
      max (numDigits ℓ ((ps.take j).map weight).sum) (numDigits ℓ (weight ps[j]))) := by
    refine hfit.of_le ?_
    have hfr := hs.fr_le
    have hmul : (j + 1) * (2 + numDigits ℓ (ps.map weight).sum) ≤
        (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul; omega
  have hw_holds : HoldsNum s.mem (m₀ (wPtr + ps[j])) ℓ (weight ps[j]) :=
    hwt_v.left.of_memUnchangedOutside_left hs.frame (by
      have := hwt_v.right; rw [encodeNum_length] at this; omega)
  have hadd := AddNum.exec (w := w) (u := ((ps.take j).map weight).sum) (v := weight ps[j])
    (s₁.comap addBank) (by rw [Data.comap_regs]; exact hs1_ell.symm ▸ hℓ)
    (by rw [Data.comap_regs]; exact hs1_ell.symm ▸ hf_pow)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, hs1_mem, hs1_a, hs1_ell]
        exact hs.holds_w)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, hs1_mem, hs1_b, hs1_ell]
        exact hw_holds)
    (by rw [Data.comap_regs, Data.comap_regs, Data.comap_regs, hs1_a, hs1_ell, hs1_fr]
        exact hs.wAddr_end.le)
    (by rw [Data.comap_regs, Data.comap_regs, Data.comap_regs, hs1_b, hs1_ell, hs1_fr]
        have h1 := hwt_v.right; have h2 := hs.f0_le_fr; rw [encodeNum_length] at h1; omega)
    (by rw [Data.comap_regs, Data.comap_regs, hs1_fr, hs1_ell]; exact hfit_add)
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post addBank_injective hadd
  have hs2_w : ExecWithin w (AddNum.program.rename addBank) s₁ s₂
      (21 * max (numDigits ℓ ((ps.take j).map weight).sum) (numDigits ℓ (weight ps[j])) + 30) := by
    simpa only [Data.comap_regs, hs1_ell] using hs2
  exact ⟨s₂, hs2_w.mono (by omega),
    fun r hr => by
      rw [hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [addBank] at this; omega,
        hs1_low r hr],
    by simpa only [Data.comap_mem, Data.comap_regs, hs1_fr, hs1_ell] using hs2_spec.holds,
    by simpa only [Data.comap_regs, hs1_fr] using hs2_spec.out_eq,
    by simpa only [Data.comap_regs, hs1_fr, hs1_ell] using hs2_spec.fr_eq,
    by simpa only [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr, hs1_ell] using hs2_spec.frame⟩

/-- One iteration of `SumWeights.body` takes at most `21 * numDigits ℓ W + 40` instructions. -/
private theorem body_spec {w n pAddr wPtr ℓ f₀ : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hps : Block.HoldsList pAddr ps m₀) (hps_le : pAddr + ps.length ≤ f₀)
    (hps_lt : ∀ v ∈ ps, v < n) (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hfit : Fits w (f₀ + 3 + (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum)))
    {s : Data 25} (hs : LoopInv pAddr wPtr ℓ f₀ ps weight m₀ (s.regs idx) s)
    (hlt : s.regs idx < ps.length) :
    ∃ z, ExecWithin w body s z (21 * numDigits ℓ (ps.map weight).sum + 40) ∧
      LoopInv pAddr wPtr ℓ f₀ ps weight m₀ (s.regs idx + 1) z ∧ z.regs idx = s.regs idx + 1 := by
  set j := s.regs idx with hj_def
  have hv_mem : ps[j] ∈ ps := List.getElem_mem hlt
  have hv_lt : ps[j] < n := hps_lt ps[j] hv_mem
  have hwt_v := hwt.at_mem ps[j] hv_mem hv_lt
  have hp_read : s.mem (pAddr + j) = ps[j] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hps.get j hlt
  have hw_read : s.mem (wPtr + ps[j]) = m₀ (wPtr + ps[j]) :=
    hs.frame.eq_of_lt (lt_of_lt_of_le (by omega) hwt.arr_le)
  have hf_w : Fits w (wPtr + ps[j]) := hfit.of_le (by have := hwt.arr_le; omega)
  obtain ⟨s₁, hs1, hs1_mem, hs1_a, hs1_b, hs1_ell, hs1_fr, hs1_low⟩ :=
    body_phase1 hs hlt hp_read hw_read (hfit.of_le (by omega)) hf_w
  obtain ⟨s₂, hs2, hs2_low, hs2_holds, hs2_out, hs2_fr, hs2_f⟩ :=
    body_phase2 hℓ hf_pow hlt hs hwt_v hfit hs1_mem hs1_a hs1_b hs1_ell hs1_fr hs1_low
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by
    have hmul : ps.length + 1 ≤ (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega)
  obtain ⟨z, hz, hinv, hidx⟩ := body_phase3 hℓ hlt hs hj_def.symm hs2_low hs2_holds hs2_out hs2_fr
    hs2_f hf_j1
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono (by omega), hinv, hidx⟩

/-- Phase 1–2 of `SumWeights.finish`: load `wAddr` and `fr` into `NegateNum` and run it. -/
private theorem finish_negate {w : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {x s : Data 25}
    (hs : LoopInv (x.regs psAddr) (x.regs wtPtr) (x.regs ell) (x.regs fr) ps weight x.mem
      ps.length s)
    (hfit : Fits w (x.regs fr + 3 +
      (ps.length + 1) * (2 + numDigits (x.regs ell) (ps.map weight).sum))) :
    ∃ s₁ s₂,
      ExecWithin w (ram[ negSrc ← wAddr; negFr ← fr ] : Code .standard 25) s s₁ 2 ∧
      ExecWithin w (NegateNum.program.rename negBank) s₁ s₂
        (7 * numDigits (x.regs ell) (ps.map weight).sum + 16) ∧
      (∀ r : Fin 25, r.1 < 9 → s₂.regs r = s.regs r) ∧
      s₂.regs negOut = s.regs fr ∧
      s₂.regs negFr = s.regs fr + 2 + numDigits (x.regs ell) (ps.map weight).sum ∧
      HoldsInt s₂.mem (s.regs fr) (x.regs ell) (-((ps.map weight).sum : ℤ)) ∧
      MemUnchangedOutside s.mem s₂.mem (s.regs fr)
        (s.regs fr + 2 + numDigits (x.regs ell) (ps.map weight).sum) := by
  have htake : ((ps.take ps.length).map weight).sum = (ps.map weight).sum := by
    rw [List.take_length]
  have hW_holds : HoldsNum s.mem (s.regs wAddr) (x.regs ell) (ps.map weight).sum :=
    htake ▸ hs.holds_w
  have hW_end : s.regs wAddr + 2 + numDigits (x.regs ell) (ps.map weight).sum = s.regs fr :=
    htake ▸ hs.wAddr_end
  have hp1 : ∃ s₁, ExecWithin w (ram[ negSrc ← wAddr; negFr ← fr ] : Code .standard 25) s s₁ 2 ∧
      s₁.mem = s.mem ∧ s₁.regs negSrc = s.regs wAddr ∧ s₁.regs negFr = s.regs fr ∧
      (∀ r : Fin 25, r.1 < 9 → s₁.regs r = s.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec
    refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
    have h1 : r ≠ negSrc := fun h => by
      subst h; simp only [negSrc, negBank, NegateNum.src] at hr; omega
    have h2 : r ≠ negFr := fun h => by
      subst h; simp only [negFr, negBank, NegateNum.fr] at hr; omega
    wram_simp [h1, h2]
  obtain ⟨s₁, hs1, hs1_mem, hs1_src, hs1_fr, hs1_low⟩ := hp1
  have hfit_neg : Fits w (s.regs fr + 2 + numDigits (x.regs ell) (ps.map weight).sum) := by
    refine hfit.of_le ?_; have := hs.fr_le; rw [Nat.add_mul, one_mul]; omega
  have hneg := NegateNum.exec (w := w) (ℓ := x.regs ell) (v := (ps.map weight).sum)
    (s₁.comap negBank)
    (by rw [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_src]; exact hW_holds)
    (by rw [Data.comap_regs, Data.comap_regs, hs1_src, hs1_fr]; exact hW_end.le)
    (by rw [Data.comap_regs, hs1_fr]; exact hfit_neg)
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post negBank_injective hneg
  exact ⟨s₁, s₂, hs1, hs2,
    fun r hr => by
      rw [hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [negBank] at this; omega,
        hs1_low r hr],
    by simpa only [Data.comap_regs, hs1_fr] using hs2_spec.out_eq,
    by simpa only [Data.comap_regs, hs1_fr] using hs2_spec.fr_eq,
    by simpa only [Data.comap_mem, Data.comap_regs, hs1_fr] using hs2_spec.holds,
    by simpa only [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr] using hs2_spec.frame⟩

/-- Execute `SumWeights.finish` after the loop to write `-W` at `negWAddr`. -/
private theorem finish_spec {w : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} {x s : Data 25}
    (hpsLen : x.regs psLen = ps.length)
    (hs : LoopInv (x.regs psAddr) (x.regs wtPtr) (x.regs ell) (x.regs fr) ps weight x.mem
      ps.length s)
    (hfit : Fits w (x.regs fr + 3 +
      (ps.length + 1) * (2 + numDigits (x.regs ell) (ps.map weight).sum))) :
    ∃ y, ExecWithin w finish s y (7 * numDigits (x.regs ell) (ps.map weight).sum + 20) ∧
      Spec x y ps weight := by
  have htake : ((ps.take ps.length).map weight).sum = (ps.map weight).sum := by
    rw [List.take_length]
  have hW_holds : HoldsNum s.mem (s.regs wAddr) (x.regs ell) (ps.map weight).sum :=
    htake ▸ hs.holds_w
  have hW_end : s.regs wAddr + 2 + numDigits (x.regs ell) (ps.map weight).sum = s.regs fr :=
    htake ▸ hs.wAddr_end
  obtain ⟨s₁, s₂, hs1, hs2, hs2_low, hneg_out, hneg_fr, hneg_holds, hneg_f⟩ :=
    finish_negate hs hfit
  have hp3 : ∃ y, ExecWithin w (ram[ negWAddr ← negOut; fr ← negFr ] : Code .standard 25) s₂ y 2 ∧
      Spec x y ps weight := by
    refine WP.exists_execWithin ?_
    wram_exec
    refine ⟨by wram_simp [hs2_low psLen (by decide), hs.psLen_eq, hpsLen],
      by wram_simp [hs2_low psAddr (by decide), hs.psAddr_eq],
      by wram_simp [hs2_low wtPtr (by decide), hs.wtPtr_eq],
      by wram_simp [hs2_low ell (by decide), hs.ell_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hs2_low wAddr (by decide)]
      exact hW_holds.of_memUnchangedOutside_left hneg_f hW_end.le
    · wram_simp [hs2_low wAddr (by decide), hneg_fr, encodeNum_length]; omega
    · wram_simp [hneg_out]; exact hneg_holds
    · wram_simp [hneg_out, hneg_fr, encodeInt_length, intDigits, numDigits, Int.natAbs_neg,
        Int.natAbs_natCast]; omega
    · wram_simp [hneg_fr]; have := hs.f0_le_fr; omega
    · wram_simp [hneg_fr]; have := hs.fr_le; rw [Nat.add_mul, one_mul]; omega
    · wram_simp [hneg_fr]; exact hs.frame.trans_adj hneg_f hs.f0_le_fr (by omega)
  obtain ⟨y, hy, hspec⟩ := hp3
  exact ⟨y, (hs1.seq (hs2.seq hy)).mono (by omega), hspec⟩

/-- `SumWeights.program` computes `W = (ps.map weight).sum` and `-W` at the frontier in
`(21 * numDigits ℓ W + 42) * ps.length + 7 * numDigits ℓ W + 34` instructions. -/
theorem exec {w n : ℕ} {ps : List ℕ} {weight : ℕ → ℕ} (x : Data 25)
    (hpsLen : x.regs psLen = ps.length) (hℓ : 1 ≤ x.regs ell)
    (hf_pow : Fits w (2 ^ x.regs ell))
    (hps : Block.HoldsList (x.regs psAddr) ps x.mem)
    (hps_le : x.regs psAddr + ps.length ≤ x.regs fr)
    (hps_lt : ∀ v ∈ ps, v < n)
    (hwt : HoldsWtPtrs x.mem (x.regs wtPtr) n (x.regs ell) (x.regs fr) ps weight)
    (hfit : Fits w (x.regs fr + 3 +
      (ps.length + 1) * (2 + numDigits (x.regs ell) (ps.map weight).sum))) :
    ∃ y, ExecWithin w program x y
        ((21 * numDigits (x.regs ell) (ps.map weight).sum + 42) * ps.length +
          7 * numDigits (x.regs ell) (ps.map weight).sum + 34) ∧
      Spec x y ps weight := by
  have hfit1 : Fits w 1 := hf_pow.of_le Nat.one_le_two_pow
  have hfit2 : Fits w (x.regs fr + 2) := hfit.of_le (by omega)
  obtain ⟨s₀, hs₀, hinv₀, hidx₀⟩ := init_spec hpsLen rfl hfit1 hfit2
  have hloop := ExecWithin.loop_count (w := w) (N := ps.length)
    (T := 21 * numDigits (x.regs ell) (ps.map weight).sum + 40)
    (x := s₀) (index := idx) (limit := psLen) (body := body)
    (LoopInv (x.regs psAddr) (x.regs wtPtr) (x.regs ell) (x.regs fr) ps weight x.mem)
    (fun _ ht => ht.psLen_eq)
    (fun _ ht hlt => body_spec hℓ hf_pow hps hps_le hps_lt hwt hfit ht hlt)
    (by rw [hidx₀]; exact Nat.zero_le _) (hidx₀ ▸ hinv₀)
  obtain ⟨s₁, hs₁, hinv₁, _⟩ := hloop
  rw [hidx₀, Nat.sub_zero] at hs₁
  obtain ⟨y, hy, hspec⟩ := finish_spec hpsLen hinv₁ hfit
  have hT : 12 + (ps.length * (21 * numDigits (x.regs ell) (ps.map weight).sum + 40 + 2) + 2 +
      (7 * numDigits (x.regs ell) (ps.map weight).sum + 20)) ≤
      (21 * numDigits (x.regs ell) (ps.map weight).sum + 42) * ps.length +
        7 * numDigits (x.regs ell) (ps.map weight).sum + 34 := by
    have h42 : 21 * numDigits (x.regs ell) (ps.map weight).sum + 40 + 2 =
        21 * numDigits (x.regs ell) (ps.map weight).sum + 42 := by omega
    rw [h42, Nat.mul_comm ps.length]; omega
  exact ⟨y, (hs₀.seq (hs₁.seq hy)).mono hT, hspec⟩

end SumWeights

end Papers.arxiv_2608_30945.RAM.SplitCost
