/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

/-!
# Output-list writer for Algorithm 4 (`writePartCode`)

Implements the word-RAM output routine (`outCode` of `WeightedSubroutines` in
`RAM/Weighted/MainLoop.lean`): given a held `GLWState` `S` at `st` with frontier `fr`, writes the
length-prefixed list `S.part` at `fr` (`*fr = n`, `*(fr + 1 + i) = S.part[i]` for `i < n`) in
`10 * (I.n + 1)` instructions and returns `outAddr = fr`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM

/-! ## Register layout of `writePartCode` (9 registers) -/

namespace OutReg

/-- Input: state pointer `st`. -/
abbrev rSt : Fin 9 := 0
/-- Input: frontier `fr`. -/
abbrev rFr : Fin 9 := 1
/-- Output: address of the length-prefixed `S.part` list (`fr`). -/
abbrev rOut : Fin 9 := 2
/-- Scratch: `n = S.adj.length`. -/
abbrev rN : Fin 9 := 3
/-- Scratch: base address of `S.part` (`partBase st n`). -/
abbrev rPart : Fin 9 := 4
/-- Loop index `0 .. n`. -/
abbrev rI : Fin 9 := 5
/-- Scratch register 1. -/
abbrev rT1 : Fin 9 := 6
/-- Scratch register 2. -/
abbrev rT2 : Fin 9 := 7
/-- Constant `1`. -/
abbrev rOne : Fin 9 := 8

end OutReg

open OutReg

/-- Body of `writePartCode`: copy `part[i]` to `*(out + 1 + i)` and increment `i` (6 ops). -/
@[expose] def writePartBody : Code .standard 9 := ram[
  rT1 ← rPart + rI;
  rT1 ← *rT1;
  rT2 ← rOut + rOne;
  rT2 ← rT2 + rI;
  *rT2 ← rT1;
  rI ← rI + rOne
]

/-- Structured word-RAM routine writing `S.part` as a length-prefixed list (`outputList`) at the
frontier `fr`, returning `fr` in `OutReg.rOut`. -/
@[expose] def writePartCode : Code .standard 9 :=
  Code.seq (ram[
    rOut ← rFr;
    rN ← *rSt;
    rT1 ← #10;
    rT1 ← rSt + rT1;
    rPart ← *rT1;
    *rOut ← rN;
    rOne ← #1;
    rI ← #0
  ]) <|
  .loop (.lt rI rN) writePartBody

/-- `writePartCode` uses no `rand` instruction. -/
theorem isRandFree_writePartCode : writePartCode.IsRandFree := by decide +kernel

/-- Helper: one iteration of `writePartBody` copies `S.part[i]` into `fr + 1 + i`. -/
private theorem writePartBody_step {I : WeightedInstance} {w st ℓ fr : ℕ}
    {S : Algorithm.GLWState} {mem0 : ℕ → ℕ}
    (hinv : GLWInv I S)
    (hS : HoldsState mem0 st ℓ I.m fr S)
    (hfit : Fits w (fr + I.n + 1))
    {z : Data 9}
    (hzOut : z.regs rOut = fr) (hzN : z.regs rN = I.n)
    (hzPart : z.regs rPart = partBase st I.n) (hzOne : z.regs rOne = 1)
    (hi : z.regs rI < I.n)
    (hzLen : z.mem fr = I.n)
    (hzPrefix : ∀ j (hj : j < z.regs rI),
      z.mem (fr + 1 + j) = S.part[j]'(by rw [hinv.part_len]; omega))
    (hzUnch : Lib.MemUnchangedOutside mem0 z.mem fr (fr + 1 + z.regs rI)) :
    ∃ y, ExecWithin w writePartBody z y 6 ∧
      y.regs rOut = fr ∧ y.regs rN = I.n ∧
      y.regs rPart = partBase st I.n ∧ y.regs rOne = 1 ∧
      y.regs rI = z.regs rI + 1 ∧
      y.mem fr = I.n ∧
      (∀ j (hj : j < z.regs rI + 1),
        y.mem (fr + 1 + j) = S.part[j]'(by rw [hinv.part_len]; omega)) ∧
      Lib.MemUnchangedOutside mem0 y.mem fr (fr + 1 + (z.regs rI + 1)) := by
  have hfr_ge : stateEnd st I.n I.m ≤ fr := by simpa only [hinv.adj_len] using hS.state_end_le
  have hpart_i : z.mem (partBase st I.n + z.regs rI) =
      S.part[z.regs rI]'(by rw [hinv.part_len]; exact hi) := by
    have hlt : partBase st I.n + z.regs rI < fr := by
      dsimp only [partBase, stateEnd] at hfr_ge ⊢; omega
    rw [hzUnch.eq_of_lt hlt]
    have hget := hS.part.get (z.regs rI) (by rw [hinv.part_len]; exact hi)
    simpa only [hinv.adj_len] using hget
  have hf_src : Fits w (partBase st I.n + z.regs rI) :=
    hfit.of_le (by dsimp only [partBase, stateEnd] at hfr_ge ⊢; omega)
  have hf_dst : Fits w (fr + 1 + z.regs rI) := hfit.of_le (by omega)
  have hf_i1 : Fits w (z.regs rI + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold writePartBody
  wram_exec [hzOut, hzN, hzPart, hzOne, hpart_i, hf_src, hf_dst, hf_i1]
  refine ⟨by wram_simp [hzOut], by wram_simp [hzN], by wram_simp [hzPart], by wram_simp [hzOne],
    by wram_simp, ?_, fun j hj => ?_, ?_⟩
  · wram_simp [hzLen]
  · by_cases hje : j = z.regs rI
    · subst hje; wram_simp
    · wram_simp; exact hzPrefix j (by omega)
  · wram_simp
    exact (hzUnch.mono le_rfl (by omega)).update (by omega) (by omega)

/-- Specification of `writePartCode`: matches `WeightedSubroutines.IsValid.out_spec` with
`cOut = 10`. -/
theorem writePartCode_spec {I : WeightedInstance} {w st ℓ fr : ℕ}
    {S : Algorithm.GLWState} {x : Data 9}
    (hinv : GLWInv I S)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs rSt = st) (hrFr : x.regs rFr = fr)
    (hfit : Fits w (fr + I.n + 1)) :
    ∃ y, ExecWithin w writePartCode x y (10 * (I.n + 1)) ∧
      outputList y.mem (y.regs rOut) = S.part ∧
      Fits w (y.regs rOut + S.part.length) := by
  have hfr_ge : stateEnd st I.n I.m ≤ fr := by simpa only [hinv.adj_len] using hS.state_end_le
  have hN_eq : x.mem st = I.n := by
    simpa only [hdrN, Nat.add_zero, hinv.adj_len] using hS.header.n_eq
  have hP_eq : x.mem (st + 10) = partBase st I.n := by
    simpa only [hdrPartPtr, hinv.adj_len] using hS.header.part_ptr_eq
  have hf10 : Fits w (st + 10) := hfit.of_le (by dsimp only [stateEnd] at hfr_ge; omega)
  refine WP.exists_execWithin ?_
  unfold writePartCode
  wram_exec [hrSt, hrFr, hN_eq, hP_eq, hf10]
  refine WP.name fun z0 hz0 => ?_
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt rI rN) (body := writePartBody)
    (I := fun z =>
      z.regs rOut = fr ∧ z.regs rN = I.n ∧ z.regs rPart = partBase st I.n ∧
      z.regs rOne = 1 ∧ z.regs rI ≤ I.n ∧ z.mem fr = I.n ∧
      (∀ j (_ : j < z.regs rI) (hjn : j < I.n),
        z.mem (fr + 1 + j) = S.part[j]'(by rw [hinv.part_len]; exact hjn)) ∧
      Lib.MemUnchangedOutside x.mem z.mem fr (fr + 1 + z.regs rI))
    (μ := fun z => I.n - z.regs rI) (T := 6) (x := z0)
  obtain ⟨y, hyExec, hIy, hnot⟩ := hloop (by
    intro z ⟨hzOut, hzN, hzPart, hzOne, hzIle, hzLen, hzPre, hzUnch⟩ hc
    have hi : z.regs rI < I.n := by simp only [Cond.Holds] at hc; omega
    obtain ⟨y, hyE, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      writePartBody_step hinv hS hfit hzOut hzN hzPart hzOne hi hzLen
        (fun j hj => hzPre j hj (by omega)) hzUnch
    exact ⟨y, hyE, ⟨h1, h2, h3, h4, by omega, h6, fun j hj _ => h7 j (by omega),
      by rw [h5]; exact h8⟩, by omega⟩)
    ⟨by rw [hz0]; wram_simp [hrFr], by rw [hz0]; wram_simp, by rw [hz0]; wram_simp,
      by rw [hz0]; wram_simp, by rw [hz0]; wram_simp; exact Nat.zero_le _,
      by rw [hz0]; wram_simp [hrFr],
      fun j hj _ => by rw [hz0] at hj; wram_simp at hj,
      by rw [hz0]; wram_simp [hrFr]
         exact (Lib.MemUnchangedOutside.refl x.mem fr (fr + 1)).update le_rfl (by omega)⟩
  obtain ⟨hyOut, hyN, _, _, hyIle, hyLen, hyPre, _⟩ := hIy
  have hyI : y.regs rI = I.n := by simp only [Cond.Holds] at hnot; omega
  have hmu : I.n - z0.regs rI = I.n := by rw [hz0]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hmu])) ?_
  refine ⟨by omega, ?_, ?_⟩
  · rw [hyOut, outputList_eq_iff]
    refine ⟨by rw [hyLen, hinv.part_len], fun i => ?_⟩
    have hi' : i.1 < y.regs rI := by rw [hyI, ← hinv.part_len]; exact i.isLt
    exact hyPre i.1 hi' (by rw [← hinv.part_len]; exact i.isLt)
  · rw [hyOut, hinv.part_len]
    exact hfit.of_le (by omega)

end Papers.arxiv_2608_30945.RAM.Weighted

end
