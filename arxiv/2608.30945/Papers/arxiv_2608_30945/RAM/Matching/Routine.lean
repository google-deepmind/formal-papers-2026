/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.Decode
public import Papers.arxiv_2608_30945.RAM.Matching.Network

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# End-to-end matching routine on the word RAM

Combines the matching network writer (`RAM/Matching/Network.lean`), the flow oracle call
(`RAM/Call/Flow.lean`), and the matching decoder (`RAM/Matching/Decode.lean`) into a single
word-RAM subroutine computing `ramMatchingOracle F adj ps ts`:

* `matchingRoutineCSR F : Code .standard (matchRoutineRegs F)`: from a CSR graph
  `Weighted.HoldsCSR`, arrays `ps`, `ts`, and frontier `fr`, writes `none` (`mrFound = 0`) or a
  saturating matching `M` (`mrFound = 1`, `HoldsMatching` at `mrOutPtr`), advances `mrFr` to `fr'`
  with `[fr', ∞)` still zeroed and `< fr` untouched, in time
  `O(n + psDegSum adj ps + |ps| + |ts| + 1)` plus
  `flowCallConst F * (timeBound F.K F.ε I + |I.encode| + 1)`.
* `matchingRoutine F : Code .standard (matchRoutineRegs F + 1)`: wrapper reading `n`, `offPtr`,
  `edgePtr` from a graph held as `HoldsGraph` (`RAM/Essential/Layout.lean`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow

/-! ## Register layout and register embeddings -/

/-- Total number of registers used by `matchingRoutineCSR F`: `24` matching/decoder registers plus
the `flowRegs F` registers of `callFlow F`. -/
@[expose] def matchRoutineRegs (F : FlowOracle) : ℕ :=
  24 + flowRegs F

namespace MatchRoutineReg

variable (F : FlowOracle)

/-- Number of vertices `n = adj.length` (preserved). -/
abbrev mrN : Fin (matchRoutineRegs F) := ⟨0, by unfold matchRoutineRegs; omega⟩
/-- CSR offset array base pointer (preserved). -/
abbrev mrOff : Fin (matchRoutineRegs F) := ⟨1, by unfold matchRoutineRegs; omega⟩
/-- CSR edge target array base pointer (preserved). -/
abbrev mrEdge : Fin (matchRoutineRegs F) := ⟨2, by unfold matchRoutineRegs; omega⟩
/-- Pre-terminal list `ps` base pointer (preserved). -/
abbrev mrPsPtr : Fin (matchRoutineRegs F) := ⟨3, by unfold matchRoutineRegs; omega⟩
/-- Pre-terminal count `ps.length` (preserved). -/
abbrev mrPsLen : Fin (matchRoutineRegs F) := ⟨4, by unfold matchRoutineRegs; omega⟩
/-- Terminal list `ts` base pointer (preserved). -/
abbrev mrTsPtr : Fin (matchRoutineRegs F) := ⟨5, by unfold matchRoutineRegs; omega⟩
/-- Terminal count `ts.length` (preserved). -/
abbrev mrTsLen : Fin (matchRoutineRegs F) := ⟨6, by unfold matchRoutineRegs; omega⟩
/-- Internal: `inTs` flag array base pointer (initial `fr`). -/
abbrev mrInTs : Fin (matchRoutineRegs F) := ⟨7, by unfold matchRoutineRegs; omega⟩
/-- Internal: flow window base `b`, later flow answer address `outAddr`. -/
abbrev mrBase : Fin (matchRoutineRegs F) := ⟨8, by unfold matchRoutineRegs; omega⟩
/-- Internal: limb width `I.limbWidth` saved before `callFlow F`. -/
abbrev mrEll : Fin (matchRoutineRegs F) := ⟨9, by unfold matchRoutineRegs; omega⟩
/-- Frontier address (input `fr`, updated to `fr'`). -/
abbrev mrFr : Fin (matchRoutineRegs F) := ⟨10, by unfold matchRoutineRegs; omega⟩
/-- Output flag: `1` if `ramMatchingOracle F adj ps ts` is `some _`, `0` otherwise. -/
abbrev mrFound : Fin (matchRoutineRegs F) := ⟨11, by unfold matchRoutineRegs; omega⟩
/-- Output pointer to `HoldsMatching` when `mrFound = 1`. -/
abbrev mrOutPtr : Fin (matchRoutineRegs F) := ⟨12, by unfold matchRoutineRegs; omega⟩
/-- Bridge scratch register A. -/
abbrev mrTmpA : Fin (matchRoutineRegs F) := ⟨20, by unfold matchRoutineRegs; omega⟩
/-- Bridge scratch register B. -/
abbrev mrTmpB : Fin (matchRoutineRegs F) := ⟨21, by unfold matchRoutineRegs; omega⟩

/-- Embed the `20` registers of `writeMatchingNetworkCSRCode` into `matchRoutineRegs F`. -/
@[expose] def netMap (i : Fin 20) : Fin (matchRoutineRegs F) :=
  ⟨i.1, by unfold matchRoutineRegs; omega⟩

/-- Embed the `24` registers of `decodeMatchingCode` into `matchRoutineRegs F`. -/
@[expose] def decMap (i : Fin 24) : Fin (matchRoutineRegs F) :=
  ⟨i.1, by unfold matchRoutineRegs; omega⟩

/-- Embed the `flowRegs F` registers of `callFlow F` into `matchRoutineRegs F` (disjoint from
`0..23`). -/
@[expose] def flowMap (i : Fin (flowRegs F)) : Fin (matchRoutineRegs F) :=
  ⟨24 + i.1, by unfold matchRoutineRegs; omega⟩

/-- `netMap F` is injective. -/
theorem netMap_injective : Function.Injective (netMap F) := fun _ _ h =>
  Fin.ext (by simpa only [netMap, Fin.mk.injEq] using h)

/-- `decMap F` is injective. -/
theorem decMap_injective : Function.Injective (decMap F) := fun _ _ h =>
  Fin.ext (by simpa only [decMap, Fin.mk.injEq] using h)

/-- `flowMap F` is injective. -/
theorem flowMap_injective : Function.Injective (flowMap F) := fun _ _ h =>
  Fin.ext (by
    have hval : 24 + _ = 24 + _ := congrArg Fin.val h
    omega)

end MatchRoutineReg

open MatchRoutineReg

/-! ## Programs: `matchingRoutineCSR` and `matchingRoutine` -/

/-- Upper bound on the frontier advance of one call to `matchingRoutineCSR F`. -/
@[expose] def matchingFrontierDelta (F : FlowOracle) (adj : List (List ℕ)) (ps ts : List ℕ) : ℕ :=
  2 * adj.length + 2 + 2 ^ wordSize F.c (matchingFlowInstance adj ps ts).encode +
    (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length

/-- Bridge 1: load `I.limbWidth` from `*(b + 1)` into `mrEll` and copy `b` into `callFlow`'s
base register. -/
@[expose] def matchBridge1 (F : FlowOracle) : Code .standard (matchRoutineRegs F) :=
  let rA := mrTmpA F
  let rB := mrTmpB F
  let rBase := mrBase F
  let rEll := mrEll F
  let fBase := flowMap F (FlowReg.base F)
  ram[
    rA ← #1;
    rB ← rBase + rA;
    rEll ← *rB;
    fBase ← rBase
  ]

/-- Bridge 2: compute `fr₁ = b + (1 <<< w_P)` into `mrFr` and copy `outAddr` into `mrBase`. -/
@[expose] def matchBridge2 (F : FlowOracle) : Code .standard (matchRoutineRegs F) :=
  let rA := mrTmpA F
  let rB := mrTmpB F
  let rBase := mrBase F
  let rFr := mrFr F
  let fW := flowMap F (FlowReg.width F)
  let fOut := flowMap F (FlowReg.outAddr F)
  ram[
    rA ← #1;
    rB ← fW;
    rA ← rA <<< rB;
    rFr ← rBase + rA;
    rBase ← fOut
  ]

/-- End-to-end matching subroutine on a CSR graph: writes `matchingFlowInstance adj ps ts`,
invokes `callFlow F`, and decodes `ramMatchingOracle F adj ps ts`. -/
@[expose] def matchingRoutineCSR (F : FlowOracle) : Code .standard (matchRoutineRegs F) :=
  .seq (.op (.copy (mrInTs F) (mrFr F)))
    (.seq (writeMatchingNetworkCSRCode.rename (netMap F))
      (.seq (matchBridge1 F)
        (.seq ((callFlow F).rename (flowMap F))
          (.seq (matchBridge2 F)
            (decodeMatchingCode.rename (decMap F))))))

/-- `matchingRoutineCSR F` contains no `rand` instruction. -/
theorem isRandFree_matchingRoutineCSR (F : FlowOracle) :
    (matchingRoutineCSR F).IsRandFree :=
  ⟨trivial, RAM.isRandFree_rename (netMap F) isRandFree_writeMatchingNetworkCSRCode,
   ⟨trivial, trivial, trivial, trivial⟩,
   RAM.isRandFree_rename (flowMap F) (isRandFree_callFlow F),
   ⟨trivial, trivial, trivial, trivial, trivial⟩,
   RAM.isRandFree_rename (decMap F) isRandFree_decodeMatchingCode⟩

/-- Register holding the `HoldsGraph` base address `g` in `matchingRoutine F`. -/
abbrev mrGraphG (F : FlowOracle) : Fin (matchRoutineRegs F + 1) :=
  Fin.last (matchRoutineRegs F)

/-- Embed the `21` registers of `unpackGraphCode` into `matchRoutineRegs F + 1` (mapping
`0..19` to `0..19` and `rGraphG = 20` to `mrGraphG F`). -/
@[expose] def unpackMap (F : FlowOracle) (i : Fin 21) : Fin (matchRoutineRegs F + 1) :=
  if h : i.1 < 20 then (netMap F ⟨i.1, h⟩).castSucc else mrGraphG F

/-- `unpackMap F` is injective. -/
theorem unpackMap_injective (F : FlowOracle) : Function.Injective (unpackMap F) := by
  intro a b hab
  unfold unpackMap at hab
  split_ifs at hab with ha hb
  · have := congrArg Fin.val hab
    simp only [Fin.val_castSucc, netMap] at this
    exact Fin.ext this
  · have := congrArg Fin.val hab
    simp only [Fin.val_castSucc, netMap, mrGraphG, Fin.val_last, matchRoutineRegs] at this
    omega
  · have := congrArg Fin.val hab
    simp only [Fin.val_castSucc, netMap, mrGraphG, Fin.val_last, matchRoutineRegs] at this
    omega
  · exact Fin.ext (by omega)

/-- End-to-end matching subroutine taking a graph held as `HoldsGraph` at `mrGraphG F`. -/
@[expose] def matchingRoutine (F : FlowOracle) : Code .standard (matchRoutineRegs F + 1) :=
  .seq (unpackGraphCode.rename (unpackMap F)) ((matchingRoutineCSR F).rename Fin.castSucc)

/-- `matchingRoutine F` contains no `rand` instruction. -/
theorem isRandFree_matchingRoutine (F : FlowOracle) : (matchingRoutine F).IsRandFree :=
  ⟨RAM.isRandFree_rename (unpackMap F) (by decide +kernel),
   RAM.isRandFree_rename Fin.castSucc (isRandFree_matchingRoutineCSR F)⟩

/-! ## Postcondition and specifications -/

/-- Postcondition of `matchingRoutineCSR F`: computes `ramMatchingOracle F adj ps ts`, writes the
matching pairs at `mrOutPtr` when `some M`, advances `mrFr` by at most `matchingFrontierDelta`,
preserves all memory `< fr`, and leaves `[fr', ∞)` zeroed. -/
structure MatchRoutinePost (F : FlowOracle) (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem₀ : ℕ → ℕ)
    (y : Data (matchRoutineRegs F)) : Prop where
  /-- Graph and list input registers are preserved. -/
  regs_in : y.regs (mrN F) = adj.length ∧ y.regs (mrOff F) = offPtr ∧
    y.regs (mrEdge F) = edgePtr ∧ y.regs (mrPsPtr F) = psPtr ∧ y.regs (mrPsLen F) = ps.length ∧
    y.regs (mrTsPtr F) = tsPtr ∧ y.regs (mrTsLen F) = ts.length
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ y.regs (mrFr F)
  /-- Frontier advances by at most `matchingFrontierDelta F adj ps ts`. -/
  fr_le : y.regs (mrFr F) ≤ fr + matchingFrontierDelta F adj ps ts
  /-- `mrFound = 1` iff `ramMatchingOracle F adj ps ts` returns `some _`. -/
  found_eq : y.regs (mrFound F) = if (ramMatchingOracle F adj ps ts).isSome then 1 else 0
  /-- When `ramMatchingOracle F adj ps ts = some M`, `mrOutPtr` holds `M` inside `[fr, fr')`. -/
  holds_some : ∀ M, ramMatchingOracle F adj ps ts = some M →
    fr ≤ y.regs (mrOutPtr F) ∧ y.regs (mrOutPtr F) + 2 * M.length ≤ y.regs (mrFr F) ∧
      HoldsMatching y.mem (y.regs (mrOutPtr F)) M
  /-- All memory strictly below `fr` is untouched. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- All memory at or above the output frontier is still `0`. -/
  zero_above : ∀ a, y.regs (mrFr F) ≤ a → y.mem a = 0

/-- Helper: executes `matchBridge1 F` (loads `I.limbWidth` into `mrEll` and stages `b` for
`callFlow F`). -/
private theorem matchBridge1_spec (F : FlowOracle) {W b limb : ℕ} {y₁ : Data (matchRoutineRegs F)}
    (h1_base : y₁.regs (mrBase F) = b) (hlimb : y₁.mem (b + 1) = limb) (hfit : b + 1 < 2 ^ W) :
    ∃ y₂, ExecWithin W (matchBridge1 F) y₁ y₂ 4 ∧ y₂.mem = y₁.mem ∧
      y₂.regs (mrEll F) = limb ∧ y₂.regs (flowMap F (FlowReg.base F)) = b ∧
      ∀ r : Fin (matchRoutineRegs F), r.val ≤ 8 → y₂.regs r = y₁.regs r := by
  have hf1 : Fits W 1 := fits_iff.mpr (by omega)
  have hfb1 : Fits W (b + 1) := fits_iff.mpr hfit
  unfold matchBridge1; refine WP.exists_execWithin ?_
  wram_exec [h1_base, hlimb, hf1, hfb1]
  refine ⟨by wram_simp, ?_, by wram_simp, fun r hr => ?_⟩
  · wram_simp [Fin.ne_of_val_ne (i := mrEll F) (j := flowMap F (FlowReg.base F))
      (by dsimp only [flowMap]; omega)]
  · wram_simp [Fin.ne_of_val_ne (by dsimp only [flowMap]; omega : r ≠ flowMap F (FlowReg.base F)),
      Fin.ne_of_val_ne (by omega : r ≠ mrEll F),
      Fin.ne_of_val_ne (by omega : r ≠ mrTmpB F),
      Fin.ne_of_val_ne (by omega : r ≠ mrTmpA F)]

/-- Helper: executes `matchBridge2 F` (advances `mrFr` to `b + 2 ^ wP` and moves `outAddr` into
`mrBase`). -/
private theorem matchBridge2_spec (F : FlowOracle) {W b wP limb outAddr : ℕ}
    {y₁ y₃ : Data (matchRoutineRegs F)}
    (h3_base : y₃.regs (mrBase F) = b)
    (h3_width : y₃.regs (flowMap F (FlowReg.width F)) = wP)
    (h3_out : y₃.regs (flowMap F (FlowReg.outAddr F)) = outAddr)
    (h3_ell : y₃.regs (mrEll F) = limb)
    (h3_keep : ∀ r : Fin (matchRoutineRegs F), r.val ≤ 7 → y₃.regs r = y₁.regs r)
    (hfit : b + 2 ^ wP < 2 ^ W) :
    ∃ y₄, ExecWithin W (matchBridge2 F) y₃ y₄ 5 ∧ y₄.mem = y₃.mem ∧
      y₄.regs (mrFr F) = b + 2 ^ wP ∧ y₄.regs (mrBase F) = outAddr ∧
      y₄.regs (mrEll F) = limb ∧
      ∀ r : Fin (matchRoutineRegs F), r.val ≤ 7 → y₄.regs r = y₁.regs r := by
  have hf1 : Fits W 1 := fits_iff.mpr (by have := Nat.one_le_two_pow (n := wP); omega)
  have hf2w : Fits W (1 <<< wP) := by rw [Nat.shiftLeft_eq, one_mul]; exact fits_iff.mpr (by omega)
  have hffr1 : Fits W (b + (1 <<< wP)) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact fits_iff.mpr hfit
  unfold matchBridge2; refine WP.exists_execWithin ?_
  wram_exec [h3_base, h3_width, h3_out, hf1, hf2w, hffr1]
  refine ⟨by wram_simp, ?_, by wram_simp, ?_, fun r hr => ?_⟩
  · wram_simp [Fin.ne_of_val_ne (i := mrFr F) (j := mrBase F) (by dsimp only; omega),
      Nat.shiftLeft_eq, one_mul]
  · wram_simp [Fin.ne_of_val_ne (by omega : mrEll F ≠ mrBase F),
      Fin.ne_of_val_ne (by omega : mrEll F ≠ mrFr F),
      Fin.ne_of_val_ne (by omega : mrEll F ≠ mrTmpA F),
      Fin.ne_of_val_ne (by omega : mrEll F ≠ mrTmpB F), h3_ell]
  · wram_simp [Fin.ne_of_val_ne (by omega : r ≠ mrBase F),
      Fin.ne_of_val_ne (by omega : r ≠ mrFr F),
      Fin.ne_of_val_ne (by omega : r ≠ mrTmpA F),
      Fin.ne_of_val_ne (by omega : r ≠ mrTmpB F)]
    exact h3_keep r hr

/-- Helper: Steps 0–1 of `matchingRoutineCSR F`: save `inTs := fr` and write the matching flow
instance into memory at `b = fr + 2 * n + 2`. -/
private theorem matchingRoutineCSR_writeNet (F : FlowOracle) {W : ℕ} {adj : List (List ℕ)}
    {ps ts : List ℕ} {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data (matchRoutineRegs F)}
    (hregs : x.regs (mrN F) = adj.length ∧ x.regs (mrOff F) = offPtr ∧
      x.regs (mrEdge F) = edgePtr ∧ x.regs (mrPsPtr F) = psPtr ∧ x.regs (mrPsLen F) = ps.length ∧
      x.regs (mrTsPtr F) = tsPtr ∧ x.regs (mrTsLen F) = ts.length ∧ x.regs (mrFr F) = fr)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : offPtr + adj.length + 1 ≤ fr ∧ edgePtr + edgeCount adj ≤ fr ∧
      psPtr + ps.length ≤ fr ∧ tsPtr + ts.length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_mem : fr + matchingFrontierDelta F adj ps ts < 2 ^ W)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ W) :
    ∃ x₁ y₁,
      ExecWithin (B := .standard) W (.op (.copy (mrInTs F) (mrFr F))) x x₁ 1 ∧
      ExecWithin W (writeMatchingNetworkCSRCode.rename (netMap F)) x₁ y₁
        (21 * adj.length + 52 * ps.length + 44 * psDegSum adj ps + 46 * ts.length + 185) ∧
      MatchNetPost adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem (y₁.comap (netMap F)) ∧
      y₁.mem (fr + 2 * adj.length + 3) = (matchingFlowInstance adj ps ts).limbWidth := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsP, hrPsL, hrTsP, hrTsL, hrFr⟩ := hregs
  have hlt_wP := FlowOracle.lt_two_pow_wordSize F.c_pos (matchingFlowInstance adj ps ts).encode
  have hfm : fr + (2 * adj.length + 2 + 2 ^ wordSize F.c (matchingFlowInstance adj ps ts).encode +
      (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length) < 2 ^ W := hfit_mem
  let x₁ := x.set (mrInTs F) fr
  have h0 : ExecWithin (B := .standard) W (.op (.copy (mrInTs F) (mrFr F))) x x₁ 1 := by
    simpa only [x₁, hrFr] using
      (ExecWithin.copy (B := .standard) (w := W) (d := mrInTs F) (s := mrFr F) (x := x))
  have hx1_ne : ∀ r : Fin (matchRoutineRegs F), r.val ≠ 7 → x₁.regs r = x.regs r := fun r hr => by
    simp only [x₁, Data.set_regs, Function.update_of_ne (Fin.ne_of_val_ne hr : r ≠ mrInTs F)]
  have hnet_in : MatchNetInput W adj ps ts offPtr edgePtr psPtr tsPtr fr (x₁.comap (netMap F)) :=
    { regs := ⟨(hx1_ne _ (by dsimp only; omega)).trans hrN,
        (hx1_ne _ (by dsimp only; omega)).trans hrOff,
        (hx1_ne _ (by dsimp only; omega)).trans hrEdge,
        (hx1_ne _ (by dsimp only; omega)).trans hrPsP,
        (hx1_ne _ (by dsimp only; omega)).trans hrPsL,
        (hx1_ne _ (by dsimp only; omega)).trans hrTsP,
        (hx1_ne _ (by dsimp only; omega)).trans hrTsL,
        by simp only [x₁, Data.comap_regs, Data.set_regs,
          show netMap F MatchNetReg.rFr = mrInTs F from rfl, Function.update_self]⟩
      csr := hcsr, holds_ps := hps_mem, holds_ts := hts_mem, ps_lt := hps_lt, ts_lt := hts_lt,
      adj_lt := hadj_lt, below_fr := hbelow, zero_above := hzero,
      fits_fr := by omega, fits_bits := hfit_bits }
  obtain ⟨y₁₀, hy₁₀, hp₁₀⟩ := writeMatchingNetworkCSRCode_spec hnet_in (by omega)
  obtain ⟨y₁, h1, hp₁, _⟩ := ExecWithin.rename_post
    (Q := MatchNetPost adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem)
    (netMap_injective F) ⟨y₁₀, hy₁₀, hp₁₀⟩
  have hlimb_mem :
      y₁.mem (fr + 2 * adj.length + 3) = (matchingFlowInstance adj ps ts).limbWidth := by
    have h0_lt : 0 < (matchingFlowInstance adj ps ts).encode.length := by
      have hel := matchingFlowInstance_encode_length adj ps ts
      split_ifs at hel <;> omega
    have hg := hp₁.words.get 0 h0_lt
    rwa [Data.comap_mem, Nat.add_zero] at hg
  exact ⟨x₁, y₁, h0, h1, hp₁, hlimb_mem⟩

/-- Helper: executes Steps 0–4 of `matchingRoutineCSR F` (network write, bridges, and flow oracle
call), returning the post-oracle state ready for decoding. -/
private theorem matchingRoutineCSR_preDecode (F : FlowOracle) {W : ℕ} {adj : List (List ℕ)}
    {ps ts : List ℕ} {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data (matchRoutineRegs F)}
    (hregs : x.regs (mrN F) = adj.length ∧ x.regs (mrOff F) = offPtr ∧
      x.regs (mrEdge F) = edgePtr ∧ x.regs (mrPsPtr F) = psPtr ∧ x.regs (mrPsLen F) = ps.length ∧
      x.regs (mrTsPtr F) = tsPtr ∧ x.regs (mrTsLen F) = ts.length ∧ x.regs (mrFr F) = fr)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : offPtr + adj.length + 1 ≤ fr ∧ edgePtr + edgeCount adj ≤ fr ∧
      psPtr + ps.length ≤ fr ∧ tsPtr + ts.length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_mem : fr + matchingFrontierDelta F adj ps ts < 2 ^ W)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ W) :
    let I := matchingFlowInstance adj ps ts
    let b := fr + 2 * adj.length + 2
    let fr₁ := b + 2 ^ wordSize F.c I.encode
    ∃ y₄ outAddr Tflow,
      (∀ z T₅, ExecWithin W (decodeMatchingCode.rename (decMap F)) y₄ z T₅ →
        ExecWithin W (matchingRoutineCSR F) x z
          (21 * adj.length + 52 * ps.length + 44 * psDegSum adj ps + 46 * ts.length + 195 +
            Tflow + T₅)) ∧
      DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr fr outAddr (y₄.comap (decMap F)) ∧
      y₄.regs (mrFr F) = fr₁ ∧
      outputList (y₄.comap (decMap F)).mem outAddr = F.answer I ∧
      outAddr + 1 + (F.answer I).length ≤ fr₁ ∧
      (∀ a < fr, y₄.mem a = x.mem a) ∧
      (∀ u < adj.length, y₄.mem (fr + u) = if u ∈ ts then 1 else 0) ∧
      (∀ a, fr₁ ≤ a → y₄.mem a = 0) ∧
      (Tflow : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
  intro I b fr₁
  have hlt_wP := FlowOracle.lt_two_pow_wordSize F.c_pos (matchingFlowInstance adj ps ts).encode
  have hfm : fr + (2 * adj.length + 2 + 2 ^ wordSize F.c (matchingFlowInstance adj ps ts).encode +
      (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length) < 2 ^ W := hfit_mem
  obtain ⟨x₁, y₁, h0, h1, hp₁, hlimb_mem⟩ := matchingRoutineCSR_writeNet F hregs hcsr hps_mem
    hts_mem hps_lt hts_lt hadj_lt hbelow hzero hfit_mem hfit_bits
  obtain ⟨y₂, h2, h2Mem, h2Ell, h2FlowBase, h2Keep⟩ :=
    matchBridge1_spec F (W := W) hp₁.rBase_eq hlimb_mem
      (by have : 1 ≤ 2 ^ wordSize F.c (matchingFlowInstance adj ps ts).encode := Nat.one_le_two_pow
          omega)
  obtain ⟨y₃, Tflow, h3, ⟨hp₃, h3Frame⟩, hTflow⟩ := exec_callFlow_rename F (W := W) (flowMap F)
    (flowMap_injective F) (matchingFlowInstance_isValid hps_lt hts_lt) h2FlowBase
    (by rw [h2Mem]; exact hp₁.flowWindow) (by omega)
  have h3_keep : ∀ r : Fin (matchRoutineRegs F), r.val < 24 → y₃.regs r = y₂.regs r := fun r hr =>
    h3Frame r fun j hj => by have := congrArg Fin.val hj; simp only [flowMap] at this; omega
  set outAddr := y₃.regs (flowMap F (FlowReg.outAddr F)) with houtAddr_eq
  obtain ⟨y₄, h4, h4Mem, h4Fr, h4Out, h4Ell, h4Keep⟩ := matchBridge2_spec F (W := W)
    ((h3_keep _ (by dsimp only; omega)).trans
      ((h2Keep _ (by dsimp only; omega)).trans hp₁.rBase_eq))
    hp₃.width_eq houtAddr_eq.symm
    ((h3_keep _ (by dsimp only; omega)).trans h2Ell)
    (fun r hr => (h3_keep r (by omega)).trans (h2Keep r (by omega)))
    (by omega)
  have h4_below_b : ∀ a < b, y₄.mem a = y₁.mem a := fun a ha => by
    have hfr := hp₃.mem_frame a (Or.inl ha); rw [Data.comap_mem] at hfr; rw [h4Mem, hfr, h2Mem]
  obtain ⟨h1N, h1Off, h1Edge, h1PsP, h1PsL, h1TsP, h1TsL, h1InTs⟩ := hp₁.regs_in
  refine ⟨y₄, outAddr, Tflow,
    fun z T₅ h5 => (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq h5))))).mono (by omega),
    ⟨(h4Keep _ (by simp only [decMap, DecodeReg.dN]; omega)).trans h1N,
     (h4Keep _ (by simp only [decMap, DecodeReg.dOff]; omega)).trans h1Off,
     (h4Keep _ (by simp only [decMap, DecodeReg.dEdge]; omega)).trans h1Edge,
     (h4Keep _ (by simp only [decMap, DecodeReg.dPsPtr]; omega)).trans h1PsP,
     (h4Keep _ (by simp only [decMap, DecodeReg.dPsLen]; omega)).trans h1PsL,
     (h4Keep _ (by simp only [decMap, DecodeReg.dTsPtr]; omega)).trans h1TsP,
     (h4Keep _ (by simp only [decMap, DecodeReg.dTsLen]; omega)).trans h1TsL,
     (h4Keep _ (by simp only [decMap, DecodeReg.dInTs]; omega)).trans h1InTs,
     h4Out, h4Ell⟩,
    h4Fr, by rw [Data.comap_mem, h4Mem]; exact hp₃.output_eq,
    by have h := hp₃.outAddr_end_lt; rw [Data.comap_regs, ← houtAddr_eq] at h
       dsimp only [fr₁, b, I]; omega,
    fun a ha => (h4_below_b a (by omega)).trans (hp₁.frame_below a ha),
    fun u hu => (h4_below_b _ (by omega)).trans (hp₁.in_ts u hu),
    fun a ha => by
      have hfr := hp₃.mem_frame a (Or.inr ha); rw [Data.comap_mem] at hfr
      rw [h4Mem, hfr, h2Mem]
      exact hp₁.zero_tail a (by dsimp only [fr₁, b, I] at ha; omega),
    hTflow⟩

/-- Specification of `matchingRoutineCSR F`: computes `ramMatchingOracle F adj ps ts` from a CSR
graph in `O(n + psDegSum adj ps + |ps| + |ts| + 1)` plus one flow call. -/
theorem matchingRoutineCSR_spec (F : FlowOracle) {W : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data (matchRoutineRegs F)}
    (hregs : x.regs (mrN F) = adj.length ∧ x.regs (mrOff F) = offPtr ∧
      x.regs (mrEdge F) = edgePtr ∧ x.regs (mrPsPtr F) = psPtr ∧ x.regs (mrPsLen F) = ps.length ∧
      x.regs (mrTsPtr F) = tsPtr ∧ x.regs (mrTsLen F) = ts.length ∧ x.regs (mrFr F) = fr)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hps_nd : ps.Nodup)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : offPtr + adj.length + 1 ≤ fr ∧ edgePtr + edgeCount adj ≤ fr ∧
      psPtr + ps.length ≤ fr ∧ tsPtr + ts.length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_mem : fr + matchingFrontierDelta F adj ps ts < 2 ^ W)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ W) :
    ∃ y T, ExecWithin W (matchingRoutineCSR F) x y T ∧
      MatchRoutinePost F adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem y ∧
      (T : ℝ) ≤ (21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps +
          85 * ts.length + 275 : ℕ) +
        (flowCallConst F : ℝ) *
          (timeBound F.K F.ε (matchingFlowInstance adj ps ts) +
            (matchingFlowInstance adj ps ts).encode.length + 1) := by
  set I := matchingFlowInstance adj ps ts
  set b := fr + 2 * adj.length + 2
  set fr₁ := b + 2 ^ wordSize F.c I.encode
  have hfr₁_ge : fr + 2 * adj.length + 2 ≤ fr₁ := Nat.le_add_right _ _
  have hfit_mem' : fr₁ + I.m + adj.length + 2 * ts.length < 2 ^ W := by
    have hfm : fr + (2 * adj.length + 2 + 2 ^ wordSize F.c I.encode + I.m + adj.length +
        2 * ts.length) < 2 ^ W := hfit_mem
    omega
  obtain ⟨y₄, outAddr, Tflow, h04, h4_decRegs, h4Fr, h4_out, h4_end, h4_below_fr, h4_inTs,
      h4_zero, hTflow⟩ :=
    matchingRoutineCSR_preDecode F hregs hcsr hps_mem hts_mem hps_lt hts_lt hadj_lt hbelow hzero
      hfit_mem hfit_bits
  have h4Fr' : (y₄.comap (decMap F)).regs DecodeReg.dFr = fr₁ := h4Fr
  have h4_end' : outAddr + 1 + (F.answer (matchingFlowInstance adj ps ts)).length ≤ fr₁ := h4_end
  have h4_zero' : ∀ a, fr₁ ≤ a → (y₄.comap (decMap F)).mem a = 0 := h4_zero
  obtain ⟨y₅₀, hy₅₀, hp₅₀⟩ := decodeMatchingCode_spec F (w := W) hps_nd hps_lt hts_lt hadj_lt
    h4_decRegs h4Fr' h4_out
    (hcsr.frame (fun u hu => h4_below_fr _ (by omega))
      (fun p hp => h4_below_fr _ (by rw [numEdges_eq_edgeCount] at hp; omega)))
    (hps_mem.frame fun p _ hp => h4_below_fr p (by omega))
    (hts_mem.frame fun p _ hp => h4_below_fr p (by omega))
    h4_inTs ⟨by omega, by omega, by omega, by omega, by omega, h4_end'⟩ h4_zero' hfit_mem'
  obtain ⟨y, h5, hp₅, _⟩ := ExecWithin.rename_post
    (Q := DecodePost adj ps ts offPtr edgePtr psPtr tsPtr fr outAddr fr₁ y₄.mem
      (ramMatchingOracle F adj ps ts))
    (decMap_injective F) ⟨y₅₀, hy₅₀, hp₅₀⟩
  let T := (21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps + 85 * ts.length + 275) + Tflow
  have hT_real : (T : ℝ) ≤
      (21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps + 85 * ts.length + 275 : ℕ) +
      (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
    have hcast : (T : ℝ) =
        ((21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps + 85 * ts.length + 275 : ℕ) : ℝ) +
          (Tflow : ℝ) := by dsimp only [T]; push_cast; rfl
    linarith
  refine ⟨y, T, (h04 y _ h5).mono (by dsimp only [T]; omega),
    { regs_in := ⟨hp₅.regs_in.dN_eq, hp₅.regs_in.dOff_eq, hp₅.regs_in.dEdge_eq,
        hp₅.regs_in.dPsPtr_eq, hp₅.regs_in.dPsLen_eq, hp₅.regs_in.dTsPtr_eq,
        hp₅.regs_in.dTsLen_eq⟩
      fr_ge := le_trans (by omega) hp₅.fr_ge
      fr_le := le_trans hp₅.fr_le (le_of_eq (by
        dsimp only [matchingFrontierDelta, fr₁, b, I]; omega))
      found_eq := hp₅.found_eq
      holds_some := fun M hM => by
        obtain ⟨ho1, ho2, hoH⟩ := hp₅.holds_some M hM
        exact ⟨le_trans (by omega) ho1, ho2, hoH⟩
      frame_below := fun a ha => (hp₅.frame_below a (by omega)).trans (h4_below_fr a ha)
      zero_above := hp₅.zero_above }, hT_real⟩

/-- Concrete `Fin 21` specification of `unpackGraphCode` (`Network.lean`). -/
private theorem unpackGraphCode_spec {W g psPtr tsPtr fr : ℕ} {adj : List (List ℕ)}
    {ts' ps ts : List ℕ} {x : Data 21}
    (hG : x.regs rGraphG = g)
    (hPs : x.regs MatchNetReg.rPsPtr.castSucc = psPtr ∧
      x.regs MatchNetReg.rPsLen.castSucc = ps.length)
    (hTs : x.regs MatchNetReg.rTsPtr.castSucc = tsPtr ∧
      x.regs MatchNetReg.rTsLen.castSucc = ts.length)
    (hgraph : HoldsGraph x.mem g adj ts')
    (hg_fr : g + graphSize adj.length ts'.length (edgeCount adj) ≤ fr)
    (hfit : fr + 4 < 2 ^ W) :
    ∃ x₁, ExecWithin W unpackGraphCode x x₁ 10 ∧
      x₁.regs rGraphG = g ∧
      x₁.regs MatchNetReg.rN.castSucc = adj.length ∧
      x₁.regs MatchNetReg.rOff.castSucc = offAddr g adj.length ts'.length ∧
      x₁.regs MatchNetReg.rEdge.castSucc = tgtAddr g adj.length ts'.length ∧
      x₁.regs MatchNetReg.rPsPtr.castSucc = psPtr ∧
      x₁.regs MatchNetReg.rPsLen.castSucc = ps.length ∧
      x₁.regs MatchNetReg.rTsPtr.castSucc = tsPtr ∧
      x₁.regs MatchNetReg.rTsLen.castSucc = ts.length ∧
      x₁.regs MatchNetReg.rMidE.castSucc = x.regs MatchNetReg.rMidE.castSucc ∧
      x₁.mem = x.mem := by
  have hg_sz : graphSize adj.length ts'.length (edgeCount adj) =
      4 + ts'.length + 2 * adj.length + edgeCount adj := rfl
  have hm0 : x.mem g = adj.length := hgraph.header_n
  have hm1 : x.mem (g + 1) = ts'.length := hgraph.header_k
  have hf : ∀ v, v ≤ fr → Fits W v := fun v hv => fits_iff.mpr (by omega)
  have hf1 : Fits W 1 := fits_iff.mpr (by omega)
  have hf3 : Fits W 3 := fits_iff.mpr (by omega)
  have hfg1 : Fits W (g + 1) := hf _ (by omega)
  have hfg3 : Fits W (g + 3) := hf _ (by omega)
  have hfgk : Fits W (g + 3 + ts'.length) := hf _ (by omega)
  have hfgo : Fits W (g + 3 + ts'.length + adj.length) := hf _ (by omega)
  have hfge0 : Fits W (g + 3 + ts'.length + adj.length + adj.length) := hf _ (by omega)
  have hfge1 : Fits W (g + 3 + ts'.length + adj.length + adj.length + 1) := hf _ (by omega)
  unfold unpackGraphCode
  refine WP.exists_execWithin ?_
  wram_exec [hG, hPs.left, hPs.right, hTs.left, hTs.right, hm0, hm1,
    hf1, hf3, hfg1, hfg3, hfgk, hfgo, hfge0, hfge1]
  exact ⟨by wram_simp; exact hG, by wram_simp, by wram_simp [offAddr],
    by wram_simp [tgtAddr]; omega, by wram_simp; exact hPs.left, by wram_simp; exact hPs.right,
    by wram_simp; exact hTs.left, by wram_simp; exact hTs.right, by wram_simp, by wram_simp⟩

/-- Postcondition of `matchingRoutine F`: preserves the graph base register `mrGraphG F` and
satisfies `MatchRoutinePost` on the CSR view of the graph. -/
structure MatchRoutineGraphPost (F : FlowOracle) (g psPtr tsPtr fr : ℕ)
    (adj : List (List ℕ)) (ts' ps ts : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data (matchRoutineRegs F + 1)) : Prop where
  /-- Graph base pointer register `mrGraphG F` is preserved. -/
  graphG_eq : y.regs (mrGraphG F) = g
  /-- The CSR matching-routine postcondition holds on the lower register slice. -/
  routine_post : MatchRoutinePost F adj ps ts (offAddr g adj.length ts'.length)
    (tgtAddr g adj.length ts'.length) psPtr tsPtr fr mem₀ (y.comap Fin.castSucc)

/-- Specification of `matchingRoutine F`: end-to-end matching subroutine taking a graph held as
`HoldsGraph` at `mrGraphG F`. -/
theorem matchingRoutine_spec (F : FlowOracle) {W g psPtr tsPtr fr : ℕ}
    {adj : List (List ℕ)} {ts' ps ts : List ℕ} {x : Data (matchRoutineRegs F + 1)}
    (hG : x.regs (mrGraphG F) = g)
    (hPs : x.regs (mrPsPtr F).castSucc = psPtr ∧ x.regs (mrPsLen F).castSucc = ps.length)
    (hTs : x.regs (mrTsPtr F).castSucc = tsPtr ∧ x.regs (mrTsLen F).castSucc = ts.length)
    (hFr : x.regs (mrFr F).castSucc = fr)
    (hgraph : HoldsGraph x.mem g adj ts')
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hps_nd : ps.Nodup)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : g + graphSize adj.length ts'.length (edgeCount adj) ≤ fr ∧
      psPtr + ps.length ≤ fr ∧ tsPtr + ts.length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_mem : fr + matchingFrontierDelta F adj ps ts < 2 ^ W)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ W) :
    ∃ y T, ExecWithin W (matchingRoutine F) x y T ∧
      MatchRoutineGraphPost F g psPtr tsPtr fr adj ts' ps ts x.mem y ∧
      (T : ℝ) ≤ (21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps +
          85 * ts.length + 285 : ℕ) +
        (flowCallConst F : ℝ) *
          (timeBound F.K F.ε (matchingFlowInstance adj ps ts) +
            (matchingFlowInstance adj ps ts).encode.length + 1) := by
  have hpow4 : 4 ≤ 2 ^ wordSize F.c (matchingFlowInstance adj ps ts).encode :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (FlowOracle.two_le_wordSize F.c_pos _)
  have hfit4 : fr + 4 < 2 ^ W := by dsimp only [matchingFrontierDelta] at hfit_mem; omega
  obtain ⟨hg_b, hps_b, hts_b⟩ := hbelow
  obtain ⟨x₁₀, hx1₀, hx1₀_post⟩ := unpackGraphCode_spec (x := x.comap (unpackMap F))
    (by exact hG) ⟨hPs.left, hPs.right⟩ ⟨hTs.left, hTs.right⟩ hgraph hg_b hfit4
  obtain ⟨x₁, hx1, ⟨hx1G, hx1N, hx1Off, hx1Edge, hx1PsP, hx1PsL, hx1TsP, hx1TsL, hx1Fr0, hx1M⟩,
      _⟩ := ExecWithin.rename_post
    (Q := fun d => d.regs rGraphG = g ∧ d.regs MatchNetReg.rN.castSucc = adj.length ∧
      d.regs MatchNetReg.rOff.castSucc = offAddr g adj.length ts'.length ∧
      d.regs MatchNetReg.rEdge.castSucc = tgtAddr g adj.length ts'.length ∧
      d.regs MatchNetReg.rPsPtr.castSucc = psPtr ∧ d.regs MatchNetReg.rPsLen.castSucc = ps.length ∧
      d.regs MatchNetReg.rTsPtr.castSucc = tsPtr ∧ d.regs MatchNetReg.rTsLen.castSucc = ts.length ∧
      d.regs MatchNetReg.rMidE.castSucc = (x.comap (unpackMap F)).regs MatchNetReg.rMidE.castSucc ∧
      d.mem = (x.comap (unpackMap F)).mem)
    (unpackMap_injective F) ⟨x₁₀, hx1₀, hx1₀_post⟩
  have hx1Fr : x₁.regs (mrFr F).castSucc = fr := hx1Fr0.trans hFr
  have hg_sz : graphSize adj.length ts'.length (edgeCount adj) =
      4 + ts'.length + 2 * adj.length + edgeCount adj := rfl
  obtain ⟨y₀, T₀, hy₀, hpost₀, hT₀⟩ := matchingRoutineCSR_spec F (W := W)
    (x := x₁.comap Fin.castSucc)
    ⟨hx1N, hx1Off, hx1Edge, hx1PsP, hx1PsL, hx1TsP, hx1TsL, hx1Fr⟩
    (hx1M ▸ holdsCSR_of_holdsGraph hgraph) (hx1M ▸ hps_mem) (hx1M ▸ hts_mem)
    hps_nd hps_lt hts_lt hadj_lt
    ⟨by unfold offAddr; omega, by unfold tgtAddr; omega, hps_b, hts_b⟩
    (hx1M ▸ hzero) hfit_mem hfit_bits
  obtain ⟨y, hy, hpost, hframe⟩ := ExecWithin.rename_post
    (Q := MatchRoutinePost F adj ps ts (offAddr g adj.length ts'.length)
      (tgtAddr g adj.length ts'.length) psPtr tsPtr fr x₁.mem)
    (Fin.castSucc_injective (matchRoutineRegs F)) ⟨y₀, hy₀, hpost₀⟩
  have hyG : y.regs (mrGraphG F) = g := by
    rw [hframe (mrGraphG F) (fun j hj => by
      have := congrArg Fin.val hj
      simp only [Fin.val_castSucc, mrGraphG, Fin.val_last] at this; omega)]
    exact hx1G
  have hx1M' : x₁.mem = x.mem := hx1M
  refine ⟨y, 10 + T₀, hx1.seq hy, ⟨hyG, hx1M' ▸ hpost⟩, ?_⟩
  have hcast : ((10 + T₀ : ℕ) : ℝ) = (10 : ℝ) + (T₀ : ℝ) := by push_cast; rfl
  have h285 : ((21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps +
      85 * ts.length + 285 : ℕ) : ℝ) = (10 : ℝ) +
      ((21 * adj.length + 87 * ps.length + 90 * psDegSum adj ps +
        85 * ts.length + 275 : ℕ) : ℝ) := by push_cast; ring
  linarith

end Papers.arxiv_2608_30945.RAM.Matching

end
