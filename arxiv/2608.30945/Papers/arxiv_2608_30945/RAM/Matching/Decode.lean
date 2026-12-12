/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.DecodeScan

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2608_30945.RAM.Call.Oracle

/-!
# Decoding a saturating matching from a flow answer on the word RAM

Implements the word-RAM matching decoder for `matchingFlowInstance adj ps ts`, assembling the scan
and extraction loops from `RAM/Matching/DecodeScan.lean`:

* `decodeMatchingFromValsCode : Code .standard 24`: given a decoded flow-value array `vals[0..I.m)`
  at `dValsPtr` (with `dValsLen = I.m`) and `inTs` flags at `dInTs`, tests `vals[I.m - 1] = |ts|`,
  scans the middle arcs in `(ps, adj[p].filter (· ∈ ts))` order with first-write-wins updates into
  `matchOf[0..n)` at `dFr`, and writes the pairs `[(p_i, t_i)]` (in the order of `ts`) at
  `dOutPtr = dFr + n`. Runs in `11 * |ps| + 22 * psDegSum adj ps + 15 * |ts| + 25` instructions.
* `decodeMatchingCode : Code .standard 24`: runs `RAM.IO.ReadNonnegAnswer.program` on the flow
  answer at `dOutAddr` (with limb width `dEll = I.limbWidth`) followed by
  `decodeMatchingFromValsCode`. Computes `RAM.matchingOfFlow adj ps ts vals` (and hence
  `ramMatchingOracle F adj ps ts`) in `35 * |ps| + 46 * psDegSum adj ps + 39 * |ts| + 80`
  instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow DecodeReg

/-- Decode a saturating matching from the flat decoded flow array at `(dValsPtr, dValsLen)`. -/
@[expose] def decodeMatchingFromValsCode : Code .standard 24 :=
  .seq ram[dZero ← #0; dOne ← #1; dA ← dValsLen - dOne; dA ← dValsPtr + dA; dB ← *dA]
    (.branch (.eq dB dTsLen)
      (.seq scanMidOuterCode buildMatchLoopCode)
      ram[dFound ← #0; dOutPtr ← dFr])

/-- Full matching decoder: decodes `F.answer I` at `dOutAddr` via `ReadNonnegAnswer.program` and
extracts `matchingOfFlow adj ps ts vals`. -/
@[expose] def decodeMatchingCode : Code .standard 24 :=
  .seq (RAM.IO.ReadNonnegAnswer.program.rename rnaMap) decodeMatchingFromValsCode

/-- `decodeMatchingFromValsCode` is `rand`-free. -/
theorem isRandFree_decodeMatchingFromValsCode : decodeMatchingFromValsCode.IsRandFree := by
  decide +kernel

/-- `decodeMatchingCode` is `rand`-free. -/
theorem isRandFree_decodeMatchingCode : decodeMatchingCode.IsRandFree :=
  ⟨RAM.isRandFree_rename rnaMap RAM.IO.ReadNonnegAnswer.isRandFree,
    isRandFree_decodeMatchingFromValsCode⟩

/-! ## Specifications and postconditions -/


/-- Postcondition of `decodeMatchingCode` against `res = matchingOfFlow adj ps ts vals`. -/
structure DecodePost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₁ : ℕ) (mem₀ : ℕ → ℕ)
    (res : Option (List (ℕ × ℕ))) (y : Data 24) : Prop where
  /-- Input registers are preserved. -/
  regs_in : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y
  /-- Frontier stays in `[fr₁, fr₁ + I.m + n + 2 * ts.length]`. -/
  fr_ge : fr₁ ≤ y.regs dFr
  fr_le : y.regs dFr ≤ fr₁ + (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length
  /-- Output flag is `1` iff `res` is `some _`, and `0` iff `res` is `none`. -/
  found_eq : y.regs dFound = if res.isSome then 1 else 0
  /-- When `res = some M`, `dOutPtr` holds `M` inside `[fr₁, y.regs dFr)`. -/
  holds_some : ∀ M, res = some M →
    fr₁ ≤ y.regs dOutPtr ∧ y.regs dOutPtr + 2 * M.length ≤ y.regs dFr ∧
      HoldsMatching y.mem (y.regs dOutPtr) M
  /-- All memory strictly below `fr₁` is untouched. -/
  frame_below : ∀ a < fr₁, y.mem a = mem₀ a
  /-- All memory at or above the output frontier is still `0`. -/
  zero_above : ∀ a, y.regs dFr ≤ a → y.mem a = 0


/-- Helper: initialization prefix of `scanMidOuterCode`. -/
private theorem decodeMatchingFromVals_scanInit {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ : ℕ} {vals : List ℤ} {x₁ : Data 24}
    (h1b : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ x₁)
    (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ x₂, ExecWithin (B := .standard) w ram[dEIdx ← dPsLen; dIdx ← #0] x₁ x₂ 2 ∧
      DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ x₂ ∧
      x₂.regs dEIdx = ps.length ∧ x₂.regs dIdx = 0 ∧ x₂.mem = x₁.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [h1b.regs_in.dPsLen_eq, (fits_iff.mpr (by omega) : Fits w 0)]
  exact ⟨h1b.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> wram_simp), by wram_simp, by wram_simp, by wram_simp⟩

/-- Helper: positive branch (`vals[m - 1] = ts.length`) of `decodeMatchingFromValsCode_spec`. -/
private theorem decodeMatchingFromVals_pos {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ : ℕ} {vals : List ℤ} {x₁ : Data 24}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hvals_len : vals.length = (matchingFlowInstance adj ps ts).m)
    (hret_int : vals.getD ((matchingFlowInstance adj ps ts).m - 1) 0 = (ts.length : ℤ))
    (h1b : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ x₁)
    (hcsr : Weighted.HoldsCSR x₁.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x₁.mem) (hts_mem : Block.HoldsList tsPtr ts x₁.mem)
    (hinTs : ∀ u < adj.length, x₁.mem (inTsPtr + u) = if u ∈ ts then 1 else 0)
    (hvals_mem : ∀ j (hj : j < vals.length), x₁.mem (valsPtr + j) = vals[j].toNat)
    (hbelow : offPtr + adj.length + 1 ≤ fr₂ ∧ edgePtr + edgeCount adj ≤ fr₂ ∧
      psPtr + ps.length ≤ fr₂ ∧ tsPtr + ts.length ≤ fr₂ ∧
      inTsPtr + adj.length ≤ fr₂ ∧ valsPtr + vals.length ≤ fr₂)
    (hzero : ∀ a, fr₂ ≤ a → x₁.mem a = 0)
    (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ y, ExecWithin w (.seq scanMidOuterCode buildMatchLoopCode) x₁ y
        (11 * ps.length + 22 * psDegSum adj ps + 15 * ts.length + 12) ∧
      DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y ∧
      fr₂ ≤ y.regs dFr ∧ y.regs dFr ≤ fr₂ + adj.length + 2 * ts.length ∧
      (y.regs dFound = if (matchingOfFlow adj ps ts vals).isSome then 1 else 0) ∧
      (∀ M, matchingOfFlow adj ps ts vals = some M →
        fr₂ ≤ y.regs dOutPtr ∧ y.regs dOutPtr + 2 * M.length ≤ y.regs dFr ∧
          HoldsMatching y.mem (y.regs dOutPtr) M) ∧
      (∀ a < fr₂, y.mem a = x₁.mem a) ∧
      (∀ a, y.regs dFr ≤ a → y.mem a = 0) := by
  obtain ⟨hoff_b, hedge_b, hps_b, hts_b, hinTs_b, hvals_b⟩ := hbelow
  have hm_pos : 0 < (matchingFlowInstance adj ps ts).m := by
    have := matchingFlowInstance_m adj ps ts; omega
  obtain ⟨x₂, h2, h2b, h2EIdx, h2Idx, h2Mem⟩ := decodeMatchingFromVals_scanInit h1b hfit
  obtain ⟨x₃, h3, h3b, h3Match, h3Frame⟩ := scanMidOuterLoop_spec (w := w) hps hps_lt hadj_lt
    hvals_len ⟨hoff_b, hedge_b, hps_b, hinTs_b, hvals_b⟩
    (by omega) ps.length 0 x₂ (zero_add _) h2b h2Idx
    (by rw [List.take_zero, midEdgeCount, List.map_nil, List.sum_nil, Nat.add_zero]; exact h2EIdx)
    (fun u hu => by rw [List.take_zero, List.find?_nil, h2Mem]; exact hzero (fr₂ + u) (by omega))
    (h2Mem ▸ hcsr) (h2Mem ▸ hps_mem) (h2Mem ▸ hinTs) (h2Mem ▸ hvals_mem)
  have hdeg0 : psDegSum adj (ps.take 0) = 0 := rfl
  rw [hdeg0, Nat.sub_zero] at h3
  have h3Match_le : ∀ t ∈ ts, x₃.mem (fr₂ + t) ≤ adj.length := fun t ht => by
    have hm := h3Match t (hts_lt t ht)
    cases hfind : ps.find? (fun p =>
        0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t) with
    | none => rw [hfind] at hm; dsimp only at hm; rw [hm]; exact Nat.zero_le _
    | some p =>
      rw [hfind] at hm; dsimp only at hm; rw [hm]
      exact Nat.succ_le_of_lt (hps_lt p (List.mem_of_find?_eq_some hfind))
  obtain ⟨y, h4, hyRegs, hyOut, hyFr_ge, hyFr_le, hyAll, hyEx, hyFr, hyZero⟩ :=
    buildMatchLoopCode_spec (w := w) h3b
      (hts_mem.frame fun p _ hp => (h3Frame p (Or.inl (by omega))).trans (congrFun h2Mem p))
      hts_lt hts_b h3Match_le
      (fun a ha => (h3Frame a (Or.inr ha)).trans (by rw [h2Mem]; exact hzero a (by omega)))
      (by omega) hfit
  have hmatch_fn : ∀ t ∈ ts, x₃.mem (fr₂ + t) =
      match ps.find? (fun p =>
          0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t) with
      | some p => p + 1 | none => 0 := fun t ht => h3Match t (hts_lt t ht)
  refine ⟨y, ((h2.seq h3).seq h4).mono (by omega), hyRegs, by omega, hyFr_le, ?_, ?_,
    fun a ha => (hyFr a (by omega)).trans ((h3Frame a (Or.inl ha)).trans (congrFun h2Mem a)),
    hyZero⟩
  · by_cases hall : ∀ t ∈ ts, x₃.mem (fr₂ + t) ≠ 0
    · rw [matchingOfFlow_eq_of_matchOf hret_int hmatch_fn hall, (hyAll hall).left]; rfl
    · push Not at hall; obtain ⟨t, ht, ht0⟩ := hall
      rw [matchingOfFlow_eq_none_of_matchOf_zero hmatch_fn ht ht0, hyEx ⟨t, ht, ht0⟩]; rfl
  · intro M hM
    by_cases hall : ∀ t ∈ ts, x₃.mem (fr₂ + t) ≠ 0
    · rw [matchingOfFlow_eq_of_matchOf hret_int hmatch_fn hall] at hM
      cases hM; obtain ⟨_, hFr_eq, hHold⟩ := hyAll hall
      exact ⟨by omega, by rw [hyOut, hFr_eq, List.length_map], by rw [hyOut]; exact hHold⟩
    · push Not at hall; obtain ⟨t, ht, ht0⟩ := hall
      rw [matchingOfFlow_eq_none_of_matchOf_zero hmatch_fn ht ht0] at hM; cases hM

/-- Postcondition of `decodeMatchingFromValsCode`: input registers are preserved, `dFr` advances
within `[fr₂, fr₂ + n + 2 * k]`, `dFound`/`dOutPtr` hold `matchingOfFlow adj ps ts vals`, and
outside memory is framed/zero. -/
structure DecodeFromValsPost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₂ : ℕ) (vals : List ℤ) (mem₀ : ℕ → ℕ)
    (y : Data 24) : Prop where
  /-- Input registers are preserved. -/
  regs_in : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y
  /-- Output frontier is at least `fr₂`. -/
  fr_ge : fr₂ ≤ y.regs dFr
  /-- Output frontier is at most `fr₂ + adj.length + 2 * ts.length`. -/
  fr_le : y.regs dFr ≤ fr₂ + adj.length + 2 * ts.length
  /-- Output flag `dFound` is `1` iff `matchingOfFlow adj ps ts vals` is `some _`. -/
  found_eq : y.regs dFound = if (matchingOfFlow adj ps ts vals).isSome then 1 else 0
  /-- When `matchingOfFlow` returns `some M`, `dOutPtr` holds `M` inside `[fr₂, y.regs dFr)`. -/
  holds_some : ∀ M, matchingOfFlow adj ps ts vals = some M →
    fr₂ ≤ y.regs dOutPtr ∧ y.regs dOutPtr + 2 * M.length ≤ y.regs dFr ∧
      HoldsMatching y.mem (y.regs dOutPtr) M
  /-- Memory strictly below `fr₂` is unchanged. -/
  frame_below : ∀ a < fr₂, y.mem a = mem₀ a
  /-- Memory at or above the output frontier is zero. -/
  zero_above : ∀ a, y.regs dFr ≤ a → y.mem a = 0

/-- Helper: setup prefix of `decodeMatchingFromValsCode` loading `vals[m - 1]`. -/
private theorem decodeMatchingFromVals_pre {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ retVal : ℕ} {x : Data 24}
    (hvals_pos : 0 < valsLen)
    (hregs : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr x)
    (hvalsPtr : x.regs dValsPtr = valsPtr) (hvalsLen : x.regs dValsLen = valsLen)
    (hfr : x.regs dFr = fr₂)
    (hret_mem : x.mem (valsPtr + (valsLen - 1)) = retVal)
    (hvals_b : valsPtr + valsLen ≤ fr₂)
    (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ x₁, ExecWithin w
        ram[dZero ← #0; dOne ← #1; dA ← dValsLen - dOne; dA ← dValsPtr + dA; dB ← *dA] x x₁ 5 ∧
      DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ x₁ ∧
      x₁.regs dB = retVal ∧ x₁.mem = x.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [hvalsPtr, hvalsLen, hret_mem, (fits_iff.mpr (by omega) : Fits w 0),
    (fits_iff.mpr (by omega) : Fits w 1),
    (fits_iff.mpr (by omega) : Fits w (valsPtr + (valsLen - 1)))]
  exact ⟨⟨⟨by wram_simp [hregs.dN_eq], by wram_simp [hregs.dOff_eq],
      by wram_simp [hregs.dEdge_eq], by wram_simp [hregs.dPsPtr_eq],
      by wram_simp [hregs.dPsLen_eq], by wram_simp [hregs.dTsPtr_eq],
      by wram_simp [hregs.dTsLen_eq], by wram_simp [hregs.dInTs_eq],
      by wram_simp [hregs.dOutAddr_eq], by wram_simp [hregs.dEll_eq]⟩,
    by wram_simp [hfr], by wram_simp [hvalsPtr], by wram_simp [hvalsLen],
    by wram_simp, by wram_simp⟩, by wram_simp, by wram_simp⟩

/-- Specification of `decodeMatchingFromValsCode`: given decoded nonnegative flow values `vals` of
length `I.m` at `(dValsPtr, dValsLen)` and zeroed memory at `[fr₂, ∞)`, computes
`matchingOfFlow adj ps ts vals`. -/
theorem decodeMatchingFromValsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ : ℕ} {vals : List ℤ} {x : Data 24}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hvals_len : vals.length = (matchingFlowInstance adj ps ts).m)
    (hvals_nn : ∀ j (hj : j < vals.length), 0 ≤ vals[j])
    (hregs : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr x)
    (hvalsPtr : x.regs dValsPtr = valsPtr) (hvalsLen : x.regs dValsLen = vals.length)
    (hfr : x.regs dFr = fr₂)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hinTs : ∀ u < adj.length, x.mem (inTsPtr + u) = if u ∈ ts then 1 else 0)
    (hvals_mem : ∀ j (hj : j < vals.length), x.mem (valsPtr + j) = vals[j].toNat)
    (hbelow : offPtr + adj.length + 1 ≤ fr₂ ∧ edgePtr + edgeCount adj ≤ fr₂ ∧
      psPtr + ps.length ≤ fr₂ ∧ tsPtr + ts.length ≤ fr₂ ∧
      inTsPtr + adj.length ≤ fr₂ ∧ valsPtr + vals.length ≤ fr₂)
    (hzero : ∀ a, fr₂ ≤ a → x.mem a = 0)
    (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ y, ExecWithin w decodeMatchingFromValsCode x y
        (11 * ps.length + 22 * psDegSum adj ps + 15 * ts.length + 25) ∧
      DecodeFromValsPost adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₂ vals x.mem
        y := by
  have hm_pos : 0 < (matchingFlowInstance adj ps ts).m := by
    have := matchingFlowInstance_m adj ps ts; omega
  have hret_lt : (matchingFlowInstance adj ps ts).m - 1 < vals.length := by omega
  have hret_nn : 0 ≤ vals[(matchingFlowInstance adj ps ts).m - 1] := hvals_nn _ hret_lt
  have hret_getD : vals.getD ((matchingFlowInstance adj ps ts).m - 1) 0 =
      vals[(matchingFlowInstance adj ps ts).m - 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hret_lt, Option.getD_some]
  have hret_mem : x.mem (valsPtr + (vals.length - 1)) =
      vals[(matchingFlowInstance adj ps ts).m - 1].toNat := by
    simpa only [hvals_len] using hvals_mem (vals.length - 1) (by omega)
  obtain ⟨hoff_b, hedge_b, hps_b, hts_b, hinTs_b, hvals_b⟩ := hbelow
  obtain ⟨x₁, h1, h1b, h1B, h1Mem⟩ := decodeMatchingFromVals_pre (by omega) hregs hvalsPtr hvalsLen
    hfr hret_mem hvals_b hfit
  by_cases hret : vals[(matchingFlowInstance adj ps ts).m - 1].toNat = ts.length
  · have hbr : (Cond.eq dB dTsLen).Holds x₁ := by
      simp only [Cond.holds_eq, h1B, h1b.regs_in.dTsLen_eq, hret]
    obtain ⟨y, h24, hyRegs, hyFr_ge, hyFr_le, hyFound, hySome, hyBelow, hyZero⟩ :=
      decodeMatchingFromVals_pos hps hps_lt hts_lt hadj_lt hvals_len
        (by rw [hret_getD]; omega) h1b (h1Mem ▸ hcsr) (h1Mem ▸ hps_mem) (h1Mem ▸ hts_mem)
        (h1Mem ▸ hinTs) (h1Mem ▸ hvals_mem)
        ⟨hoff_b, hedge_b, hps_b, hts_b, hinTs_b, hvals_b⟩ (h1Mem ▸ hzero) hfit
    exact ⟨y, (h1.seq (ExecWithin.branch_pos hbr h24)).mono (by omega), ⟨hyRegs, hyFr_ge, hyFr_le,
      hyFound, hySome, fun a ha => (hyBelow a ha).trans (congrFun h1Mem a), hyZero⟩⟩
  · have hmof : matchingOfFlow adj ps ts vals = none := by
      unfold matchingOfFlow; dsimp only; rw [ite_eq_right (by rw [hret_getD]; omega)]
    have hbr : ¬(Cond.eq dB dTsLen).Holds x₁ := by
      simp only [Cond.holds_eq, h1B, h1b.regs_in.dTsLen_eq]; exact hret
    have helse : ∃ y, ExecWithin (B := .standard) w ram[dFound ← #0; dOutPtr ← dFr] x₁ y 2 ∧
        DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y ∧
        y.regs dFr = fr₂ ∧ y.regs dFound = 0 ∧ y.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [h1b.dFr_eq, (fits_iff.mpr (by omega) : Fits w 0)]
      exact ⟨(h1b.of_regs (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> wram_simp)).regs_in,
        by wram_simp [h1b.dFr_eq], by wram_simp, by wram_simp [h1Mem]⟩
    obtain ⟨y, h2, hyRegs, hyFr, hyFound, hyMem⟩ := helse
    exact ⟨y, (h1.seq (ExecWithin.branch_neg hbr h2)).mono (by omega), ⟨hyRegs, by omega, by omega,
      by rw [hmof, hyFound]; rfl, (fun _ hM => by rw [hmof] at hM; cases hM),
      fun a _ => congrFun hyMem a, fun a ha => (congrFun hyMem a).trans (hzero a (by omega))⟩⟩

/-! ## Full decoder specification (`decodeMatchingCode`) -/

/-- Helper: unpack `ReadNonnegAnswer.FeasibleSpec` across `rnaMap` into `DecodeRegsIn` and
memory guarantees. -/
private theorem decodeMatching_readNonneg_post {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₁ : ℕ} {x y₁ : Data 24} {zs : List ℤ}
    (hregs : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr x)
    (hfr : x.regs dFr = fr₁) (hzs_len : zs.length = (matchingFlowInstance adj ps ts).m)
    (hzs_nn : ∀ j (hj : j < zs.length), 0 ≤ zs[j])
    (hzero : ∀ a, fr₁ ≤ a → x.mem a = 0)
    (hspec₁ : RAM.IO.ReadNonnegAnswer.FeasibleSpec (x.comap rnaMap) (y₁.comap rnaMap) zs)
    (hframe₁ : ∀ r, (∀ j, rnaMap j ≠ r) → y₁.regs r = x.regs r) :
    DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y₁ ∧
      y₁.regs dFr = fr₁ + (matchingFlowInstance adj ps ts).m ∧
      y₁.regs dValsPtr = fr₁ ∧ y₁.regs dValsLen = zs.length ∧
      (∀ a < fr₁, y₁.mem a = x.mem a) ∧
      (∀ a, fr₁ + (matchingFlowInstance adj ps ts).m ≤ a → y₁.mem a = 0) ∧
      (∀ j (hj : j < zs.length), y₁.mem (fr₁ + j) = zs[j].toNat) := by
  have h1_keep : ∀ r, r = dN ∨ r = dOff ∨ r = dEdge ∨ r = dPsPtr ∨ r = dPsLen ∨
      r = dTsPtr ∨ r = dTsLen ∨ r = dInTs → y₁.regs r = x.regs r := fun r hr =>
    hframe₁ r fun j hj => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (fin_cases j <;> exact absurd hj (by decide))
  refine ⟨⟨(h1_keep dN (by simp only [true_or])).trans hregs.dN_eq,
     (h1_keep dOff (by simp only [true_or, or_true])).trans hregs.dOff_eq,
     (h1_keep dEdge (by simp only [true_or, or_true])).trans hregs.dEdge_eq,
     (h1_keep dPsPtr (by simp only [true_or, or_true])).trans hregs.dPsPtr_eq,
     (h1_keep dPsLen (by simp only [true_or, or_true])).trans hregs.dPsLen_eq,
     (h1_keep dTsPtr (by simp only [true_or, or_true])).trans hregs.dTsPtr_eq,
     (h1_keep dTsLen (by simp only [true_or, or_true])).trans hregs.dTsLen_eq,
     (h1_keep dInTs (by simp only [or_true])).trans hregs.dInTs_eq,
     by simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.outAddr,
         RAM.IO.ReadSignedAnswer.outAddr, rnaMap, hregs.dOutAddr_eq] using hspec₁.outAddr_eq,
     by simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.ell,
         RAM.IO.ReadSignedAnswer.ell, rnaMap, hregs.dEll_eq] using hspec₁.ell_eq⟩,
    by simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.fr, RAM.IO.ReadSignedAnswer.fr,
         rnaMap, hfr, hzs_len] using hspec₁.fr_eq,
    by simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.outArr, RAM.IO.ReadNonnegAnswer.fr,
         RAM.IO.ReadSignedAnswer.outArr, RAM.IO.ReadSignedAnswer.fr, rnaMap, hfr]
         using hspec₁.outArr_eq,
    by simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.count,
         RAM.IO.ReadSignedAnswer.count, rnaMap] using hspec₁.count_eq,
    fun a ha => hspec₁.frame.eq_of_lt (by
      simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.fr, RAM.IO.ReadSignedAnswer.fr,
        rnaMap, hfr] using ha),
    fun a ha => by
      have hfr_eq := hspec₁.frame.eq_of_ge (by
        simpa only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.fr, RAM.IO.ReadSignedAnswer.fr,
          rnaMap, hfr, hzs_len] using ha)
      rw [Data.comap_mem, Data.comap_mem] at hfr_eq; rw [hfr_eq]; exact hzero a (by omega),
    fun j hj => by
      have hm := hspec₁.mag_eq j hj
      simp only [Data.comap_mem, Data.comap_regs, RAM.IO.ReadNonnegAnswer.fr,
        RAM.IO.ReadSignedAnswer.fr, rnaMap, hfr] at hm
      have hnn := hzs_nn j hj; omega⟩

/-- Helper: executes the `ReadNonnegAnswer` prefix of `decodeMatchingCode`, decoding `F.answer I`
into `I.m` nonnegative words at `[fr₁, fr₁ + I.m)`. -/
private theorem decodeMatching_readNonneg_call (F : FlowOracle) {w : ℕ} {adj : List (List ℕ)}
    {ps ts : List ℕ} {offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₁ : ℕ} {x : Data 24}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hregs : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr x)
    (hfr : x.regs dFr = fr₁)
    (hout : outputList x.mem outAddr = F.answer (matchingFlowInstance adj ps ts))
    (hout_fr : outAddr + 1 + (F.answer (matchingFlowInstance adj ps ts)).length ≤ fr₁)
    (hzero : ∀ a, fr₁ ≤ a → x.mem a = 0)
    (hfit : fr₁ + (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length < 2 ^ w) :
    let I := matchingFlowInstance adj ps ts
    ∃ y₁, ∃ zs : List ℤ, ExecWithin w (RAM.IO.ReadNonnegAnswer.program.rename rnaMap) x y₁
        (8 * (1 + 3 * I.m) + 12) ∧
      zs.length = I.m ∧ (∀ j (hj : j < zs.length), 0 ≤ zs[j]) ∧
      ramMatchingOracle F adj ps ts = matchingOfFlow adj ps ts zs ∧
      DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y₁ ∧
      y₁.regs dFr = fr₁ + I.m ∧ y₁.regs dValsPtr = fr₁ ∧ y₁.regs dValsLen = zs.length ∧
      (∀ a < fr₁, y₁.mem a = x.mem a) ∧ (∀ a, fr₁ + I.m ≤ a → y₁.mem a = 0) ∧
      (∀ j (hj : j < zs.length), y₁.mem (fr₁ + j) = zs[j].toNat) := by
  intro I
  obtain ⟨f, hmin, hans⟩ := matchingFlowInstance_answer_exists_minCostFlow
    (F.answer_isCorrect (matchingFlowInstance_isValid hps_lt hts_lt))
  set zs : List ℤ := (List.finRange I.m).map f
  have hzs_len : zs.length = I.m := by simp only [zs, List.length_map, List.length_finRange]
  have hzs_flat : zs.flatMap (encodeInt I.limbWidth) =
      (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (f j) :=
    List.flatMap_map f (encodeInt I.limbWidth) (List.finRange I.m)
  have hout_zs : outputList (x.comap rnaMap).mem
      ((x.comap rnaMap).regs RAM.IO.ReadNonnegAnswer.outAddr) =
      1 :: zs.flatMap (encodeInt ((x.comap rnaMap).regs RAM.IO.ReadNonnegAnswer.ell)) := by
    simp only [Data.comap_mem, Data.comap_regs, RAM.IO.ReadNonnegAnswer.outAddr,
      RAM.IO.ReadNonnegAnswer.ell, RAM.IO.ReadSignedAnswer.outAddr, RAM.IO.ReadSignedAnswer.ell,
      rnaMap, hregs.dOutAddr_eq, hregs.dEll_eq]
    rw [hout, hans, hzs_flat]
  have hzs_nn : ∀ j (hj : j < zs.length), 0 ≤ zs[j] := fun j hj => by
    simp only [zs, List.getElem_map, List.getElem_finRange]
    exact (matchingFlow_val_bounds hmin.left ⟨j, by dsimp only [I] at hzs_len; omega⟩).left
  have hzs_fit : ∀ z ∈ zs, Fits w z.natAbs := fun z hz => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    have hlo : 0 ≤ (I.edge j).lower := by rw [matchingFlowInstance_lower_zero]
    have hle := (RAM.IO.nonneg_and_natAbs_le_of_isFeasible hmin.left hlo).right
    have hup := matchingFlowInstance_upper_toNat_le adj ps ts j
    exact fits_iff.mpr (by have := matchingFlowInstance_m adj ps ts; omega)
  have hdisj : (x.comap rnaMap).regs RAM.IO.ReadNonnegAnswer.outAddr + 2 +
      (zs.flatMap (encodeInt ((x.comap rnaMap).regs RAM.IO.ReadNonnegAnswer.ell))).length ≤
      (x.comap rnaMap).regs RAM.IO.ReadNonnegAnswer.fr := by
    simp only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.outAddr, RAM.IO.ReadNonnegAnswer.ell,
      RAM.IO.ReadNonnegAnswer.fr, RAM.IO.ReadSignedAnswer.outAddr, RAM.IO.ReadSignedAnswer.ell,
      RAM.IO.ReadSignedAnswer.fr, rnaMap, hregs.dOutAddr_eq, hregs.dEll_eq, hfr]
    have hlen_ans : (F.answer I).length = 1 + (zs.flatMap (encodeInt I.limbWidth)).length := by
      rw [hans, ← hzs_flat, List.length_cons]; omega
    dsimp only [I] at hlen_ans; omega
  obtain ⟨y₀, hy₀, hspec₀⟩ := RAM.IO.ReadNonnegAnswer.exec_feasible (w := w) (x.comap rnaMap)
    hout_zs hzs_fit hdisj (fits_iff.mpr (by
      simp only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.fr, RAM.IO.ReadSignedAnswer.fr,
        rnaMap, hfr, hzs_len]; dsimp only [I]; omega))
  obtain ⟨y₁, h1, hspec₁, hframe₁⟩ := ExecWithin.rename_post
    (Q := fun s => RAM.IO.ReadNonnegAnswer.FeasibleSpec (x.comap rnaMap) s zs)
    rnaMap_injective ⟨y₀, hy₀, hspec₀⟩
  have hlen_ans_le : 1 + (zs.flatMap (encodeInt ((x.comap rnaMap).regs
      RAM.IO.ReadNonnegAnswer.ell))).length ≤ 1 + 3 * I.m := by
    simp only [Data.comap_regs, RAM.IO.ReadNonnegAnswer.ell, RAM.IO.ReadSignedAnswer.ell,
      rnaMap, hregs.dEll_eq]
    rw [hzs_flat]
    simpa only [List.length_cons, Nat.add_comm] using matchingFlowAnswer_length_le hmin.left
  exact ⟨y₁, zs, h1.mono (by omega), hzs_len, hzs_nn, ramMatchingOracle_eq_of_answer hans,
    decodeMatching_readNonneg_post hregs hfr hzs_len hzs_nn hzero hspec₁ hframe₁⟩

/-- Specification of `decodeMatchingCode`: given a valid flow answer `F.answer I` for
`I = matchingFlowInstance adj ps ts` at `dOutAddr` and limb width `I.limbWidth` in `dEll`, computes
`ramMatchingOracle F adj ps ts` in `35 * |ps| + 46 * psDegSum adj ps + 39 * |ts| + 80`
instructions. -/
theorem decodeMatchingCode_spec (F : FlowOracle) {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₁ : ℕ} {x : Data 24}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hregs : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr x)
    (hfr : x.regs dFr = fr₁)
    (hout : outputList x.mem outAddr = F.answer (matchingFlowInstance adj ps ts))
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hinTs : ∀ u < adj.length, x.mem (inTsPtr + u) = if u ∈ ts then 1 else 0)
    (hbelow : offPtr + adj.length + 1 ≤ fr₁ ∧ edgePtr + edgeCount adj ≤ fr₁ ∧
      psPtr + ps.length ≤ fr₁ ∧ tsPtr + ts.length ≤ fr₁ ∧
      inTsPtr + adj.length ≤ fr₁ ∧
      outAddr + 1 + (F.answer (matchingFlowInstance adj ps ts)).length ≤ fr₁)
    (hzero : ∀ a, fr₁ ≤ a → x.mem a = 0)
    (hfit : fr₁ + (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ y, ExecWithin w decodeMatchingCode x y
        (35 * ps.length + 46 * psDegSum adj ps + 39 * ts.length + 80) ∧
      DecodePost adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr fr₁ x.mem
        (ramMatchingOracle F adj ps ts) y := by
  obtain ⟨hoff_b, hedge_b, hps_b, hts_b, hinTs_b, hout_b⟩ := hbelow
  obtain ⟨y₁, zs, h1, hzs_len, hzs_nn, horacle, h1Regs, h1Fr, h1VP, h1VL, h1Below, h1Zero,
      h1Vals⟩ :=
    decodeMatching_readNonneg_call F hps_lt hts_lt hregs hfr hout hout_b hzero hfit
  obtain ⟨y, h2, ⟨hyRegs, hyFr_ge, hyFr_le, hyFound, hySome, hyBelow, hyZero⟩⟩ :=
    decodeMatchingFromValsCode_spec (w := w) hps hps_lt hts_lt hadj_lt hzs_len hzs_nn h1Regs
      h1VP h1VL h1Fr
      (hcsr.frame (fun u hu => h1Below _ (by omega))
        (fun p hp => h1Below _ (by rw [numEdges_eq_edgeCount] at hp; omega)))
      (hps_mem.frame fun p _ hp => h1Below p (by omega))
      (hts_mem.frame fun p _ hp => h1Below p (by omega))
      (fun u hu => (h1Below _ (by omega)).trans (hinTs u hu)) h1Vals
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ h1Zero (by omega)
  have hm_le : (matchingFlowInstance adj ps ts).m ≤
      ps.length + psDegSum adj ps + ts.length + 1 := by
    have := matchingFlowInstance_m adj ps ts; have := midEdgeCount_le_psDegSum adj ps ts; omega
  refine ⟨y, (h1.seq h2).mono (by omega),
    ⟨hyRegs, by omega, by omega, by rw [horacle]; exact hyFound, fun M hM => by
        rw [horacle] at hM; obtain ⟨ho1, ho2, hoH⟩ := hySome M hM; exact ⟨by omega, ho2, hoH⟩,
     fun a ha => (hyBelow a (by omega)).trans (h1Below a ha), hyZero⟩⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
