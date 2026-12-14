/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.DecodeMath

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# CSR scan and output loops for word-RAM matching decoding

Defines the `Fin 24` register layout (`DecodeReg`), the middle-layer CSR scan (`scanMidInnerCode`,
`scanMidOuterCode`), and the matching-pair extraction loop (`buildMatchLoopCode`) used by
`RAM/Matching/Decode.lean`, together with their execution specifications (`scanMidOuterLoop_spec`,
`buildMatchLoopCode_spec`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow

/-! ## Register layout for matching decoding (`Fin 24`) -/

namespace DecodeReg

/-- Number of vertices `n = adj.length` (preserved). -/
abbrev dN : Fin 24 := 0
/-- CSR offset array base pointer (preserved). -/
abbrev dOff : Fin 24 := 1
/-- CSR edge target array base pointer (preserved). -/
abbrev dEdge : Fin 24 := 2
/-- Pre-terminal list `ps` base pointer (preserved). -/
abbrev dPsPtr : Fin 24 := 3
/-- Pre-terminal count `ps.length` (preserved). -/
abbrev dPsLen : Fin 24 := 4
/-- Terminal list `ts` base pointer (preserved). -/
abbrev dTsPtr : Fin 24 := 5
/-- Terminal count `ts.length` (preserved). -/
abbrev dTsLen : Fin 24 := 6
/-- Indicator array `inTs[0..n)` base pointer (preserved). -/
abbrev dInTs : Fin 24 := 7
/-- Input address of the length-prefixed flow answer `F.answer I` (preserved). -/
abbrev dOutAddr : Fin 24 := 8
/-- Input limb width `I.limbWidth` (preserved). -/
abbrev dEll : Fin 24 := 9
/-- Frontier address (input `fr₁`, updated to `fr'`). -/
abbrev dFr : Fin 24 := 10
/-- Output flag: `1` if a saturating matching was found, `0` otherwise. -/
abbrev dFound : Fin 24 := 11
/-- Output pointer to `HoldsMatching` when `dFound = 1`. -/
abbrev dOutPtr : Fin 24 := 12
/-- Decoded flow array length `I.m` (set by `ReadNonnegAnswer`). -/
abbrev dValsLen : Fin 24 := 13
/-- Constant `0`. -/
abbrev dZero : Fin 24 := 14
/-- Constant `1`. -/
abbrev dOne : Fin 24 := 15
/-- Outer loop counter. -/
abbrev dIdx : Fin 24 := 16
/-- Inner CSR edge cursor. -/
abbrev dInner : Fin 24 := 17
/-- Inner CSR edge stop `off[p + 1]`. -/
abbrev dEnd : Fin 24 := 18
/-- Running arc index into `vals` / write cursor for matching pairs. -/
abbrev dEIdx : Fin 24 := 19
/-- Scratch register A. -/
abbrev dA : Fin 24 := 20
/-- Scratch register B. -/
abbrev dB : Fin 24 := 21
/-- Base pointer of decoded flow array `vals[0..I.m)` (set by `ReadNonnegAnswer`). -/
abbrev dValsPtr : Fin 24 := 22
/-- Scratch register C. -/
abbrev dC : Fin 24 := 23

/-- Register embedding of `RAM.IO.ReadNonnegAnswer` (`Fin 14`) into `Fin 24`, keeping
`dN..dInTs` and `dOutPtr` untouched. -/
@[expose] def rnaMap : Fin 14 → Fin 24
  | ⟨0, _⟩ => dOutAddr
  | ⟨1, _⟩ => dEll
  | ⟨2, _⟩ => dFr
  | ⟨3, _⟩ => dFound
  | ⟨4, _⟩ => dValsLen
  | ⟨5, _⟩ => dValsPtr
  | ⟨6, _⟩ => dZero
  | ⟨7, _⟩ => dOne
  | ⟨8, _⟩ => dIdx
  | ⟨9, _⟩ => dInner
  | ⟨10, _⟩ => dEnd
  | ⟨11, _⟩ => dEIdx
  | ⟨12, _⟩ => dA
  | ⟨13, _⟩ => dB

/-- `rnaMap` is injective. -/
theorem rnaMap_injective : Function.Injective rnaMap := by decide

end DecodeReg

open DecodeReg

/-! ## Subprograms and main decoder code -/

/-- Inner loop scanning row `p = dA` of CSR adjacency, updating `matchOf[u]` at `dFr + u` on the
first positive-flow arc `(p, u)` with `inTs[u] = 1`. -/
@[expose] def scanMidInnerCode : Code .standard 24 :=
  ram[
    while dInner < dEnd do [
      dB ← dEdge + dInner;
      dB ← *dB;
      dC ← dInTs + dB;
      dC ← *dC;
      if dC = dOne then [
        dC ← dValsPtr + dEIdx;
        dC ← *dC;
        if dZero < dC then [
          dC ← dFr + dB;
          dC ← *dC;
          if dC = dZero then [
            dC ← dFr + dB;
            dB ← dA + dOne;
            *dC ← dB
          ] else [ dC ← dC ]
        ] else [ dC ← dC ];
        dEIdx ← dEIdx + dOne
      ] else [ dC ← dC ];
      dInner ← dInner + dOne
    ]
  ]

/-- Outer loop scanning all `p ∈ ps` to populate `matchOf[0..n)` at `dFr`. -/
@[expose] def scanMidOuterCode : Code .standard 24 :=
  .seq ram[dEIdx ← dPsLen; dIdx ← #0]
    (.loop (.lt dIdx dPsLen)
      (.seq ram[
          dA ← dPsPtr + dIdx;
          dA ← *dA;
          dB ← dOff + dA;
          dInner ← *dB;
          dB ← dB + dOne;
          dEnd ← *dB
        ]
        (.seq scanMidInnerCode (.op (.bin .add dIdx dIdx dOne)))))

/-- Output loop reading `matchOf[ts[i]]` and writing pairs `(p, t)` at `dOutPtr = dFr + n`. -/
@[expose] def buildMatchLoopCode : Code .standard 24 :=
  .seq ram[dOutPtr ← dFr + dN; dFound ← #1; dIdx ← #0; dEIdx ← dOutPtr]
    (.seq
      (.loop (.lt dIdx dTsLen)
        ram[
          dA ← dTsPtr + dIdx;
          dA ← *dA;
          dB ← dFr + dA;
          dB ← *dB;
          if dB = dZero then [
            dFound ← #0;
            dIdx ← dTsLen
          ] else [
            dB ← dB - dOne;
            *dEIdx ← dB;
            dEIdx ← dEIdx + dOne;
            *dEIdx ← dA;
            dEIdx ← dEIdx + dOne;
            dIdx ← dIdx + dOne
          ]
        ])
      (.op (.copy dFr dEIdx)))


/-- Preserved input registers of `decodeMatchingCode`. -/
structure DecodeRegsIn (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr inTsPtr outAddr : ℕ) (d : Data 24) : Prop where
  dN_eq : d.regs dN = adj.length
  dOff_eq : d.regs dOff = offPtr
  dEdge_eq : d.regs dEdge = edgePtr
  dPsPtr_eq : d.regs dPsPtr = psPtr
  dPsLen_eq : d.regs dPsLen = ps.length
  dTsPtr_eq : d.regs dTsPtr = tsPtr
  dTsLen_eq : d.regs dTsLen = ts.length
  dInTs_eq : d.regs dInTs = inTsPtr
  dOutAddr_eq : d.regs dOutAddr = outAddr
  dEll_eq : d.regs dEll = (matchingFlowInstance adj ps ts).limbWidth


/-! ## Proof of `decodeMatchingFromValsCode` -/

/-- Register-preservation invariant shared by the scanning and decoding loops in `DecodeScan.lean`
and `Decode.lean`. -/
structure DecBase (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ : ℕ) (d : Data 24) : Prop where
  /-- Input registers are preserved. -/
  regs_in : DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr d
  /-- Frontier register holds `fr₂`. -/
  dFr_eq : d.regs dFr = fr₂
  /-- Decoded flow-values pointer holds `valsPtr`. -/
  dValsPtr_eq : d.regs dValsPtr = valsPtr
  /-- Decoded flow-values length holds `valsLen`. -/
  dValsLen_eq : d.regs dValsLen = valsLen
  /-- Constant register `dZero` holds `0`. -/
  dZero_eq : d.regs dZero = 0
  /-- Constant register `dOne` holds `1`. -/
  dOne_eq : d.regs dOne = 1

/-- `DecBase` is preserved when registers outside the scratch slice are unchanged. -/
theorem DecBase.of_regs {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ : ℕ} {d d' : Data 24}
    (hb : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ d)
    (h : ∀ r, r = dN ∨ r = dOff ∨ r = dEdge ∨ r = dPsPtr ∨ r = dPsLen ∨ r = dTsPtr ∨
      r = dTsLen ∨ r = dInTs ∨ r = dOutAddr ∨ r = dEll ∨ r = dFr ∨ r = dValsPtr ∨
      r = dValsLen ∨ r = dZero ∨ r = dOne → d'.regs r = d.regs r) :
    DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ d' :=
  ⟨⟨(h dN (by simp only [true_or])).trans hb.regs_in.dN_eq,
    (h dOff (by simp only [true_or, or_true])).trans hb.regs_in.dOff_eq,
    (h dEdge (by simp only [true_or, or_true])).trans hb.regs_in.dEdge_eq,
    (h dPsPtr (by simp only [true_or, or_true])).trans hb.regs_in.dPsPtr_eq,
    (h dPsLen (by simp only [true_or, or_true])).trans hb.regs_in.dPsLen_eq,
    (h dTsPtr (by simp only [true_or, or_true])).trans hb.regs_in.dTsPtr_eq,
    (h dTsLen (by simp only [true_or, or_true])).trans hb.regs_in.dTsLen_eq,
    (h dInTs (by simp only [true_or, or_true])).trans hb.regs_in.dInTs_eq,
    (h dOutAddr (by simp only [true_or, or_true])).trans hb.regs_in.dOutAddr_eq,
    (h dEll (by simp only [true_or, or_true])).trans hb.regs_in.dEll_eq⟩,
   (h dFr (by simp only [true_or, or_true])).trans hb.dFr_eq,
   (h dValsPtr (by simp only [true_or, or_true])).trans hb.dValsPtr_eq,
   (h dValsLen (by simp only [true_or, or_true])).trans hb.dValsLen_eq,
   (h dZero (by simp only [true_or, or_true])).trans hb.dZero_eq,
   (h dOne (by simp only [or_true])).trans hb.dOne_eq⟩

/-- Helper: extending a filtered neighbour list by `[t]` does not change existence of a positive
flow entry for `u` whenever either `u ≠ t` or the new entry is non-positive. -/
private theorem exists_pos_append_iff {l : List ℕ} {t u eStart : ℕ} {vals : List ℤ}
    (hskip : u ≠ t ∨ ¬(0 < vals.getD (eStart + l.length) 0)) :
    (∃ s, ∃ hs : s < l.length, l[s] = u ∧ 0 < vals.getD (eStart + s) 0) ↔
    (∃ s, ∃ hs : s < (l ++ [t]).length, (l ++ [t])[s] = u ∧ 0 < vals.getD (eStart + s) 0) := by
  constructor
  · rintro ⟨s, hs, hget, hv⟩
    refine ⟨s, by rw [List.length_append]; omega, ?_, hv⟩
    simpa only [List.getElem_append_left hs] using hget
  · rintro ⟨s, hs, hget, hv⟩
    have hlt_s : s < l.length := by
      by_contra hge
      have hseq : s = l.length := by rw [List.length_append, List.length_singleton] at hs; omega
      subst hseq
      simp only [List.getElem_append_right (le_refl l.length), List.getElem_singleton] at hget
      rcases hskip with hne | hnp
      · exact hne hget.symm
      · exact hnp hv
    refine ⟨s, hlt_s, ?_, hv⟩
    simpa only [List.getElem_append_left hlt_s] using hget

open Classical in
/-- Loop invariant for `scanMidInnerCode` on vertex `p = adj[p]`. -/
private structure ScanMidInnerInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ : ℕ)
    (vals : List ℤ) (mem₀ : ℕ → ℕ) (hp : p < adj.length) (d : Data 24) : Prop where
  base : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ d
  dA_eq : d.regs dA = p
  dEnd_eq : d.regs dEnd = Weighted.csrOffset adj (p + 1)
  dIdx_eq : d.regs dIdx = idx₀
  inner_ge : Weighted.csrOffset adj p ≤ d.regs dInner
  inner_le : d.regs dInner ≤ Weighted.csrOffset adj (p + 1)
  dEIdx_eq : d.regs dEIdx =
    eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter (· ∈ ts)).length
  match_eq : ∀ u < adj.length, d.mem (fr₂ + u) =
    if mem₀ (fr₂ + u) ≠ 0 then mem₀ (fr₂ + u)
    else if ∃ s, ∃ hs : s < ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
          (· ∈ ts)).length,
        ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter (· ∈ ts))[s] = u ∧
          0 < vals.getD (eStart + s) 0
      then p + 1 else 0
  frame : ∀ a, a < fr₂ ∨ fr₂ + adj.length ≤ a → d.mem a = mem₀ a

open Classical in
/-- Helper: `matchOf[t] = 0` write-through update for `scanMidInner_step_pos`. -/
private theorem scanMidInner_match_write {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ e : ℕ}
    {vals : List ℤ} {mem₀ : ℕ → ℕ} {hp : p < adj.length} {d : Data 24}
    (hi : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart idx₀ vals mem₀ hp d)
    (he_eq : d.regs dInner = e) (hj : e - Weighted.csrOffset adj p < adj[p].length)
    (ht_lt : adj[p][e - Weighted.csrOffset adj p] < adj.length)
    (ht_mem : adj[p][e - Weighted.csrOffset adj p] ∈ ts)
    (hs0_lt : eStart + ((adj[p].take (e - Weighted.csrOffset adj p)).filter (· ∈ ts)).length <
      vals.length)
    (hv_pos : 0 < vals[eStart + ((adj[p].take (e - Weighted.csrOffset adj p)).filter
      (· ∈ ts)).length].toNat)
    (hm0 : d.mem (fr₂ + adj[p][e - Weighted.csrOffset adj p]) = 0) :
    let j := e - Weighted.csrOffset adj p
    let t := adj[p][j]
    ∀ u < adj.length,
      Function.update d.mem (fr₂ + t) (p + 1) (fr₂ + u) =
      if mem₀ (fr₂ + u) ≠ 0 then mem₀ (fr₂ + u)
      else if ∃ s, ∃ hs : s < ((adj[p].take (j + 1)).filter (· ∈ ts)).length,
          ((adj[p].take (j + 1)).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
        then p + 1 else 0 := by
  intro j t u hu
  set s0 := ((adj[p].take j).filter (· ∈ ts)).length
  have hfilt_succ : (adj[p].take (j + 1)).filter (· ∈ ts) =
      (adj[p].take j).filter (· ∈ ts) ++ [t] := by
    rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons,
      decide_eq_true ht_mem]; rfl
  have hv_getD : vals.getD (eStart + s0) 0 = vals[eStart + s0] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs0_lt, Option.getD_some]
  simp only [hfilt_succ]
  by_cases hut : u = t
  · subst hut; rw [Function.update_self]
    have hxm0 : mem₀ (fr₂ + t) = 0 := by
      have hdt := hi.match_eq t ht_lt; rw [he_eq, hm0] at hdt
      by_contra hxt; rw [ite_eq_left hxt] at hdt; exact hxt hdt.symm
    rw [ite_eq_right (not_not.mpr hxm0), ite_eq_left ⟨s0,
      by rw [List.length_append, List.length_singleton]; omega,
      by simp only [List.getElem_append_right (le_refl s0), List.getElem_singleton],
      by rw [hv_getD]; dsimp only [j, s0] at hv_pos ⊢; omega⟩]
  · rw [Function.update_of_ne (show fr₂ + u ≠ fr₂ + t by omega), hi.match_eq u hu, he_eq]
    by_cases hxu : mem₀ (fr₂ + u) ≠ 0
    · rw [ite_eq_left hxu, ite_eq_left hxu]
    · rw [ite_eq_right hxu, ite_eq_right hxu]
      have hiff := exists_pos_append_iff (l := (adj[p].take j).filter (· ∈ ts))
        (t := t) (u := u) (eStart := eStart) (vals := vals) (Or.inl hut)
      by_cases h1 : ∃ s, ∃ hs : s < ((adj[p].take j).filter (· ∈ ts)).length,
          ((adj[p].take j).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

open Classical in
/-- Helper: `matchOf[t] ≠ 0` preservation for `scanMidInner_step_pos`. -/
private theorem scanMidInner_match_keep {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ e : ℕ}
    {vals : List ℤ} {mem₀ : ℕ → ℕ} {hp : p < adj.length} {d : Data 24}
    (hi : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart idx₀ vals mem₀ hp d)
    (he_eq : d.regs dInner = e) (hj : e - Weighted.csrOffset adj p < adj[p].length)
    (ht_lt : adj[p][e - Weighted.csrOffset adj p] < adj.length)
    (ht_mem : adj[p][e - Weighted.csrOffset adj p] ∈ ts)
    (hm0 : d.mem (fr₂ + adj[p][e - Weighted.csrOffset adj p]) ≠ 0) :
    let j := e - Weighted.csrOffset adj p
    ∀ u < adj.length,
      d.mem (fr₂ + u) =
      if mem₀ (fr₂ + u) ≠ 0 then mem₀ (fr₂ + u)
      else if ∃ s, ∃ hs : s < ((adj[p].take (j + 1)).filter (· ∈ ts)).length,
          ((adj[p].take (j + 1)).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
        then p + 1 else 0 := by
  intro j u hu
  set t := adj[p][j]
  have hfilt_succ : (adj[p].take (j + 1)).filter (· ∈ ts) =
      (adj[p].take j).filter (· ∈ ts) ++ [t] := by
    rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons,
      decide_eq_true ht_mem]; rfl
  simp only [hfilt_succ]
  rw [hi.match_eq u hu, he_eq]
  by_cases hxu : mem₀ (fr₂ + u) ≠ 0
  · rw [ite_eq_left hxu, ite_eq_left hxu]
  · rw [ite_eq_right hxu, ite_eq_right hxu]
    by_cases hut : u = t
    · subst hut
      have hdt := hi.match_eq t ht_lt; rw [he_eq, ite_eq_right hxu] at hdt
      have hprev : ∃ s, ∃ hs : s < ((adj[p].take j).filter (· ∈ ts)).length,
          ((adj[p].take j).filter (· ∈ ts))[s] = t ∧ 0 < vals.getD (eStart + s) 0 := by
        by_contra hno; rw [ite_eq_right hno] at hdt; exact hm0 hdt
      obtain ⟨s, hs, hget, hv⟩ := hprev
      rw [ite_eq_left ⟨s, hs, hget, hv⟩, ite_eq_left ⟨s, by rw [List.length_append]; omega,
        by simpa only [List.getElem_append_left hs] using hget, hv⟩]
    · have hiff := exists_pos_append_iff (l := (adj[p].take j).filter (· ∈ ts))
        (t := t) (u := u) (eStart := eStart) (vals := vals) (Or.inl hut)
      by_cases h1 : ∃ s, ∃ hs : s < ((adj[p].take j).filter (· ∈ ts)).length,
          ((adj[p].take j).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

open Classical in
/-- Helper: one step of `scanMidInnerCode` when `t ∈ ts` and `0 < vals[eStart + s0]`. -/
private theorem scanMidInner_step_pos {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ : ℕ}
    {vals : List ℤ} {mem₀ : ℕ → ℕ} {hp : p < adj.length} {d : Data 24}
    (hi : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart idx₀ vals mem₀ hp d)
    (hlt : d.regs dInner < Weighted.csrOffset adj (p + 1))
    (hj : d.regs dInner - Weighted.csrOffset adj p < adj[p].length)
    (ht_lt : adj[p][d.regs dInner - Weighted.csrOffset adj p] < adj.length)
    (ht_mem : adj[p][d.regs dInner - Weighted.csrOffset adj p] ∈ ts)
    (hs0_lt : eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
      (· ∈ ts)).length < vals.length)
    (hv_pos : 0 < vals[eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
      (· ∈ ts)).length].toNat)
    (ht_eq : d.mem (edgePtr + d.regs dInner) = adj[p][d.regs dInner - Weighted.csrOffset adj p])
    (hin_eq : d.mem (inTsPtr + adj[p][d.regs dInner - Weighted.csrOffset adj p]) = 1)
    (hv_eq : d.mem (valsPtr + (eStart + ((adj[p].take
      (d.regs dInner - Weighted.csrOffset adj p)).filter (· ∈ ts)).length)) =
      vals[eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
        (· ∈ ts)).length].toNat)
    (hfits : Fits w (edgePtr + d.regs dInner) ∧
      Fits w (inTsPtr + adj[p][d.regs dInner - Weighted.csrOffset adj p]) ∧
      Fits w (valsPtr + (eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
        (· ∈ ts)).length)) ∧
      Fits w (fr₂ + adj[p][d.regs dInner - Weighted.csrOffset adj p]) ∧
      Fits w (p + 1) ∧
      Fits w (eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
        (· ∈ ts)).length + 1) ∧
      Fits w (d.regs dInner + 1)) :
    ∃ z, ExecWithin w
        ram[
          dB ← dEdge + dInner; dB ← *dB; dC ← dInTs + dB; dC ← *dC;
          if dC = dOne then [
            dC ← dValsPtr + dEIdx; dC ← *dC;
            if dZero < dC then [
              dC ← dFr + dB; dC ← *dC;
              if dC = dZero then [
                dC ← dFr + dB; dB ← dA + dOne; *dC ← dB
              ] else [ dC ← dC ]
            ] else [ dC ← dC ];
            dEIdx ← dEIdx + dOne
          ] else [ dC ← dC ];
          dInner ← dInner + dOne
        ] d z 20 ∧
      ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
        eStart idx₀ vals mem₀ hp z ∧
      Weighted.csrOffset adj (p + 1) - z.regs dInner <
        Weighted.csrOffset adj (p + 1) - d.regs dInner := by
  set e0 := Weighted.csrOffset adj p; set e := d.regs dInner
  set j := e - e0; set t := adj[p][j]
  obtain ⟨hf_ea, hf_ia, hf_va, hf_ft, hf_p1, hf_ei1, hf_e1⟩ := hfits
  have hfilt_succ : (adj[p].take (j + 1)).filter (· ∈ ts) =
      (adj[p].take j).filter (· ∈ ts) ++ [t] := by
    rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons,
      decide_eq_true ht_mem]; rfl
  by_cases hm0 : d.mem (fr₂ + t) = 0
  · refine WP.exists_execWithin ?_
    wram_exec [hi.base.regs_in.dEdge_eq, hi.base.regs_in.dInTs_eq, hi.base.dValsPtr_eq,
      hi.base.dFr_eq, hi.base.dZero_eq, hi.base.dOne_eq, hi.dA_eq, hi.dEIdx_eq,
      ht_eq, hin_eq, hv_eq, hv_pos, hm0, hf_ea, hf_ia, hf_va, hf_ft, hf_p1, hf_ei1, hf_e1]
    refine ⟨⟨hi.base.of_regs (fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> wram_simp),
      by wram_simp [hi.dA_eq], by wram_simp [hi.dEnd_eq], by wram_simp [hi.dIdx_eq],
      by wram_simp; have := hi.inner_ge; omega, by wram_simp; omega,
      by wram_simp
         rw [show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
           have := hi.inner_ge; omega, hfilt_succ, List.length_append, List.length_singleton]
         dsimp only [j, e0, e]; omega,
      fun u hu => by
        wram_simp; simp only [Data.set, Data.write,
          show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
            have := hi.inner_ge; omega]
        convert scanMidInner_match_write hi rfl hj ht_lt ht_mem hs0_lt hv_pos hm0 u hu,
      fun a ha => by
        simp only [Data.set, Data.write]
        rw [Function.update_of_ne (by omega)]; exact hi.frame a ha⟩,
      by wram_simp; omega⟩
  · refine WP.exists_execWithin ?_
    wram_exec [hi.base.regs_in.dEdge_eq, hi.base.regs_in.dInTs_eq, hi.base.dValsPtr_eq,
      hi.base.dFr_eq, hi.base.dZero_eq, hi.base.dOne_eq, hi.dA_eq, hi.dEIdx_eq,
      ht_eq, hin_eq, hv_eq, hv_pos, hm0, hf_ea, hf_ia, hf_va, hf_ft, hf_ei1, hf_e1]
    refine ⟨⟨hi.base.of_regs (fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> wram_simp),
      by wram_simp [hi.dA_eq], by wram_simp [hi.dEnd_eq], by wram_simp [hi.dIdx_eq],
      by wram_simp; have := hi.inner_ge; omega, by wram_simp; omega,
      by wram_simp
         rw [show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
           have := hi.inner_ge; omega, hfilt_succ, List.length_append, List.length_singleton]
         dsimp only [j, e0, e]; omega,
      fun u hu => by
        wram_simp; simp only [show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
          have := hi.inner_ge; omega]
        convert scanMidInner_match_keep hi rfl hj ht_lt ht_mem hm0 u hu,
      fun a ha => by simp only [Data.set]; exact hi.frame a ha⟩, by wram_simp; omega⟩

open Classical in
/-- Helper: `t ∈ ts`, `vals[eStart + s0] = 0` branch of `scanMidInner_step`. -/
private theorem scanMidInner_step_zero {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ : ℕ}
    {vals : List ℤ} {mem₀ : ℕ → ℕ} {hp : p < adj.length} {d : Data 24}
    (hi : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart idx₀ vals mem₀ hp d)
    (hlt : d.regs dInner < Weighted.csrOffset adj (p + 1))
    (hj : d.regs dInner - Weighted.csrOffset adj p < adj[p].length)
    (ht_mem : adj[p][d.regs dInner - Weighted.csrOffset adj p] ∈ ts)
    (hs0_lt : eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
      (· ∈ ts)).length < vals.length)
    (hv_pos : ¬(0 < vals[eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
      (· ∈ ts)).length].toNat))
    (ht_eq : d.mem (edgePtr + d.regs dInner) = adj[p][d.regs dInner - Weighted.csrOffset adj p])
    (hin_eq : d.mem (inTsPtr + adj[p][d.regs dInner - Weighted.csrOffset adj p]) = 1)
    (hv_eq : d.mem (valsPtr + (eStart + ((adj[p].take
      (d.regs dInner - Weighted.csrOffset adj p)).filter (· ∈ ts)).length)) =
      vals[eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
        (· ∈ ts)).length].toNat)
    (hfits : Fits w (edgePtr + d.regs dInner) ∧
      Fits w (inTsPtr + adj[p][d.regs dInner - Weighted.csrOffset adj p]) ∧
      Fits w (valsPtr + (eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
        (· ∈ ts)).length)) ∧
      Fits w (eStart + ((adj[p].take (d.regs dInner - Weighted.csrOffset adj p)).filter
        (· ∈ ts)).length + 1) ∧
      Fits w (d.regs dInner + 1)) :
    ∃ z, ExecWithin w
        ram[
          dB ← dEdge + dInner; dB ← *dB; dC ← dInTs + dB; dC ← *dC;
          if dC = dOne then [
            dC ← dValsPtr + dEIdx; dC ← *dC;
            if dZero < dC then [
              dC ← dFr + dB; dC ← *dC;
              if dC = dZero then [
                dC ← dFr + dB; dB ← dA + dOne; *dC ← dB
              ] else [ dC ← dC ]
            ] else [ dC ← dC ];
            dEIdx ← dEIdx + dOne
          ] else [ dC ← dC ];
          dInner ← dInner + dOne
        ] d z 20 ∧
      ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
        eStart idx₀ vals mem₀ hp z ∧
      Weighted.csrOffset adj (p + 1) - z.regs dInner <
        Weighted.csrOffset adj (p + 1) - d.regs dInner := by
  set e0 := Weighted.csrOffset adj p; set e := d.regs dInner
  set j := e - e0; set t := adj[p][j]
  set s0 := ((adj[p].take j).filter (· ∈ ts)).length
  obtain ⟨hf_ea, hf_ia, hf_va, hf_ei1, hf_e1⟩ := hfits
  have hfilt_succ : (adj[p].take (j + 1)).filter (· ∈ ts) =
      (adj[p].take j).filter (· ∈ ts) ++ [t] := by
    rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons,
      decide_eq_true ht_mem]; rfl
  have hv_zero : ¬(0 < vals.getD (eStart + s0) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs0_lt, Option.getD_some]
    dsimp only [s0, j, e0, e] at hv_pos ⊢; omega
  refine WP.exists_execWithin ?_
  wram_exec [hi.base.regs_in.dEdge_eq, hi.base.regs_in.dInTs_eq, hi.base.dValsPtr_eq,
    hi.base.dFr_eq, hi.base.dZero_eq, hi.base.dOne_eq, hi.dA_eq, hi.dEIdx_eq,
    ht_eq, hin_eq, hv_eq, hv_pos, hf_ea, hf_ia, hf_va, hf_ei1, hf_e1]
  refine ⟨⟨hi.base.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp [hi.dA_eq], by wram_simp [hi.dEnd_eq], by wram_simp [hi.dIdx_eq],
    by wram_simp; have := hi.inner_ge; omega, by wram_simp; omega,
    by wram_simp
       rw [show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
         have := hi.inner_ge; omega, hfilt_succ, List.length_append, List.length_singleton]
       dsimp only [j, e0, e]; omega, ?_,
    fun a ha => by simp only [Data.set]; exact hi.frame a ha⟩, by wram_simp; omega⟩
  intro u hu; wram_simp
  simp only [show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
    have := hi.inner_ge; omega, hfilt_succ]
  rw [hi.match_eq u hu]
  by_cases hxu : mem₀ (fr₂ + u) ≠ 0
  · rw [ite_eq_left hxu, ite_eq_left hxu]
  · rw [ite_eq_right hxu, ite_eq_right hxu]
    have hiff := exists_pos_append_iff (l := (adj[p].take j).filter (· ∈ ts))
      (t := t) (u := u) (eStart := eStart) (vals := vals) (Or.inr hv_zero)
    by_cases h1 : ∃ s, ∃ hs : s < ((adj[p].take j).filter (· ∈ ts)).length,
        ((adj[p].take j).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

/-- Helper: `scanMidInner_step` when `t ∉ ts`. -/
private theorem scanMidInner_step_not_in {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ : ℕ}
    {vals : List ℤ} {mem₀ : ℕ → ℕ} {hp : p < adj.length} {d : Data 24}
    (hi : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart idx₀ vals mem₀ hp d)
    (hlt : d.regs dInner < Weighted.csrOffset adj (p + 1))
    (hj : d.regs dInner - Weighted.csrOffset adj p < adj[p].length)
    (ht_mem : adj[p][d.regs dInner - Weighted.csrOffset adj p] ∉ ts)
    (ht_eq : d.mem (edgePtr + d.regs dInner) = adj[p][d.regs dInner - Weighted.csrOffset adj p])
    (hin_eq : d.mem (inTsPtr + adj[p][d.regs dInner - Weighted.csrOffset adj p]) = 0)
    (hfits : Fits w (edgePtr + d.regs dInner) ∧
      Fits w (inTsPtr + adj[p][d.regs dInner - Weighted.csrOffset adj p]) ∧
      Fits w (d.regs dInner + 1)) :
    ∃ z, ExecWithin w
        ram[
          dB ← dEdge + dInner; dB ← *dB; dC ← dInTs + dB; dC ← *dC;
          if dC = dOne then [
            dC ← dValsPtr + dEIdx; dC ← *dC;
            if dZero < dC then [
              dC ← dFr + dB; dC ← *dC;
              if dC = dZero then [
                dC ← dFr + dB; dB ← dA + dOne; *dC ← dB
              ] else [ dC ← dC ]
            ] else [ dC ← dC ];
            dEIdx ← dEIdx + dOne
          ] else [ dC ← dC ];
          dInner ← dInner + dOne
        ] d z 20 ∧
      ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
        eStart idx₀ vals mem₀ hp z ∧
      Weighted.csrOffset adj (p + 1) - z.regs dInner <
        Weighted.csrOffset adj (p + 1) - d.regs dInner := by
  obtain ⟨hf_ea, hf_ia, hf_e1⟩ := hfits
  set e := d.regs dInner
  set j := e - Weighted.csrOffset adj p
  have hfilt_same : (adj[p].take (j + 1)).filter (· ∈ ts) = (adj[p].take j).filter (· ∈ ts) := by
    rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons,
      decide_eq_false ht_mem]
    simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
  refine WP.exists_execWithin ?_
  wram_exec [hi.base.regs_in.dEdge_eq, hi.base.regs_in.dInTs_eq, hi.base.dOne_eq, hi.dA_eq,
    hi.dEIdx_eq, ht_eq, hin_eq, hf_ea, hf_ia, hf_e1]
  refine ⟨⟨hi.base.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp [hi.dA_eq], by wram_simp [hi.dEnd_eq], by wram_simp [hi.dIdx_eq],
    by wram_simp; have := hi.inner_ge; omega, by wram_simp; omega,
    by wram_simp; rw [show e + 1 - Weighted.csrOffset adj p = j + 1 by have := hi.inner_ge; omega,
        hfilt_same]; exact hi.dEIdx_eq,
    fun u hu => by
      wram_simp
      simp only [show d.regs dInner + 1 - Weighted.csrOffset adj p = j + 1 by
        have := hi.inner_ge; omega, hfilt_same]
      convert hi.match_eq u hu,
    fun a ha => by simp only [Data.set]; exact hi.frame a ha⟩, by wram_simp; omega⟩

open Classical in
/-- Helper: one iteration of the `scanMidInnerCode` loop body. -/
private theorem scanMidInner_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart idx₀ : ℕ}
    {vals : List ℤ} {mem₀ : ℕ → ℕ} {hp : p < adj.length}
    (heStart_le : eStart + ((adj.getD p []).filter (· ∈ ts)).length ≤ vals.length)
    (hcsr : Weighted.HoldsCSR mem₀ offPtr edgePtr adj)
    (hinTs : ∀ u < adj.length, mem₀ (inTsPtr + u) = if u ∈ ts then 1 else 0)
    (hvals_mem : ∀ j (hj : j < vals.length), mem₀ (valsPtr + j) = vals[j].toNat)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : edgePtr + edgeCount adj ≤ fr₂ ∧ inTsPtr + adj.length ≤ fr₂ ∧
      valsPtr + vals.length ≤ fr₂)
    (hfit : fr₂ + adj.length < 2 ^ w) {d : Data 24}
    (hi : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart idx₀ vals mem₀ hp d)
    (hc : (Cond.lt dInner dEnd).Holds d) :
    ∃ z, ExecWithin w
        ram[
          dB ← dEdge + dInner; dB ← *dB; dC ← dInTs + dB; dC ← *dC;
          if dC = dOne then [
            dC ← dValsPtr + dEIdx; dC ← *dC;
            if dZero < dC then [
              dC ← dFr + dB; dC ← *dC;
              if dC = dZero then [
                dC ← dFr + dB; dB ← dA + dOne; *dC ← dB
              ] else [ dC ← dC ]
            ] else [ dC ← dC ];
            dEIdx ← dEIdx + dOne
          ] else [ dC ← dC ];
          dInner ← dInner + dOne
        ] d z 20 ∧
      ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
        eStart idx₀ vals mem₀ hp z ∧
      Weighted.csrOffset adj (p + 1) - z.regs dInner <
        Weighted.csrOffset adj (p + 1) - d.regs dInner := by
  set e0 := Weighted.csrOffset adj p; set e1 := Weighted.csrOffset adj (p + 1)
  have he1 : e1 = e0 + adj[p].length := Weighted.csrOffset_succ hp
  have hgetD : adj.getD p [] = adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have he1_le : e1 ≤ edgeCount adj := Weighted.csrOffset_le_numEdges (by omega)
  have hlt : d.regs dInner < e1 := by simpa only [Cond.holds_lt, hi.dEnd_eq] using hc
  set e := d.regs dInner; set j := e - e0
  have hj : j < adj[p].length := by have := hi.inner_ge; omega
  set t := adj[p][j]
  have ht_lt : t < adj.length := hadj_lt adj[p] (List.getElem_mem hp) t (List.getElem_mem hj)
  have hfl_len_le : ((adj[p].take (j + 1)).filter (· ∈ ts)).length ≤
      ((adj.getD p []).filter (· ∈ ts)).length := by
    rw [hgetD]
    conv_rhs => rw [← List.take_append_drop (j + 1) adj[p], List.filter_append, List.length_append]
    omega
  have ht_eq : d.mem (edgePtr + e) = t := by
    rw [hi.frame _ (Or.inl (by omega)),
      show edgePtr + e = edgePtr + e0 + j by have := hi.inner_ge; omega]
    exact hcsr.edge p hp j hj
  have hin_eq : d.mem (inTsPtr + t) = if t ∈ ts then 1 else 0 := by
    rw [hi.frame _ (Or.inl (by omega))]; exact hinTs t ht_lt
  set s0 := ((adj[p].take j).filter (· ∈ ts)).length
  have hf_ea : Fits w (edgePtr + e) := fits_iff.mpr (by omega)
  have hf_ia : Fits w (inTsPtr + t) := fits_iff.mpr (by omega)
  have hf_e1 : Fits w (e + 1) := fits_iff.mpr (by omega)
  by_cases ht_mem : t ∈ ts
  · have hfilt_succ : (adj[p].take (j + 1)).filter (· ∈ ts) =
        (adj[p].take j).filter (· ∈ ts) ++ [t] := by
      rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons,
        decide_eq_true ht_mem]; rfl
    have hs0_lt : eStart + s0 < vals.length := by
      have : ((adj[p].take (j + 1)).filter (· ∈ ts)).length = s0 + 1 := by
        rw [hfilt_succ, List.length_append, List.length_singleton]
      omega
    have hv_eq : d.mem (valsPtr + (eStart + s0)) = vals[eStart + s0].toNat := by
      rw [hi.frame _ (Or.inl (by omega))]; exact hvals_mem (eStart + s0) hs0_lt
    have hf_va : Fits w (valsPtr + (eStart + s0)) := fits_iff.mpr (by omega)
    have hf_ei1 : Fits w (eStart + s0 + 1) := fits_iff.mpr (by omega)
    have hf_ft : Fits w (fr₂ + t) := fits_iff.mpr (by omega)
    have hf_p1 : Fits w (p + 1) := fits_iff.mpr (by omega)
    by_cases hv_pos : 0 < vals[eStart + s0].toNat
    · exact scanMidInner_step_pos hi hlt hj ht_lt ht_mem hs0_lt hv_pos ht_eq
        (by rw [hin_eq, ite_eq_left ht_mem]) hv_eq
        ⟨hf_ea, hf_ia, hf_va, hf_ft, hf_p1, hf_ei1, hf_e1⟩
    · exact scanMidInner_step_zero hi hlt hj ht_mem hs0_lt hv_pos ht_eq
        (by rw [hin_eq, ite_eq_left ht_mem]) hv_eq ⟨hf_ea, hf_ia, hf_va, hf_ei1, hf_e1⟩
  · exact scanMidInner_step_not_in hi hlt hj ht_mem ht_eq (by rw [hin_eq, ite_eq_right ht_mem])
      ⟨hf_ea, hf_ia, hf_e1⟩

open Classical in
/-- Specification of one row scan (`scanMidInnerCode`) for vertex `p = ps[i]`. -/
private theorem scanMidInnerCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p eStart : ℕ}
    {vals : List ℤ} {x : Data 24}
    (hp : p < adj.length)
    (heStart_le : eStart + ((adj.getD p []).filter (· ∈ ts)).length ≤ vals.length)
    (hb : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ x)
    (hA : x.regs dA = p) (hInner : x.regs dInner = Weighted.csrOffset adj p)
    (hEnd : x.regs dEnd = Weighted.csrOffset adj (p + 1)) (hEIdx : x.regs dEIdx = eStart)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hinTs : ∀ u < adj.length, x.mem (inTsPtr + u) = if u ∈ ts then 1 else 0)
    (hvals_mem : ∀ j (hj : j < vals.length), x.mem (valsPtr + j) = vals[j].toNat)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : edgePtr + edgeCount adj ≤ fr₂ ∧ inTsPtr + adj.length ≤ fr₂ ∧
      valsPtr + vals.length ≤ fr₂)
    (hfit : fr₂ + adj.length < 2 ^ w) :
    ∃ y, ExecWithin w scanMidInnerCode x y (22 * (adj.getD p []).length + 2) ∧
      DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ y ∧
      y.regs dIdx = x.regs dIdx ∧
      y.regs dEIdx = eStart + ((adj.getD p []).filter (· ∈ ts)).length ∧
      (∀ u < adj.length, y.mem (fr₂ + u) =
        if x.mem (fr₂ + u) ≠ 0 then x.mem (fr₂ + u)
        else if ∃ s, ∃ hs : s < ((adj.getD p []).filter (· ∈ ts)).length,
            ((adj.getD p []).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
          then p + 1 else 0) ∧
      (∀ a, a < fr₂ ∨ fr₂ + adj.length ≤ a → y.mem a = x.mem a) := by
  set e0 := Weighted.csrOffset adj p; set e1 := Weighted.csrOffset adj (p + 1)
  have he1 : e1 = e0 + adj[p].length := Weighted.csrOffset_succ hp
  have hgetD : adj.getD p [] = adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hinit : ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart (x.regs dIdx) vals x.mem hp x :=
    ⟨hb, hA, hEnd, rfl, by omega, by omega,
     by rw [hInner, Nat.sub_self, List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
        exact hEIdx,
     fun u hu => by
       rw [hInner, Nat.sub_self, List.take_zero, List.filter_nil]
       by_cases hx0 : x.mem (fr₂ + u) ≠ 0
       · rw [ite_eq_left hx0]
       · push Not at hx0; rw [ite_eq_right (not_not.mpr hx0), hx0]
         exact (ite_eq_right fun ⟨_, hs, _⟩ => by simp only [List.length_nil] at hs; omega).symm,
     fun _ _ => rfl⟩
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 20)
    (ScanMidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ p
      eStart (x.regs dIdx) vals x.mem hp)
    (fun d => e1 - d.regs dInner)
    (fun _ hi hc =>
      scanMidInner_step heStart_le hcsr hinTs hvals_mem hadj_lt hbelow hfit hi hc)
    hinit
  have hge : e1 ≤ y.regs dInner := by simpa only [Cond.holds_lt, hyi.dEnd_eq, not_lt] using hnc
  have hsub : y.regs dInner - e0 = adj[p].length := by have := hyi.inner_le; omega
  have hyEIdx := hyi.dEIdx_eq; have hyMatch := hyi.match_eq
  rw [hsub, List.take_length, ← hgetD] at hyEIdx hyMatch
  exact ⟨y, hy.mono (by rw [hInner, hgetD]; omega), hyi.base, hyi.dIdx_eq, hyEIdx,
    fun u hu => by
      rw [hyMatch u hu]
      by_cases h0 : x.mem (fr₂ + u) ≠ 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : ∃ s, ∃ hs : s < ((adj.getD p []).filter (· ∈ ts)).length,
            ((adj.getD p []).filter (· ∈ ts))[s] = u ∧ 0 < vals.getD (eStart + s) 0
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1],
    hyi.frame⟩

open Classical in
/-- Helper: updates the `find?` invariant across one row `ps[i]` in `scanMidOuterLoop_spec`. -/
private theorem scanMidOuter_step_match {adj : List (List ℕ)} {ps ts : List ℕ} {vals : List ℤ}
    {fr₂ i : ℕ} {mem₀ mem₂ : ℕ → ℕ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hvals_len : vals.length = (matchingFlowInstance adj ps ts).m) (hi : i < ps.length)
    (hmid_le : midEdgeCount adj (ps.take i) ts + ((adj.getD ps[i] []).filter (· ∈ ts)).length ≤
      midEdgeCount adj ps ts)
    (hMatch : ∀ u < adj.length, mem₀ (fr₂ + u) =
      match (ps.take i).find? (fun p =>
          0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
      | some p => p + 1
      | none => 0)
    (h2Match : ∀ u < adj.length, mem₂ (fr₂ + u) =
      if mem₀ (fr₂ + u) ≠ 0 then mem₀ (fr₂ + u)
      else if ∃ s, ∃ hs : s < ((adj.getD ps[i] []).filter (· ∈ ts)).length,
          ((adj.getD ps[i] []).filter (· ∈ ts))[s] = u ∧
            0 < vals.getD (ps.length + midEdgeCount adj (ps.take i) ts + s) 0
        then ps[i] + 1 else 0) :
    ∀ u < adj.length, mem₂ (fr₂ + u) =
      match (ps.take (i + 1)).find? (fun p =>
          0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
      | some p => p + 1
      | none => 0 := by
  have hm_eq := matchingFlowInstance_m adj ps ts
  intro u hu
  rw [h2Match u hu, hMatch u hu, find?_take_succ ps _ hi]
  cases hprev : (ps.take i).find? (fun p =>
      0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
  | some q => exact ite_eq_left (Nat.succ_ne_zero q)
  | none =>
    rw [ite_eq_right (show ¬((match (none : Option ℕ) with | some p => p + 1 | none => 0) ≠ 0) by
      simp only [ne_eq, not_true_eq_false, not_false_eq_true])]
    have hiff := pos_edgeFlowOn_dropLast_iff hps hps_lt hvals_len hi hu
    have hiff_getD : (∃ s, ∃ hs : s < ((adj.getD ps[i] []).filter (· ∈ ts)).length,
        ((adj.getD ps[i] []).filter (· ∈ ts))[s] = u ∧
          0 < vals.getD (ps.length + midEdgeCount adj (ps.take i) ts + s) 0) ↔
        0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals ps[i] u := by
      rw [hiff]
      constructor <;> rintro ⟨s, hs, hget, hv⟩
      · refine ⟨s, hs, hget, ?_⟩
        have hlt_v : ps.length + midEdgeCount adj (ps.take i) ts + s < vals.length := by omega
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_v, Option.getD_some] at hv
      · refine ⟨s, hs, hget, ?_⟩
        have hlt_v : ps.length + midEdgeCount adj (ps.take i) ts + s < vals.length := by omega
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_v, Option.getD_some]
    by_cases hp : 0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals ps[i] u
    · rw [ite_eq_left (hiff_getD.mpr hp), decide_eq_true hp]; rfl
    · rw [ite_eq_right (mt hiff_getD.mp hp), decide_eq_false hp]; rfl

/-- Helper: prologue of one outer iteration loading `ps[i]` and its CSR range. -/
private theorem scanMidOuter_step_pre {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ i : ℕ} {d : Data 24}
    (hi : i < ps.length) (hp_lt : ps[i] < adj.length)
    (hoff_b : offPtr + adj.length + 1 ≤ fr₂) (hps_b : psPtr + ps.length ≤ fr₂)
    (hfit : fr₂ + adj.length < 2 ^ w)
    (hb : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ d)
    (hIdx : d.regs dIdx = i)
    (hcsr : Weighted.HoldsCSR d.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps d.mem) :
    ∃ d₁, ExecWithin w
        ram[dA ← dPsPtr + dIdx; dA ← *dA; dB ← dOff + dA; dInner ← *dB; dB ← dB + dOne; dEnd ← *dB]
        d d₁ 6 ∧
      DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ d₁ ∧
      d₁.regs dA = ps[i] ∧ d₁.regs dInner = Weighted.csrOffset adj ps[i] ∧
      d₁.regs dEnd = Weighted.csrOffset adj (ps[i] + 1) ∧
      d₁.regs dIdx = i ∧ d₁.regs dEIdx = d.regs dEIdx ∧ d₁.mem = d.mem := by
  have hf1 : Fits w (psPtr + i) := fits_iff.mpr (by omega)
  have hf2 : Fits w (offPtr + ps[i]) := fits_iff.mpr (by omega)
  have hf3 : Fits w (offPtr + ps[i] + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hb.regs_in.dPsPtr_eq, hb.regs_in.dOff_eq, hb.dOne_eq, hIdx, hps_mem.get i hi,
    hcsr.off ps[i] (by omega),
    (by simpa only [← Nat.add_assoc] using hcsr.off (ps[i] + 1) (by omega)), hf1, hf2, hf3]
  exact ⟨hb.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hIdx], by wram_simp, by wram_simp⟩

/-- Helper: one outer iteration of `scanMidOuterLoop_spec`. -/
private theorem scanMidOuterLoop_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ i : ℕ} {vals : List ℤ} {d : Data 24}
    (hi : i < ps.length) (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hvals_len : vals.length = (matchingFlowInstance adj ps ts).m)
    (hbelow : offPtr + adj.length + 1 ≤ fr₂ ∧ edgePtr + edgeCount adj ≤ fr₂ ∧
      psPtr + ps.length ≤ fr₂ ∧ inTsPtr + adj.length ≤ fr₂ ∧ valsPtr + vals.length ≤ fr₂)
    (hfit : fr₂ + adj.length < 2 ^ w)
    (hb : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ d)
    (hIdx : d.regs dIdx = i)
    (hEIdx : d.regs dEIdx = ps.length + midEdgeCount adj (ps.take i) ts)
    (hMatch : ∀ u < adj.length, d.mem (fr₂ + u) =
      match (ps.take i).find? (fun p =>
          0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
      | some p => p + 1 | none => 0)
    (hcsr : Weighted.HoldsCSR d.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps d.mem)
    (hinTs : ∀ u < adj.length, d.mem (inTsPtr + u) = if u ∈ ts then 1 else 0)
    (hvals_mem : ∀ j (hj : j < vals.length), d.mem (valsPtr + j) = vals[j].toNat) :
    ∃ d₃, ExecWithin w
        (.seq ram[dA ← dPsPtr + dIdx; dA ← *dA; dB ← dOff + dA;
                  dInner ← *dB; dB ← dB + dOne; dEnd ← *dB]
          (.seq scanMidInnerCode (.op (.bin .add dIdx dIdx dOne))))
        d d₃ (22 * (adj.getD ps[i] []).length + 9) ∧
      DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ d₃ ∧
      d₃.regs dIdx = i + 1 ∧
      d₃.regs dEIdx = ps.length + midEdgeCount adj (ps.take (i + 1)) ts ∧
      (∀ u < adj.length, d₃.mem (fr₂ + u) =
        match (ps.take (i + 1)).find? (fun p =>
            0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
        | some p => p + 1 | none => 0) ∧
      (∀ a, a < fr₂ ∨ fr₂ + adj.length ≤ a → d₃.mem a = d.mem a) := by
  obtain ⟨hoff_b, hedge_b, hps_b, hinTs_b, hvals_b⟩ := hbelow
  have hp_lt : ps[i] < adj.length := hps_lt ps[i] (List.getElem_mem hi)
  obtain ⟨d₁, h1, h1b, h1A, h1In, h1End, h1Idx, h1EIdx, h1Mem⟩ :=
    scanMidOuter_step_pre hi hp_lt hoff_b hps_b hfit hb hIdx hcsr hps_mem
  have hm_eq := matchingFlowInstance_m adj ps ts
  have hmid_succ : midEdgeCount adj (ps.take (i + 1)) ts =
      midEdgeCount adj (ps.take i) ts + ((adj.getD ps[i] []).filter (· ∈ ts)).length := by
    unfold midEdgeCount
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hmid_le : midEdgeCount adj (ps.take (i + 1)) ts ≤ midEdgeCount adj ps ts := by
    unfold midEdgeCount
    conv_rhs => rw [← List.take_append_drop (i + 1) ps, List.map_append, List.sum_append]
    omega
  obtain ⟨d₂, h2, h2b, h2Idx, h2EIdx, h2Match, h2Frame⟩ := scanMidInnerCode_spec (w := w) hp_lt
    (by omega) h1b h1A h1In h1End (h1EIdx.trans hEIdx)
    (h1Mem ▸ hcsr) (h1Mem ▸ hinTs) (h1Mem ▸ hvals_mem) hadj_lt ⟨hedge_b, hinTs_b, hvals_b⟩ hfit
  have h2Idx' : d₂.regs dIdx = i := h2Idx.trans h1Idx
  let d₃ := d₂.set dIdx (i + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add dIdx dIdx dOne)) d₂ d₃ 1 := by
    have hfi : Fits w (i + 1) := fits_iff.mpr (by omega)
    simpa only [d₃, BinOp.eval, h2Idx', h2b.dOne_eq] using
      ExecWithin.bin (w := w) (f := .add) (d := dIdx) (i := dIdx) (j := dOne) (x := d₂)
        (by simpa only [BinOp.eval, h2Idx', h2b.dOne_eq] using hfi)
  have h3b := h2b.of_regs (d' := d₃) fun r hr => by
    have hne : r ≠ dIdx := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
    simp only [d₃, Data.set_regs, Function.update_of_ne hne]
  exact ⟨d₃, (h1.seq (h2.seq h3)).mono (by omega), h3b,
    by simp only [d₃, Data.set_regs, Function.update_self],
    by simp only [d₃, Data.set_regs, Function.update_of_ne (by decide : dEIdx ≠ dIdx),
        h2EIdx, hmid_succ]; omega,
    scanMidOuter_step_match hps hps_lt hvals_len hi (by omega) hMatch
      (fun u hu => by
        have hm := h2Match u hu; rw [h1Mem] at hm; dsimp only [d₃, Data.set]; convert hm),
    fun a ha => (h2Frame a ha).trans (h1Mem ▸ rfl)⟩

/-- Inductive specification of the outer scan loop of `scanMidOuterCode`. -/
theorem scanMidOuterLoop_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr fr₂ : ℕ} {vals : List ℤ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hvals_len : vals.length = (matchingFlowInstance adj ps ts).m)
    (hbelow : offPtr + adj.length + 1 ≤ fr₂ ∧ edgePtr + edgeCount adj ≤ fr₂ ∧
      psPtr + ps.length ≤ fr₂ ∧ inTsPtr + adj.length ≤ fr₂ ∧ valsPtr + vals.length ≤ fr₂)
    (hfit : fr₂ + adj.length < 2 ^ w) :
    ∀ k i (d : Data 24), i + k = ps.length →
      DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ d →
      d.regs dIdx = i →
      d.regs dEIdx = ps.length + midEdgeCount adj (ps.take i) ts →
      (∀ u < adj.length, d.mem (fr₂ + u) =
        match (ps.take i).find? (fun p =>
            0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
        | some p => p + 1
        | none => 0) →
      Weighted.HoldsCSR d.mem offPtr edgePtr adj →
      Block.HoldsList psPtr ps d.mem →
      (∀ u < adj.length, d.mem (inTsPtr + u) = if u ∈ ts then 1 else 0) →
      (∀ j (hj : j < vals.length), d.mem (valsPtr + j) = vals[j].toNat) →
      ∃ y, ExecWithin w
          (.loop (.lt dIdx dPsLen)
            (.seq ram[
                dA ← dPsPtr + dIdx; dA ← *dA; dB ← dOff + dA;
                dInner ← *dB; dB ← dB + dOne; dEnd ← *dB
              ]
              (.seq scanMidInnerCode (.op (.bin .add dIdx dIdx dOne)))))
          d y (11 * k + 22 * (psDegSum adj ps - psDegSum adj (ps.take i)) + 2) ∧
        DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr vals.length fr₂ y ∧
        (∀ u < adj.length, y.mem (fr₂ + u) =
          match ps.find? (fun p =>
              0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p u) with
          | some p => p + 1
          | none => 0) ∧
        (∀ a, a < fr₂ ∨ fr₂ + adj.length ≤ a → y.mem a = d.mem a) := by
  obtain ⟨hoff_b, hedge_b, hps_b, hinTs_b, hvals_b⟩ := hbelow
  intro k
  induction k with
  | zero =>
    intro i d hik hb hIdx _ hMatch _ _ _ _
    have hi : i = ps.length := by omega
    subst hi; rw [List.take_length] at hMatch
    have hnc : ¬(Cond.lt dIdx dPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hb.regs_in.dPsLen_eq, not_lt, le_refl]
    exact ⟨d, (ExecWithin.loop_exit hnc).mono (by omega), hb, hMatch, fun _ _ => rfl⟩
  | succ k ih =>
    intro i d hik hb hIdx hEIdx hMatch hcsr hps_mem hinTs hvals_mem
    have hi : i < ps.length := by omega
    have hc : (Cond.lt dIdx dPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hb.regs_in.dPsLen_eq]; omega
    have hdeg_succ : psDegSum adj (ps.take (i + 1)) =
        psDegSum adj (ps.take i) + (adj.getD ps[i] []).length := by
      unfold psDegSum
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have hdeg_le : psDegSum adj (ps.take (i + 1)) ≤ psDegSum adj ps := by
      unfold psDegSum
      conv_rhs => rw [← List.take_append_drop (i + 1) ps, List.map_append, List.sum_append]
      omega
    obtain ⟨d₃, h123, h3b, h3Idx, h3EIdx, h3Match, h3Frame⟩ := scanMidOuterLoop_step hi hps hps_lt
      hadj_lt hvals_len ⟨hoff_b, hedge_b, hps_b, hinTs_b, hvals_b⟩ hfit
      hb hIdx hEIdx hMatch hcsr hps_mem hinTs hvals_mem
    obtain ⟨y, hy, hyb, hyMatch, hyFrame⟩ := ih (i + 1) d₃ (by omega) h3b h3Idx h3EIdx h3Match
      (hcsr.frame (fun u hu => h3Frame _ (Or.inl (by omega)))
        (fun p hp => h3Frame _ (Or.inl (by rw [numEdges_eq_edgeCount] at hp; omega))))
      (hps_mem.frame fun p _ hp => h3Frame p (Or.inl (by omega)))
      (fun u hu => (h3Frame _ (Or.inl (by omega))).trans (hinTs u hu))
      (fun j hj => (h3Frame _ (Or.inl (by omega))).trans (hvals_mem j hj))
    exact ⟨y, (ExecWithin.loop_iter hc h123 hy).mono (by omega), hyb, hyMatch,
      fun a ha => (hyFrame a ha).trans (h3Frame a ha)⟩

/-- Loop invariant for `buildMatchLoopCode`. -/
private structure BuildMatchInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ : ℕ)
    (mem₀ : ℕ → ℕ) (d : Data 24) : Prop where
  base : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ d
  outPtr_eq : d.regs dOutPtr = fr₂ + adj.length
  idx_le : d.regs dIdx ≤ ts.length
  found_one : d.regs dFound = 1 →
    d.regs dEIdx = fr₂ + adj.length + 2 * d.regs dIdx ∧
    (∀ t ∈ ts.take (d.regs dIdx), mem₀ (fr₂ + t) ≠ 0) ∧
    HoldsMatching d.mem (fr₂ + adj.length)
      ((ts.take (d.regs dIdx)).map fun t => (mem₀ (fr₂ + t) - 1, t))
  found_zero : d.regs dFound = 0 →
    d.regs dIdx = ts.length ∧ ∃ t ∈ ts, mem₀ (fr₂ + t) = 0
  found_zero_or_one : d.regs dFound = 0 ∨ d.regs dFound = 1
  eIdx_ge : fr₂ + adj.length ≤ d.regs dEIdx
  eIdx_le : d.regs dEIdx ≤ fr₂ + adj.length + 2 * ts.length
  frame_below : ∀ a < fr₂ + adj.length, d.mem a = mem₀ a
  zero_above : ∀ a, d.regs dEIdx ≤ a → d.mem a = 0

/-- Helper: `mem₀ (fr₂ + t) ≠ 0` branch of `buildMatchLoop_step` (append pair `(p, t)`). -/
private theorem buildMatchLoop_step_pos {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ i : ℕ}
    {mem₀ : ℕ → ℕ} {d : Data 24} (hi : i < ts.length) (hi_eq : d.regs dIdx = i)
    (hdFound1 : d.regs dFound = 1) (ht_lt : ts[i] < adj.length)
    (ht_mem : d.mem (tsPtr + i) = ts[i]) (hm_eq : d.mem (fr₂ + ts[i]) = mem₀ (fr₂ + ts[i]))
    (hm0 : mem₀ (fr₂ + ts[i]) ≠ 0) (hmatch_le : mem₀ (fr₂ + ts[i]) ≤ adj.length)
    (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w)
    (hd : BuildMatchInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂
      mem₀ d)
    (hf_ta : Fits w (tsPtr + i)) (hf_fa : Fits w (fr₂ + ts[i])) :
    ∃ z, ExecWithin w
        ram[
          dA ← dTsPtr + dIdx; dA ← *dA; dB ← dFr + dA; dB ← *dB;
          if dB = dZero then [ dFound ← #0; dIdx ← dTsLen ]
          else [
            dB ← dB - dOne; *dEIdx ← dB; dEIdx ← dEIdx + dOne;
            *dEIdx ← dA; dEIdx ← dEIdx + dOne; dIdx ← dIdx + dOne
          ]
        ] d z 13 ∧
      BuildMatchInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂
        mem₀ z ∧
      ts.length - z.regs dIdx < ts.length - d.regs dIdx := by
  set outP := fr₂ + adj.length; set t := ts[i]
  obtain ⟨hdEIdx, hpre_nz, hdHold⟩ := hd.found_one hdFound1
  rw [hi_eq] at hdEIdx hpre_nz hdHold
  have hf_sub : Fits w (mem₀ (fr₂ + t) - 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hd.base.regs_in.dTsPtr_eq, hd.base.dFr_eq, hd.base.dZero_eq, hd.base.dOne_eq,
    hi_eq, hdEIdx, ht_mem, hm_eq, hm0, hf_ta, hf_fa,
    (fits_iff.mpr (by omega) : Fits w (outP + 2 * i + 1)),
    (fits_iff.mpr (by omega) : Fits w (outP + 2 * i + 1 + 1)),
    (fits_iff.mpr (by omega) : Fits w (i + 1)), hf_sub]
  refine ⟨⟨hd.base.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp [hd.outPtr_eq], by wram_simp; omega, ?_,
    fun h => by wram_simp [hdFound1] at h, Or.inr (by wram_simp [hdFound1]),
    by wram_simp; omega, by wram_simp; omega,
    fun a ha => by
      simp only [Data.set, Data.write]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hd.frame_below a ha,
    fun a ha => by
      wram_simp at ha; simp only [Data.set, Data.write]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hd.zero_above a (by omega)⟩, by wram_simp; omega⟩
  intro _; refine ⟨by wram_simp; omega, ?_, ?_⟩
  · intro u hu
    rw [show (Data.set _ _ _).regs dIdx = i + 1 by wram_simp,
      List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu' | rfl
    · exact hpre_nz u hu'
    · exact hm0
  · rw [show (Data.set _ _ _).regs dIdx = i + 1 by wram_simp,
      List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]
    have hlen_m : ((ts.take i).map fun u => (mem₀ (fr₂ + u) - 1, u)).length = i := by
      rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]
    refine holdsMatching_append_singleton (hdHold.frame fun a ha1 ha2 => by
        rw [hlen_m] at ha2; simp only [Data.set, Data.write]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) ?_ ?_
    · rw [hlen_m]; simp only [Data.set, Data.write]
      rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [hlen_m]; simp only [Data.set, Data.write]; rw [Function.update_self]

/-- Helper: one iteration of the `buildMatchLoopCode` loop body. -/
private theorem buildMatchLoop_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ : ℕ}
    {mem₀ : ℕ → ℕ} (hts_mem : Block.HoldsList tsPtr ts mem₀)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hts_fr : tsPtr + ts.length ≤ fr₂)
    (hmatch_le : ∀ t ∈ ts, mem₀ (fr₂ + t) ≤ adj.length)
    (hfr_pos : 1 ≤ fr₂) (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) {d : Data 24}
    (hd : BuildMatchInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂
      mem₀ d)
    (hc : (Cond.lt dIdx dTsLen).Holds d) :
    ∃ z, ExecWithin w
        ram[
          dA ← dTsPtr + dIdx; dA ← *dA; dB ← dFr + dA; dB ← *dB;
          if dB = dZero then [ dFound ← #0; dIdx ← dTsLen ]
          else [
            dB ← dB - dOne; *dEIdx ← dB; dEIdx ← dEIdx + dOne;
            *dEIdx ← dA; dEIdx ← dEIdx + dOne; dIdx ← dIdx + dOne
          ]
        ] d z 13 ∧
      BuildMatchInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂
        mem₀ z ∧
      ts.length - z.regs dIdx < ts.length - d.regs dIdx := by
  have hi : d.regs dIdx < ts.length := by
    simpa only [Cond.holds_lt, hd.base.regs_in.dTsLen_eq] using hc
  set i := d.regs dIdx with hi_eq
  have hdFound1 : d.regs dFound = 1 := by
    rcases hd.found_zero_or_one with h0' | h1'
    · exfalso; have := (hd.found_zero h0').left; omega
    · exact h1'
  set t := ts[i]
  have ht_lt : t < adj.length := hts_lt t (List.getElem_mem hi)
  have ht_mem : d.mem (tsPtr + i) = t := by rw [hd.frame_below _ (by omega)]; exact hts_mem.get i hi
  have hm_eq : d.mem (fr₂ + t) = mem₀ (fr₂ + t) := hd.frame_below _ (by omega)
  have hf_ta : Fits w (tsPtr + i) := fits_iff.mpr (by omega)
  have hf_fa : Fits w (fr₂ + t) := fits_iff.mpr (by omega)
  by_cases hm0 : mem₀ (fr₂ + t) = 0
  · refine WP.exists_execWithin ?_
    wram_exec [hd.base.regs_in.dTsPtr_eq, hd.base.regs_in.dTsLen_eq, hd.base.dFr_eq,
      hd.base.dZero_eq, hi_eq.symm, ht_mem, hm_eq, hm0, hf_ta, hf_fa,
      (fits_iff.mpr (by omega) : Fits w 0)]
    exact ⟨⟨hd.base.of_regs (fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> wram_simp),
      by wram_simp [hd.outPtr_eq], by wram_simp; exact le_refl _, fun h => by wram_simp at h,
      fun _ => ⟨by wram_simp, t, List.getElem_mem hi, hm0⟩, Or.inl (by wram_simp),
      by wram_simp; have := hd.eIdx_ge; omega, by wram_simp; have := hd.eIdx_le; omega,
      fun a ha => by wram_simp; exact hd.frame_below a ha,
      fun a ha => by wram_simp at ha ⊢; exact hd.zero_above a ha⟩, by wram_simp; omega⟩
  · exact buildMatchLoop_step_pos hi hi_eq.symm hdFound1 ht_lt ht_mem hm_eq hm0
      (hmatch_le t (List.getElem_mem hi)) hfit hd hf_ta hf_fa

/-- Helper: initialization prefix of `buildMatchLoopCode`. -/
private theorem buildMatchLoop_init {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ : ℕ} {x : Data 24}
    (hb : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ x)
    (hzero : ∀ a, fr₂ + adj.length ≤ a → x.mem a = 0)
    (hfr_pos : 1 ≤ fr₂) (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ d₀, ExecWithin w ram[dOutPtr ← dFr + dN; dFound ← #1; dIdx ← #0; dEIdx ← dOutPtr] x d₀ 4 ∧
      BuildMatchInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂
        x.mem d₀ ∧ d₀.regs dIdx = 0 := by
  set outP := fr₂ + adj.length
  refine WP.exists_execWithin ?_
  wram_exec [hb.dFr_eq, hb.regs_in.dN_eq, (fits_iff.mpr (by omega) : Fits w 0),
    (fits_iff.mpr (by omega) : Fits w 1), (fits_iff.mpr (by omega) : Fits w outP)]
  exact ⟨⟨hb.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp [outP], by wram_simp; omega,
    fun _ => ⟨by wram_simp,
      fun _ h => by wram_simp [List.take_zero] at h; exact absurd h List.not_mem_nil,
      by wram_simp [List.take_zero]; exact holdsMatching_nil _ _⟩,
    fun h => by wram_simp at h, Or.inr (by wram_simp), by wram_simp; omega, by wram_simp; omega,
    fun _ _ => by wram_simp, fun a ha => by wram_simp at ha ⊢; exact hzero a ha⟩, by wram_simp⟩

/-- Specification of `buildMatchLoopCode`: extracts `[(matchOf[t] - 1, t)]` for `t ∈ ts` at
`fr₂ + n`, or sets `dFound = 0` if some `t ∈ ts` has `matchOf[t] = 0`. -/
theorem buildMatchLoopCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ : ℕ} {x : Data 24}
    (hb : DecBase adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ x)
    (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hts_fr : tsPtr + ts.length ≤ fr₂)
    (hmatch_le : ∀ t ∈ ts, x.mem (fr₂ + t) ≤ adj.length)
    (hzero : ∀ a, fr₂ + adj.length ≤ a → x.mem a = 0)
    (hfr_pos : 1 ≤ fr₂)
    (hfit : fr₂ + adj.length + 2 * ts.length < 2 ^ w) :
    ∃ y, ExecWithin w buildMatchLoopCode x y (15 * ts.length + 8) ∧
      DecodeRegsIn adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr y ∧
      y.regs dOutPtr = fr₂ + adj.length ∧
      fr₂ + adj.length ≤ y.regs dFr ∧ y.regs dFr ≤ fr₂ + adj.length + 2 * ts.length ∧
      ((∀ t ∈ ts, x.mem (fr₂ + t) ≠ 0) →
        y.regs dFound = 1 ∧ y.regs dFr = fr₂ + adj.length + 2 * ts.length ∧
          HoldsMatching y.mem (fr₂ + adj.length) (ts.map fun t => (x.mem (fr₂ + t) - 1, t))) ∧
      ((∃ t ∈ ts, x.mem (fr₂ + t) = 0) → y.regs dFound = 0) ∧
      (∀ a < fr₂ + adj.length, y.mem a = x.mem a) ∧
      (∀ a, y.regs dFr ≤ a → y.mem a = 0) := by
  set outP := fr₂ + adj.length
  obtain ⟨d₀, h0, hinit, h0Idx⟩ := buildMatchLoop_init hb hzero hfr_pos hfit
  obtain ⟨y₁, hy1, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 13)
    (BuildMatchInv adj ps ts offPtr edgePtr psPtr tsPtr inTsPtr outAddr valsPtr valsLen fr₂ x.mem)
    (fun d => ts.length - d.regs dIdx)
    (fun _ hd hc => buildMatchLoop_step hts_mem hts_lt hts_fr hmatch_le hfr_pos hfit hd hc) hinit
  have hge : ts.length ≤ y₁.regs dIdx := by
    simpa only [Cond.holds_lt, hyi.base.regs_in.dTsLen_eq, not_lt] using hnc
  have heq : y₁.regs dIdx = ts.length := by have := hyi.idx_le; omega
  let y := y₁.set dFr (y₁.regs dEIdx)
  have htail : ExecWithin (B := .standard) w (.op (.copy dFr dEIdx)) y₁ y 1 := ExecWithin.copy
  have hne : ∀ r, r ≠ dFr → y.regs r = y₁.regs r := fun r hr => by
    simp only [y, Data.set_regs, Function.update_of_ne hr]
  refine ⟨y, (h0.seq (hy1.seq htail)).mono (by rw [h0Idx]; omega),
    ⟨(hne dN (by decide)).trans hyi.base.regs_in.dN_eq,
     (hne dOff (by decide)).trans hyi.base.regs_in.dOff_eq,
     (hne dEdge (by decide)).trans hyi.base.regs_in.dEdge_eq,
     (hne dPsPtr (by decide)).trans hyi.base.regs_in.dPsPtr_eq,
     (hne dPsLen (by decide)).trans hyi.base.regs_in.dPsLen_eq,
     (hne dTsPtr (by decide)).trans hyi.base.regs_in.dTsPtr_eq,
     (hne dTsLen (by decide)).trans hyi.base.regs_in.dTsLen_eq,
     (hne dInTs (by decide)).trans hyi.base.regs_in.dInTs_eq,
     (hne dOutAddr (by decide)).trans hyi.base.regs_in.dOutAddr_eq,
     (hne dEll (by decide)).trans hyi.base.regs_in.dEll_eq⟩,
    (hne dOutPtr (by decide)).trans hyi.outPtr_eq,
    by simp only [y, Data.set_regs, Function.update_self]; exact hyi.eIdx_ge,
    by simp only [y, Data.set_regs, Function.update_self]; exact hyi.eIdx_le, ?_, ?_,
    fun a ha => hyi.frame_below a ha,
    fun a ha => by
      simp only [y, Data.set_regs, Function.update_self] at ha; exact hyi.zero_above a ha⟩
  · intro hall
    have hf1 : y₁.regs dFound = 1 := by
      rcases hyi.found_zero_or_one with h0' | h1'
      · obtain ⟨_, t, ht, ht0⟩ := hyi.found_zero h0'; exact absurd ht0 (hall t ht)
      · exact h1'
    obtain ⟨hE, _, hH⟩ := hyi.found_one hf1; rw [heq, List.take_length] at hH; rw [heq] at hE
    exact ⟨(hne dFound (by decide)).trans hf1,
      by simp only [y, outP, Data.set_regs, Function.update_self, hE], hH⟩
  · rintro ⟨t, ht, ht0⟩
    have hf0 : y₁.regs dFound = 0 := by
      rcases hyi.found_zero_or_one with h0' | h1'
      · exact h0'
      · obtain ⟨_, hnz, _⟩ := hyi.found_one h1'
        rw [heq, List.take_length] at hnz; exact absurd ht0 (hnz t ht)
    exact (hne dFound (by decide)).trans hf0


end Papers.arxiv_2608_30945.RAM.Matching
