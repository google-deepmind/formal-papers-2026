/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.RAM.Ops.DeleteVertices
public import Papers.arxiv_2608_30945.RAM.Ops.Compaction

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# State update for `RoundAndRemove` (Algorithm 5)

This file implements the state update of `Algorithm.GLWState.roundAndRemoveWith` on the word RAM:

* `roundAndRemoveState`: the pure state produced by `roundAndRemoveWith` given the Hall-deficient
  set `D`, its first terminal `t_D`, the pre-terminal list `pts = PT(G, D)`, and the saturating
  matching `M` from `pts` to `D \ {t_D}`.
* `roundAndRemoveUpdateCode`: updates a held state at `rSt` to `roundAndRemoveState S D tD pts M`
  in `42 * n + 12 * m + 14 * |D| + 14 * |pts| + 11 * |M| + 81` instructions without advancing the
  frontier `fr`, using `[fr, fr + n)` as a temporary flag array restored to `0` afterwards.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure state update of `roundAndRemoveWith` -/

/-- The state produced by `Algorithm.GLWState.roundAndRemoveWith` once the Hall-deficient set `D`,
its first terminal `tD`, its pre-terminals `pts`, and the matching `M` are known. -/
@[expose] def roundAndRemoveState (S : Algorithm.GLWState) (D : List ℕ) (tD : ℕ)
    (pts : List ℕ) (M : List (ℕ × ℕ)) : Algorithm.GLWState :=
  let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
  { S with
    adj := Algorithm.deleteVertices S.adj (D ++ pts)
    alive := S.alive.filter (· ∉ D ++ pts)
    terminals := kept.map (·.1)
    capacities := kept.map (·.2)
    part := M.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2) (S.part.set tD tD) }

/-- `roundAndRemoveWith` returns `some (roundAndRemoveState S D tD pts M)` when the matching oracle
returns `some M`. -/
theorem roundAndRemoveWith_eq {S : Algorithm.GLWState} {matchOracle : Algorithm.MatchingOracle}
    {M : List (ℕ × ℕ)}
    (hM : matchOracle S.adj
      (S.nonterminals.filter fun p =>
        (S.adj.getD p []).any (· ∈ S.hallDeficientSetWith matchOracle))
      ((S.hallDeficientSetWith matchOracle).erase
        ((S.hallDeficientSetWith matchOracle).headD 0)) = some M) :
    S.roundAndRemoveWith matchOracle =
      some (roundAndRemoveState S (S.hallDeficientSetWith matchOracle)
        ((S.hallDeficientSetWith matchOracle).headD 0)
        (S.nonterminals.filter fun p =>
          (S.adj.getD p []).any (· ∈ S.hallDeficientSetWith matchOracle)) M) := by
  unfold Algorithm.GLWState.roundAndRemoveWith
  dsimp only [bind, Option.bind]
  rw [hM]
  rfl

/-! ## Registers and subroutine embeddings -/

namespace RoundAndRemoveReg
/-- State header address `st`. -/
abbrev rSt : Fin 23 := ⟨0, by decide⟩
/-- Allocation frontier `fr` (used as temporary `n`-word flag array `[fr, fr + n)`). -/
abbrev rFr : Fin 23 := ⟨1, by decide⟩
/-- Base address of `D`. -/
abbrev rDPtr : Fin 23 := ⟨2, by decide⟩
/-- Length of `D`. -/
abbrev rDLen : Fin 23 := ⟨3, by decide⟩
/-- Singleton terminal `t_D`. -/
abbrev rTD : Fin 23 := ⟨4, by decide⟩
/-- Base address of `pts`. -/
abbrev rPtsPtr : Fin 23 := ⟨5, by decide⟩
/-- Length of `pts`. -/
abbrev rPtsLen : Fin 23 := ⟨6, by decide⟩
/-- Base address of `M.map Prod.fst`. -/
abbrev rMFst : Fin 23 := ⟨7, by decide⟩
/-- Base address of `M.map Prod.snd`. -/
abbrev rMSnd : Fin 23 := ⟨8, by decide⟩
/-- Length of `M`. -/
abbrev rMLen : Fin 23 := ⟨9, by decide⟩
/-- Scratch flag value (`1` or `0`). -/
abbrev rVal : Fin 23 := ⟨10, by decide⟩
end RoundAndRemoveReg

section RoundAndRemoveUpdate
open RoundAndRemoveReg

/-- Embedding of `setFlagsCode` (`Fin 7`) for marking/clearing `D` at `[rFr, rFr + n)`. -/
@[expose] def fRRSetD : Fin 7 → Fin 23
  | ⟨0, _⟩ => rFr
  | ⟨1, _⟩ => rDPtr
  | ⟨2, _⟩ => rDLen
  | ⟨3, _⟩ => rVal
  | ⟨4, _⟩ => ⟨11, by decide⟩
  | ⟨5, _⟩ => ⟨12, by decide⟩
  | ⟨6, _⟩ => ⟨13, by decide⟩

/-- `fRRSetD` is injective. -/
theorem fRRSetD_inj : Function.Injective fRRSetD := by decide +kernel

/-- Embedding of `setFlagsCode` (`Fin 7`) for marking/clearing `pts` at `[rFr, rFr + n)`. -/
@[expose] def fRRSetPts : Fin 7 → Fin 23
  | ⟨0, _⟩ => rFr
  | ⟨1, _⟩ => rPtsPtr
  | ⟨2, _⟩ => rPtsLen
  | ⟨3, _⟩ => rVal
  | ⟨4, _⟩ => ⟨11, by decide⟩
  | ⟨5, _⟩ => ⟨12, by decide⟩
  | ⟨6, _⟩ => ⟨13, by decide⟩

/-- `fRRSetPts` is injective. -/
theorem fRRSetPts_inj : Function.Injective fRRSetPts := by decide +kernel

/-- Embedding of `compactTermsCode` (`Fin 13`) into `roundAndRemoveUpdateCode` (`Fin 23`). -/
@[expose] def fRRCompactTerms : Fin 13 → Fin 23
  | ⟨0, _⟩ => rSt
  | ⟨1, _⟩ => rFr
  | ⟨j + 2, hj⟩ => ⟨j + 11, by omega⟩

/-- `fRRCompactTerms` is injective. -/
theorem fRRCompactTerms_inj : Function.Injective fRRCompactTerms := by decide +kernel

/-- Embedding of `compactAliveCode` (`Fin 12`) into `roundAndRemoveUpdateCode` (`Fin 23`). -/
@[expose] def fRRCompactAlive : Fin 12 → Fin 23
  | ⟨0, _⟩ => rSt
  | ⟨1, _⟩ => rFr
  | ⟨j + 2, hj⟩ => ⟨j + 11, by omega⟩

/-- `fRRCompactAlive` is injective. -/
theorem fRRCompactAlive_inj : Function.Injective fRRCompactAlive := by decide +kernel

/-- Embedding of `deleteVerticesCSRCode` (`Fin 14`) into `roundAndRemoveUpdateCode` (`Fin 23`). -/
@[expose] def fRRDelCSR : Fin 14 → Fin 23
  | ⟨0, _⟩ => rSt
  | ⟨1, _⟩ => rFr
  | ⟨j + 2, hj⟩ => ⟨j + 11, by omega⟩

/-- `fRRDelCSR` is injective. -/
theorem fRRDelCSR_inj : Function.Injective fRRDelCSR := by decide +kernel

/-- Embedding of `updatePartCode` (`Fin 12`) into `roundAndRemoveUpdateCode` (`Fin 23`). -/
@[expose] def fRRUpdatePart : Fin 12 → Fin 23
  | ⟨0, _⟩ => rSt
  | ⟨1, _⟩ => rTD
  | ⟨2, _⟩ => rMFst
  | ⟨3, _⟩ => rMSnd
  | ⟨4, _⟩ => rMLen
  | ⟨j + 5, hj⟩ => ⟨j + 11, by omega⟩

/-- `fRRUpdatePart` is injective. -/
theorem fRRUpdatePart_inj : Function.Injective fRRUpdatePart := by decide +kernel

private theorem fRRSetD_ne (r : Fin 23) (hr : r.1 ∈ ([0, 4, 5, 6, 7, 8, 9] : List ℕ)) (j : Fin 7) :
    fRRSetD j ≠ r := by revert r hr j; decide +kernel

private theorem fRRSetPts_ne (r : Fin 23)
    (hr : r.1 ∈ ([0, 2, 3, 4, 7, 8, 9] : List ℕ)) (j : Fin 7) :
    fRRSetPts j ≠ r := by revert r hr j; decide +kernel

private theorem fRRCompactTerms_ne (r : Fin 23) (hr : 2 ≤ r.1 ∧ r.1 ≤ 10) (j : Fin 13) :
    fRRCompactTerms j ≠ r := by revert r hr j; decide +kernel

private theorem fRRCompactAlive_ne (r : Fin 23) (hr : 2 ≤ r.1 ∧ r.1 ≤ 9) (j : Fin 12) :
    fRRCompactAlive j ≠ r := by revert r hr j; decide +kernel

private theorem fRRDelCSR_ne (r : Fin 23) (hr : 2 ≤ r.1 ∧ r.1 ≤ 9) (j : Fin 14) :
    fRRDelCSR j ≠ r := by revert r hr j; decide +kernel

private theorem fRRUpdatePart_ne (r : Fin 23) (hr : r.1 ∈ ([1, 2, 3, 5, 6] : List ℕ)) (j : Fin 12) :
    fRRUpdatePart j ≠ r := by revert r hr j; decide +kernel

/-- Stage 1 of `roundAndRemoveUpdateCode`: mark `D` at `[rFr, rFr + n)` and compact `terminals`. -/
@[expose] def rrStage1Code : Code .standard 23 :=
  ram[
    rVal ← #1;
    ⟪setFlagsCode.rename fRRSetD⟫;
    ⟪compactTermsCode.rename fRRCompactTerms⟫
  ]

/-- Stage 2 of `roundAndRemoveUpdateCode`: mark `pts`, compact `alive`, and compact the CSR. -/
@[expose] def rrStage2Code : Code .standard 23 :=
  ram[
    ⟪setFlagsCode.rename fRRSetPts⟫;
    ⟪compactAliveCode.rename fRRCompactAlive⟫;
    ⟪deleteVerticesCSRCode.rename fRRDelCSR⟫
  ]

/-- Stage 3 of `roundAndRemoveUpdateCode`: update `part`, then clear `D` and `pts` flags. -/
@[expose] def rrStage3Code : Code .standard 23 :=
  ram[
    ⟪updatePartCode.rename fRRUpdatePart⟫;
    rVal ← #0;
    ⟪setFlagsCode.rename fRRSetD⟫;
    ⟪setFlagsCode.rename fRRSetPts⟫
  ]

/-- Updates a held state at `rSt` to `roundAndRemoveState S D tD pts M`, using `[rFr, rFr + n)`
as a temporary flag array and clearing it back to `0` afterwards. -/
@[expose] def roundAndRemoveUpdateCode : Code .standard 23 :=
  ram[
    ⟪rrStage1Code⟫;
    ⟪rrStage2Code⟫;
    ⟪rrStage3Code⟫
  ]

/-- `roundAndRemoveUpdateCode` is `rand`-free. -/
theorem isRandFree_roundAndRemoveUpdateCode : roundAndRemoveUpdateCode.IsRandFree := by
  decide +kernel

/-! ## Stage 1 specification -/

/-- Memory and register postcondition after `rrStage1Code`. -/
private structure RRStage1Post (mem0 : ℕ → ℕ) (st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ)
    (S : Algorithm.GLWState) (D pts : List ℕ) (M : List (ℕ × ℕ)) (d : Data 23) : Prop where
  rSt_eq : d.regs rSt = st
  rFr_eq : d.regs rFr = fr
  rDPtr_eq : d.regs rDPtr = dPtr
  rDLen_eq : d.regs rDLen = D.length
  rTD_eq : d.regs rTD = tD
  rPtsPtr_eq : d.regs rPtsPtr = ptsPtr
  rPtsLen_eq : d.regs rPtsLen = pts.length
  rMFst_eq : d.regs rMFst = mFst
  rMSnd_eq : d.regs rMSnd = mSnd
  rMLen_eq : d.regs rMLen = M.length
  rVal_eq : d.regs rVal = 1
  hdr_k_eq : d.mem (st + hdrK) = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length
  holds_terms : Block.HoldsList (termBase st S.adj.length)
    (((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst) d.mem
  holds_caps : ∀ j (hj : j < ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length),
    let c := (((S.terminals.zip S.capacities).filter (·.1 ∉ D))[j]'hj).2
    HoldsNum mem0 (d.mem (capPtrBase st S.adj.length + j)) ℓ c ∧
    NumOutsideState (d.mem (capPtrBase st S.adj.length + j)) (encodeNum ℓ c).length
      st (stateEnd st S.adj.length capE) fr
  is_term_eq : ∀ v < S.adj.length, d.mem (isTermBase st S.adj.length + v) =
    if v ∈ (((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst) then 1 else 0
  flag_d_eq : ∀ v < S.adj.length, d.mem (fr + v) = if v ∈ D then 1 else 0
  mem_preserved : ∀ a, a ≠ st + hdrK →
    ¬(termBase st S.adj.length ≤ a ∧ a < termBase st S.adj.length + S.terminals.length) →
    ¬(isTermBase st S.adj.length ≤ a ∧ a < isTermBase st S.adj.length + S.adj.length) →
    ¬(capPtrBase st S.adj.length ≤ a ∧ a < capPtrBase st S.adj.length + S.terminals.length) →
    ¬(fr ≤ a ∧ a < fr + S.adj.length) → d.mem a = mem0 a

/-- Helper: step 1a of `rrStage1Code`, setting `rVal := 1` and marking `D` at `[fr, fr + n)`. -/
private theorem rrStage1_markD {w st ℓ capE fr dPtr : ℕ} {S : Algorithm.GLWState} {D : List ℕ}
    {s : Data 23} (hS : HoldsState s.mem st ℓ capE fr S)
    (hD : Block.HoldsList dPtr D s.mem) (hD_lt : ∀ x ∈ D, x < S.adj.length)
    (hD_lt_fr : dPtr + D.length ≤ fr) (hfit : Fits w (fr + S.adj.length))
    (hrFr : s.regs rFr = fr) (hrDPtr : s.regs rDPtr = dPtr) (hrDLen : s.regs rDLen = D.length) :
    ∃ d1 d2, ExecWithin w (ram[ rVal ← #1 ] : Code .standard 23) s d1 1 ∧
      ExecWithin w (setFlagsCode.rename fRRSetD) d1 d2 (7 * D.length + 4) ∧
      (∀ v < S.adj.length, d2.mem (fr + v) = if v ∈ D then 1 else 0) ∧
      (∀ a, a < fr ∨ fr + S.adj.length ≤ a → d2.mem a = s.mem a) ∧
      d2.regs rFr = fr ∧ d2.regs rDPtr = dPtr ∧ d2.regs rDLen = D.length ∧ d2.regs rVal = 1 ∧
      (∀ r : Fin 23, r.1 ∈ ([0, 4, 5, 6, 7, 8, 9] : List ℕ) → d2.regs r = s.regs r) := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hf1 : Fits w 1 := hfit.of_le (by dsimp only [stateEnd] at hfr_st; omega)
  have hfitD : Fits w (dPtr + D.length) := hfit.of_le (by omega)
  let d1 : Data 23 := s.set rVal 1
  have hd1Exec : ExecWithin w (ram[ rVal ← #1 ] : Code .standard 23) s d1 1 :=
    ExecWithin.op (by simp only [Op.eval, Data.put, hf1, ↓reduceIte]; rfl)
  have hd1Fr : d1.regs rFr = fr := by dsimp only [d1]; wram_simp [hrFr]
  have hd1DPtr : d1.regs rDPtr = dPtr := by dsimp only [d1]; wram_simp [hrDPtr]
  have hd1DLen : d1.regs rDLen = D.length := by dsimp only [d1]; wram_simp [hrDLen]
  have hd1Val : d1.regs rVal = 1 := by dsimp only [d1]; wram_simp
  have hSF := setFlagsCode_spec (s := d1.comap fRRSetD) (val := 1) hD hD_lt (Or.inl hD_lt_fr)
    hfit hfitD hf1 hd1Fr hd1DPtr hd1DLen hd1Val
  obtain ⟨d2, hd2Exec, ⟨hFlag2_raw, hOut2_raw, hd2Fr, hd2DPtr, hd2DLen, hd2Val⟩, hd2Frame⟩ :=
    ExecWithin.rename_post fRRSetD_inj hSF
  refine ⟨d1, d2, hd1Exec, hd2Exec, fun v hv => ?_, hOut2_raw, hd2Fr, hd2DPtr, hd2DLen, hd2Val,
    fun r hr => (hd2Frame r (fRRSetD_ne r hr)).trans ?_⟩
  · have h : d2.mem (fr + v) = if v ∈ D then 1 else s.mem (fr + v) := hFlag2_raw v hv
    rw [h, hS.zero_above (fr + v) (by omega)]
  · have hne : r ≠ rVal := by revert r hr; decide +kernel
    dsimp only [d1]; wram_simp [hne]

/-- Specification of `rrStage1Code`: marks `D` at `[fr, fr + n)` and compacts `terminals` and
`capPtr` in `7 * D.length + 16 * S.terminals.length + 26` instructions. -/
private theorem rrStage1Code_spec {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hD : Block.HoldsList dPtr D s.mem) (hD_lt : ∀ x ∈ D, x < S.adj.length)
    (hD_lt_fr : dPtr + D.length ≤ fr) (hfit : Fits w (fr + S.adj.length))
    (hrSt : s.regs rSt = st) (hrFr : s.regs rFr = fr)
    (hrDPtr : s.regs rDPtr = dPtr) (hrDLen : s.regs rDLen = D.length) (hrTD : s.regs rTD = tD)
    (hrPtsPtr : s.regs rPtsPtr = ptsPtr) (hrPtsLen : s.regs rPtsLen = pts.length)
    (hrMFst : s.regs rMFst = mFst) (hrMSnd : s.regs rMSnd = mSnd)
    (hrMLen : s.regs rMLen = M.length) :
    ∃ y, ExecWithin w rrStage1Code s y (7 * D.length + 16 * S.terminals.length + 26) ∧
      RRStage1Post s.mem st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M y := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hfitSt : Fits w (stateEnd st S.adj.length capE) := hfit.of_le (by omega)
  have hTL := hwf.terminals_length_le
  have hse : st ≤ stateEnd st S.adj.length capE := by dsimp only [stateEnd]; omega
  obtain ⟨d1, d2, hd1Exec, hd2Exec, hFlag2, hOut2, hd2Fr, hd2DPtr, hd2DLen, hd2Val, hd2Pres⟩ :=
    rrStage1_markD hS hD hD_lt hD_lt_fr hfit hrFr hrDPtr hrDLen
  have h2_lt : ∀ a < fr, d2.mem a = s.mem a := fun a ha => hOut2 a (Or.inl ha)
  have hCap2 : ∀ j (hj : j < S.capacities.length),
      HoldsNum d2.mem (d2.mem (capPtrBase st S.adj.length + j)) ℓ S.capacities[j] ∧
      NumOutsideState (d2.mem (capPtrBase st S.adj.length + j))
        (encodeNum ℓ S.capacities[j]).length st (stateEnd st S.adj.length capE) fr := fun j hj => by
    have hj_lt : j < S.adj.length := by rw [hwf.capacities_len] at hj; omega
    rw [h2_lt _ (by dsimp only [capPtrBase, stateEnd] at hfr_st ⊢; omega)]
    obtain ⟨hnum, hout⟩ := hS.cap j hj
    exact ⟨hnum.frame fun a ha1 ha2 => h2_lt a (by rcases hout with h1 | ⟨_, h2⟩ <;> omega), hout⟩
  have hCT := compactTermsCode_spec (s := d2.comap fRRCompactTerms) hwf
    ((h2_lt _ (by dsimp only [hdrK, stateEnd] at hfr_st ⊢; omega)).trans hS.header.k_eq)
    ((h2_lt _ (by dsimp only [hdrTermPtr, stateEnd] at hfr_st ⊢; omega)).trans
      hS.header.term_ptr_eq)
    ((h2_lt _ (by dsimp only [hdrIsTermPtr, stateEnd] at hfr_st ⊢; omega)).trans
      hS.header.is_term_ptr_eq)
    ((h2_lt _ (by dsimp only [hdrCapPtr, stateEnd] at hfr_st ⊢; omega)).trans hS.header.cap_ptr_eq)
    (hS.terms.frame fun a _ ha => h2_lt a (by dsimp only [termBase, stateEnd] at ha hfr_st; omega))
    (fun v hv => (h2_lt _ (by dsimp only [isTermBase, stateEnd] at hfr_st ⊢; omega)).trans
      (hS.is_term v hv))
    hCap2 hFlag2 (Or.inr hfr_st) hfitSt hfit ((hd2Pres rSt (by decide)).trans hrSt) hd2Fr
  obtain ⟨d3, hd3Exec, ⟨hK3, hTerm3, hCap3_2, hIsT3, hOut3, hd3St, hd3Fr⟩, hd3Frame⟩ :=
    ExecWithin.rename_post fRRCompactTerms_inj hCT
  have hreg3 : ∀ r : Fin 23, 2 ≤ r.1 ∧ r.1 ≤ 10 → d3.regs r = d2.regs r :=
    fun r hr => hd3Frame r (fRRCompactTerms_ne r hr)
  refine ⟨d3, (hd1Exec.seq (hd2Exec.seq hd3Exec)).mono (by omega),
    ⟨hd3St, hd3Fr, (hreg3 rDPtr (by decide)).trans hd2DPtr, (hreg3 rDLen (by decide)).trans hd2DLen,
      (hreg3 rTD (by decide)).trans ((hd2Pres rTD (by decide)).trans hrTD),
      (hreg3 rPtsPtr (by decide)).trans ((hd2Pres rPtsPtr (by decide)).trans hrPtsPtr),
      (hreg3 rPtsLen (by decide)).trans ((hd2Pres rPtsLen (by decide)).trans hrPtsLen),
      (hreg3 rMFst (by decide)).trans ((hd2Pres rMFst (by decide)).trans hrMFst),
      (hreg3 rMSnd (by decide)).trans ((hd2Pres rMSnd (by decide)).trans hrMSnd),
      (hreg3 rMLen (by decide)).trans ((hd2Pres rMLen (by decide)).trans hrMLen),
      (hreg3 rVal (by decide)).trans hd2Val, hK3, hTerm3, ?_, hIsT3, ?_, ?_⟩⟩
  · intro j hj; obtain ⟨hnum, hout⟩ := hCap3_2 j hj
    exact ⟨hnum.frame fun a ha1 ha2 =>
      (h2_lt a (by rcases hout with h1 | ⟨_, h2⟩ <;> omega)).symm, hout⟩
  · intro v hv
    exact (hOut3 (fr + v) (by dsimp only [hdrK, stateEnd] at hfr_st ⊢; omega)
      (by dsimp only [termBase, stateEnd] at hfr_st ⊢; omega)
      (by dsimp only [isTermBase, stateEnd] at hfr_st ⊢; omega)
      (by dsimp only [capPtrBase, stateEnd] at hfr_st ⊢; omega)).trans (hFlag2 v hv)
  · intro a h1 h2 h3 h4 h5
    exact (hOut3 a h1 h2 h3 h4).trans (hOut2 a (by omega))

/-! ## Stage 2 specification -/

/-- Memory and register postcondition after `rrStage2Code`: every state array except `part` is
already in its final `roundAndRemoveState` form, while `[fr, fr + n)` holds `D ++ pts` flags. -/
private structure RRStage2Post (mem0 : ℕ → ℕ) (st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ)
    (S : Algorithm.GLWState) (D pts : List ℕ) (M : List (ℕ × ℕ)) (d : Data 23) : Prop where
  rSt_eq : d.regs rSt = st
  rFr_eq : d.regs rFr = fr
  rDPtr_eq : d.regs rDPtr = dPtr
  rDLen_eq : d.regs rDLen = D.length
  rTD_eq : d.regs rTD = tD
  rPtsPtr_eq : d.regs rPtsPtr = ptsPtr
  rPtsLen_eq : d.regs rPtsLen = pts.length
  rMFst_eq : d.regs rMFst = mFst
  rMSnd_eq : d.regs rMSnd = mSnd
  rMLen_eq : d.regs rMLen = M.length
  hdr_other_eq : ∀ o < 16, o ≠ 2 → o ≠ 5 → d.mem (st + o) = mem0 (st + o)
  hdr_alive_len_eq : d.mem (st + hdrAliveLen) = (S.alive.filter (· ∉ D ++ pts)).length
  holds_alive : Block.HoldsList (aliveBase st) (S.alive.filter (· ∉ D ++ pts)) d.mem
  is_alive_eq : ∀ v < S.adj.length, d.mem (isAliveBase st S.adj.length + v) =
    if v ∈ S.alive.filter (· ∉ D ++ pts) then 1 else 0
  hdr_k_eq : d.mem (st + hdrK) = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length
  holds_terms : Block.HoldsList (termBase st S.adj.length)
    (((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst) d.mem
  is_term_eq : ∀ v < S.adj.length, d.mem (isTermBase st S.adj.length + v) =
    if v ∈ (((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst) then 1 else 0
  holds_caps : ∀ j (hj : j < ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length),
    let c := (((S.terminals.zip S.capacities).filter (·.1 ∉ D))[j]'hj).2
    HoldsNum mem0 (d.mem (capPtrBase st S.adj.length + j)) ℓ c ∧
    NumOutsideState (d.mem (capPtrBase st S.adj.length + j)) (encodeNum ℓ c).length
      st (stateEnd st S.adj.length capE) fr
  wt_ptr_eq : ∀ v < S.adj.length, d.mem (wtPtrBase st S.adj.length + v) =
    mem0 (wtPtrBase st S.adj.length + v)
  holds_part : Block.HoldsList (partBase st S.adj.length) S.part d.mem
  holds_csr : HoldsCSR d.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
    (Algorithm.deleteVertices S.adj (D ++ pts))
  seen_eq : ∀ v < S.adj.length, d.mem (seenBase st S.adj.length + v) =
    mem0 (seenBase st S.adj.length + v)
  flag_dp_eq : ∀ v < S.adj.length, d.mem (fr + v) = if v ∈ D ++ pts then 1 else 0
  mem_out : ∀ a, a < st ∨ (stateEnd st S.adj.length capE ≤ a ∧ a < fr) ∨ fr + S.adj.length ≤ a →
    d.mem a = mem0 a

/-- Helper: step 2a of `rrStage2Code`, marking `pts` at `[fr, fr + n)` on top of `D`. -/
private theorem rrStage2_markPts {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hPts : Block.HoldsList ptsPtr pts mem0) (hPts_lt : ∀ x ∈ pts, x < S.adj.length)
    (hPts_out : ptsPtr + pts.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ ptsPtr ∧ ptsPtr + pts.length ≤ fr))
    (hfit : Fits w (fr + S.adj.length)) :
    ∃ d4, ExecWithin w (setFlagsCode.rename fRRSetPts) s d4 (7 * pts.length + 4) ∧
      (∀ v < S.adj.length, d4.mem (fr + v) = if v ∈ D ++ pts then 1 else 0) ∧
      (∀ a, a < fr ∨ fr + S.adj.length ≤ a → d4.mem a = s.mem a) ∧
      d4.regs rSt = st ∧ d4.regs rFr = fr ∧ d4.regs rDPtr = dPtr ∧ d4.regs rDLen = D.length ∧
      d4.regs rTD = tD ∧ d4.regs rPtsPtr = ptsPtr ∧ d4.regs rPtsLen = pts.length ∧
      d4.regs rMFst = mFst ∧ d4.regs rMSnd = mSnd ∧ d4.regs rMLen = M.length := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hTL := hwf.terminals_length_le
  have hPts_lt_fr : ptsPtr + pts.length ≤ fr := by
    dsimp only [stateEnd] at hfr_st; rcases hPts_out with h1 | ⟨_, h2⟩ <;> omega
  have hPts_s : Block.HoldsList ptsPtr pts s.mem := hPts.frame fun a ha1 ha2 =>
    hP1.mem_preserved a
      (by dsimp only [hdrK, stateEnd] at hPts_out ⊢; rcases hPts_out with h1 | ⟨h2, _⟩ <;> omega)
      (by dsimp only [termBase, stateEnd] at hPts_out ⊢
          rcases hPts_out with h1 | ⟨h2, _⟩ <;> omega)
      (by dsimp only [isTermBase, stateEnd] at hPts_out ⊢
          rcases hPts_out with h1 | ⟨h2, _⟩ <;> omega)
      (by dsimp only [capPtrBase, stateEnd] at hPts_out ⊢
          rcases hPts_out with h1 | ⟨h2, _⟩ <;> omega) (by omega)
  have hSF := setFlagsCode_spec (s := s.comap fRRSetPts) hPts_s hPts_lt (Or.inl hPts_lt_fr)
    hfit (hfit.of_le (by omega)) (hfit.of_le (by dsimp only [stateEnd] at hfr_st; omega))
    hP1.rFr_eq hP1.rPtsPtr_eq hP1.rPtsLen_eq hP1.rVal_eq
  obtain ⟨d4, hd4Exec, ⟨hFlag4_raw, hOut4_raw, hd4Fr, hd4PtsPtr, hd4PtsLen, _⟩, hd4Frame⟩ :=
    ExecWithin.rename_post fRRSetPts_inj hSF
  refine ⟨d4, hd4Exec, fun v hv => ?_, hOut4_raw,
    (hd4Frame rSt (fRRSetPts_ne rSt (by decide))).trans hP1.rSt_eq, hd4Fr,
    (hd4Frame rDPtr (fRRSetPts_ne rDPtr (by decide))).trans hP1.rDPtr_eq,
    (hd4Frame rDLen (fRRSetPts_ne rDLen (by decide))).trans hP1.rDLen_eq,
    (hd4Frame rTD (fRRSetPts_ne rTD (by decide))).trans hP1.rTD_eq, hd4PtsPtr, hd4PtsLen,
    (hd4Frame rMFst (fRRSetPts_ne rMFst (by decide))).trans hP1.rMFst_eq,
    (hd4Frame rMSnd (fRRSetPts_ne rMSnd (by decide))).trans hP1.rMSnd_eq,
    (hd4Frame rMLen (fRRSetPts_ne rMLen (by decide))).trans hP1.rMLen_eq⟩
  have h : d4.mem (fr + v) = if v ∈ pts then 1 else s.mem (fr + v) := hFlag4_raw v hv
  rw [h, hP1.flag_d_eq v hv]
  by_cases hp : v ∈ pts <;> by_cases hd : v ∈ D <;>
    simp only [hp, hd, List.mem_append, or_true, true_or, or_self, ↓reduceIte]

/-- Helper: step 2b of `rrStage2Code`, compacting `alive` and `isAlive` skipping `D ++ pts`. -/
private theorem rrStage2_compactAlive {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s d4 : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hFlag4 : ∀ v < S.adj.length, d4.mem (fr + v) = if v ∈ D ++ pts then 1 else 0)
    (hOut4 : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d4.mem a = s.mem a)
    (hd4St : d4.regs rSt = st) (hd4Fr : d4.regs rFr = fr) (hfit : Fits w (fr + S.adj.length)) :
    ∃ d5, ExecWithin w (compactAliveCode.rename fRRCompactAlive) d4 d5 (12 * S.alive.length + 18) ∧
      d5.mem (st + hdrAliveLen) = (S.alive.filter (· ∉ D ++ pts)).length ∧
      Block.HoldsList (aliveBase st) (S.alive.filter (· ∉ D ++ pts)) d5.mem ∧
      (∀ v < S.adj.length, d5.mem (isAliveBase st S.adj.length + v) =
        if v ∈ S.alive.filter (· ∉ D ++ pts) then 1 else 0) ∧
      (∀ a, a ≠ st + hdrAliveLen →
        ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
        ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
        d5.mem a = d4.mem a) ∧
      d5.regs rSt = st ∧ d5.regs rFr = fr ∧
      (∀ r : Fin 23, 2 ≤ r.1 ∧ r.1 ≤ 9 → d5.regs r = d4.regs r) := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hAL := hwf.alive_length_le; have hTL := hwf.terminals_length_le
  have hfitSt : Fits w (stateEnd st S.adj.length capE) := hfit.of_le (by omega)
  have h4_lt_term : ∀ a, a < termBase st S.adj.length → a ≠ st + hdrK → d4.mem a = mem0 a :=
    fun a ha hneK =>
      (hOut4 a (Or.inl (by dsimp only [termBase, stateEnd] at ha hfr_st; omega))).trans
      (hP1.mem_preserved a hneK (by dsimp only [termBase] at ha ⊢; omega)
        (by dsimp only [termBase, isTermBase] at ha ⊢; omega)
        (by dsimp only [termBase, capPtrBase] at ha ⊢; omega)
        (by dsimp only [termBase, stateEnd] at ha hfr_st; omega))
  have hCA := compactAliveCode_spec (s := d4.comap fRRCompactAlive) hwf.alive_lt hAL
    ((h4_lt_term _ (by dsimp only [hdrAliveLen, termBase]; omega)
      (by dsimp only [hdrAliveLen, hdrK]; omega)).trans hS.header.alive_len_eq)
    ((h4_lt_term _ (by dsimp only [hdrAlivePtr, termBase]; omega)
      (by dsimp only [hdrAlivePtr, hdrK]; omega)).trans hS.header.alive_ptr_eq)
    ((h4_lt_term _ (by dsimp only [hdrIsAlivePtr, termBase]; omega)
      (by dsimp only [hdrIsAlivePtr, hdrK]; omega)).trans hS.header.is_alive_ptr_eq)
    (hS.alive.frame fun a ha1 ha2 => h4_lt_term a
      (by dsimp only [aliveBase, termBase] at ha1 ha2 ⊢; omega)
      (by dsimp only [aliveBase, hdrK] at ha1 ⊢; omega))
    (fun v hv => (h4_lt_term _ (by dsimp only [isAliveBase, termBase]; omega)
      (by dsimp only [isAliveBase, hdrK]; omega)).trans (hS.is_alive v hv))
    hFlag4 (Or.inr hfr_st) hfitSt hfit hd4St hd4Fr
  obtain ⟨d5, hd5Exec, ⟨hALen5, hAlive5, hIsA5, hOut5, hd5St, hd5Fr⟩, hd5Frame⟩ :=
    ExecWithin.rename_post fRRCompactAlive_inj hCA
  exact ⟨d5, hd5Exec, hALen5, hAlive5, hIsA5, hOut5, hd5St, hd5Fr,
    fun r hr => hd5Frame r (fRRCompactAlive_ne r hr)⟩

/-- Helper: steps 2b–2c of `rrStage2Code`, compacting `alive` and deleting `D ++ pts` from CSR. -/
private theorem rrStage2_compact_del {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s d4 : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hFlag4 : ∀ v < S.adj.length, d4.mem (fr + v) = if v ∈ D ++ pts then 1 else 0)
    (hOut4 : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d4.mem a = s.mem a)
    (hd4St : d4.regs rSt = st) (hd4Fr : d4.regs rFr = fr) (hfit : Fits w (fr + S.adj.length)) :
    ∃ d5 d6,
      ExecWithin w (compactAliveCode.rename fRRCompactAlive) d4 d5 (12 * S.alive.length + 18) ∧
      ExecWithin w (deleteVerticesCSRCode.rename fRRDelCSR) d5 d6
        (14 * S.adj.length + 12 * Algorithm.numEdges S.adj + 15) ∧
      d5.mem (st + hdrAliveLen) = (S.alive.filter (· ∉ D ++ pts)).length ∧
      Block.HoldsList (aliveBase st) (S.alive.filter (· ∉ D ++ pts)) d5.mem ∧
      (∀ v < S.adj.length, d5.mem (isAliveBase st S.adj.length + v) =
        if v ∈ S.alive.filter (· ∉ D ++ pts) then 1 else 0) ∧
      (∀ a, a ≠ st + hdrAliveLen →
        ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
        ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
        d5.mem a = d4.mem a) ∧
      HoldsCSR d6.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
        (Algorithm.deleteVertices S.adj (D ++ pts)) ∧
      (∀ a, a < offBase st S.adj.length ∨
        edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ a → d6.mem a = d5.mem a) ∧
      d6.regs rSt = st ∧ d6.regs rFr = fr ∧
      (∀ r : Fin 23, 2 ≤ r.1 ∧ r.1 ≤ 9 → d6.regs r = d4.regs r) := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hAL := hwf.alive_length_le; have hTL := hwf.terminals_length_le
  have hfitSt : Fits w (stateEnd st S.adj.length capE) := hfit.of_le (by omega)
  have h4_lt : ∀ a < fr, d4.mem a = s.mem a := fun a ha => hOut4 a (Or.inl ha)
  obtain ⟨d5, hd5Exec, hALen5, hAlive5, hIsA5, hOut5, hd5St, hd5Fr, hd5Keep⟩ :=
    rrStage2_compactAlive hwf hS hP1 hFlag4 hOut4 hd4St hd4Fr hfit
  have h5_ge_wt : ∀ a, wtPtrBase st S.adj.length ≤ a → a < fr → d5.mem a = mem0 a := fun a h1 h2 =>
    (hOut5 a (by dsimp only [wtPtrBase, hdrAliveLen] at h1 ⊢; omega)
      (by dsimp only [wtPtrBase, aliveBase] at h1 ⊢; omega)
      (by dsimp only [wtPtrBase, isAliveBase] at h1 ⊢; omega)).trans ((h4_lt a h2).trans
        (hP1.mem_preserved a (by dsimp only [wtPtrBase, hdrK] at h1 ⊢; omega)
          (by dsimp only [wtPtrBase, termBase] at h1 ⊢; omega)
          (by dsimp only [wtPtrBase, isTermBase] at h1 ⊢; omega)
          (by dsimp only [wtPtrBase, capPtrBase] at h1 ⊢; omega) (by omega)))
  have h5_hdr : ∀ o < 16, o ≠ 2 → o ≠ 5 → d5.mem (st + o) = mem0 (st + o) := fun o ho h2 h5 =>
    (hOut5 (st + o) (by dsimp only [hdrAliveLen]; omega)
      (by dsimp only [aliveBase]; omega) (by dsimp only [isAliveBase]; omega)).trans
      ((h4_lt (st + o) (by dsimp only [stateEnd] at hfr_st; omega)).trans
        (hP1.mem_preserved (st + o) (by dsimp only [hdrK]; omega) (by dsimp only [termBase]; omega)
          (by dsimp only [isTermBase]; omega) (by dsimp only [capPtrBase]; omega)
          (by dsimp only [stateEnd] at hfr_st; omega)))
  have hDel := deleteVerticesCSRCode_spec (s := d5.comap fRRDelCSR) hwf.adj_lt
    ((h5_hdr 0 (by decide) (by decide) (by decide)).trans hS.header.n_eq)
    ((h5_hdr 11 (by decide) (by decide) (by decide)).trans hS.header.off_ptr_eq)
    ((h5_hdr 12 (by decide) (by decide) (by decide)).trans hS.header.edge_ptr_eq)
    (hS.csr.frame (fun u hu => h5_ge_wt _ (by dsimp only [wtPtrBase, offBase]; omega)
        (by dsimp only [offBase, stateEnd] at hfr_st ⊢; omega))
      (fun p hp => h5_ge_wt _ (by dsimp only [wtPtrBase, edgeBase]; omega)
        (by have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega)))
    (fun v hv => (hOut5 (fr + v) (by dsimp only [hdrAliveLen, stateEnd] at hfr_st ⊢; omega)
      (by dsimp only [aliveBase, stateEnd] at hfr_st ⊢; omega)
      (by dsimp only [isAliveBase, stateEnd] at hfr_st ⊢; omega)).trans (hFlag4 v hv))
    (Or.inr (by have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega))
    (hfitSt.of_le (by have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd]; omega))
    hfit hd5St hd5Fr
  obtain ⟨d6, hd6Exec, ⟨hCSR6, hOut6, hd6St, hd6Fr⟩, hd6Frame⟩ :=
    ExecWithin.rename_post fRRDelCSR_inj hDel
  exact ⟨d5, d6, hd5Exec, hd6Exec, hALen5, hAlive5, hIsA5, hOut5, hCSR6, hOut6, hd6St, hd6Fr,
    fun r hr => (hd6Frame r (fRRDelCSR_ne r hr)).trans (hd5Keep r hr)⟩

/-- Helper: frame preservation outside `[st, stateEnd)` and `[fr, fr + n)` after `rrStage2Code`. -/
private theorem rrStage2_out {mem0 : ℕ → ℕ} {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s d4 d5 d6 : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hOut4 : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d4.mem a = s.mem a)
    (hOut5 : ∀ a, a ≠ st + hdrAliveLen →
      ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
      ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
      d5.mem a = d4.mem a)
    (hOut6 : ∀ a, a < offBase st S.adj.length ∨
      edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ a → d6.mem a = d5.mem a) :
    ∀ a, a < st ∨ (stateEnd st S.adj.length capE ≤ a ∧ a < fr) ∨ fr + S.adj.length ≤ a →
      d6.mem a = mem0 a := by
  have hfr_st := hS.state_end_le
  have hAL := hwf.alive_length_le; have hTL := hwf.terminals_length_le
  have hCapE := hS.edges_le_cap
  intro a ha
  have h65 : d6.mem a = d5.mem a := hOut6 a (by
    dsimp only [offBase, edgeBase, stateEnd] at ha hfr_st ⊢
    rcases ha with h1 | ⟨h2, _⟩ | h3
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega))
  have h54 : d5.mem a = d4.mem a := hOut5 a
    (by dsimp only [hdrAliveLen, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
    (by dsimp only [aliveBase, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
    (by dsimp only [isAliveBase, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
  have h4s : d4.mem a = s.mem a := hOut4 a
    (by dsimp only [stateEnd] at hfr_st; rcases ha with h1 | ⟨_, h2⟩ | h3 <;> omega)
  have hs0 : s.mem a = mem0 a := hP1.mem_preserved a
    (by dsimp only [hdrK, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
    (by dsimp only [termBase, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
    (by dsimp only [isTermBase, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
    (by dsimp only [capPtrBase, stateEnd] at ha hfr_st ⊢
        rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega)
    (by dsimp only [stateEnd] at hfr_st; rcases ha with h1 | ⟨_, h2⟩ | h3 <;> omega)
  exact h65.trans (h54.trans (h4s.trans hs0))

/-- Helper: terminal, alive, and flag preservation for `rrStage2_assemble`. -/
private theorem rrStage2_assemble_term_flag {mem0 : ℕ → ℕ}
    {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s d4 d5 d6 : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hFlag4 : ∀ v < S.adj.length, d4.mem (fr + v) = if v ∈ D ++ pts then 1 else 0)
    (hOut5 : ∀ a, a ≠ st + hdrAliveLen →
      ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
      ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
      d5.mem a = d4.mem a)
    (hOut6 : ∀ a, a < offBase st S.adj.length ∨
      edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ a → d6.mem a = d5.mem a)
    (h6_s_term : ∀ a, a < offBase st S.adj.length → a ≠ st + hdrAliveLen →
      ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
      ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
      d6.mem a = s.mem a) :
    d6.mem (st + hdrK) = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length ∧
    Block.HoldsList (termBase st S.adj.length)
      (((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst) d6.mem ∧
    (∀ v < S.adj.length, d6.mem (isTermBase st S.adj.length + v) =
      if v ∈ ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst then 1 else 0) ∧
    (∀ j (hj : j < ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length),
      let c := (((S.terminals.zip S.capacities).filter (·.1 ∉ D))[j]'hj).2
      HoldsNum mem0 (d6.mem (capPtrBase st S.adj.length + j)) ℓ c ∧
      NumOutsideState (d6.mem (capPtrBase st S.adj.length + j)) (encodeNum ℓ c).length st
        (stateEnd st S.adj.length capE) fr) ∧
    (∀ v < S.adj.length, d6.mem (fr + v) = if v ∈ D ++ pts then 1 else 0) := by
  have hfr_st := hS.state_end_le
  have hAL := hwf.alive_length_le; have hTL := hwf.terminals_length_le
  have hkept_len : ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length ≤ S.adj.length := by
    have h1 := List.length_filter_le (·.1 ∉ D) (S.terminals.zip S.capacities)
    rw [List.length_zip, hwf.capacities_len, Nat.min_self] at h1; omega
  refine ⟨(h6_s_term _ (by dsimp only [hdrK, offBase]; omega)
      (by dsimp only [hdrK, hdrAliveLen]; omega)
      (by dsimp only [hdrK, aliveBase]; omega)
      (by dsimp only [hdrK, isAliveBase]; omega)).trans hP1.hdr_k_eq,
    hP1.holds_terms.frame fun a ha1 ha2 => by
      rw [List.length_map] at ha2
      exact h6_s_term a (by dsimp only [termBase, offBase] at ha1 ha2 ⊢; omega)
        (by dsimp only [termBase, hdrAliveLen] at ha1 ⊢; omega)
        (by dsimp only [termBase, aliveBase] at ha1 ⊢; omega)
        (by dsimp only [termBase, isAliveBase] at ha1 ⊢; omega),
    fun v hv => (h6_s_term _ (by dsimp only [isTermBase, offBase]; omega)
      (by dsimp only [isTermBase, hdrAliveLen]; omega)
      (by dsimp only [isTermBase, aliveBase]; omega)
      (by dsimp only [isTermBase, isAliveBase]; omega)).trans (hP1.is_term_eq v hv),
    fun j hj => by
      rw [h6_s_term _ (by dsimp only [capPtrBase, offBase]; omega)
        (by dsimp only [capPtrBase, hdrAliveLen]; omega)
        (by dsimp only [capPtrBase, aliveBase]; omega)
        (by dsimp only [capPtrBase, isAliveBase]; omega)]
      exact hP1.holds_caps j hj,
    fun v hv => (hOut6 (fr + v) (Or.inr (by
      have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega))).trans
      ((hOut5 (fr + v) (by dsimp only [hdrAliveLen, stateEnd] at hfr_st ⊢; omega)
        (by dsimp only [aliveBase, stateEnd] at hfr_st ⊢; omega)
        (by dsimp only [isAliveBase, stateEnd] at hfr_st ⊢; omega)).trans (hFlag4 v hv))⟩

/-- Helper: assemble `RRStage2Post` from the postconditions of steps 2a–2c. -/
private theorem rrStage2_assemble {mem0 : ℕ → ℕ} {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s d4 d5 d6 : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hFlag4 : ∀ v < S.adj.length, d4.mem (fr + v) = if v ∈ D ++ pts then 1 else 0)
    (hOut4 : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d4.mem a = s.mem a)
    (hALen5 : d5.mem (st + hdrAliveLen) = (S.alive.filter (· ∉ D ++ pts)).length)
    (hAlive5 : Block.HoldsList (aliveBase st) (S.alive.filter (· ∉ D ++ pts)) d5.mem)
    (hIsA5 : ∀ v < S.adj.length, d5.mem (isAliveBase st S.adj.length + v) =
      if v ∈ S.alive.filter (· ∉ D ++ pts) then 1 else 0)
    (hOut5 : ∀ a, a ≠ st + hdrAliveLen →
      ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
      ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
      d5.mem a = d4.mem a)
    (hCSR6 : HoldsCSR d6.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
      (Algorithm.deleteVertices S.adj (D ++ pts)))
    (hOut6 : ∀ a, a < offBase st S.adj.length ∨
      edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ a → d6.mem a = d5.mem a)
    (hregs : d6.regs rSt = st ∧ d6.regs rFr = fr ∧ d6.regs rDPtr = dPtr ∧
      d6.regs rDLen = D.length ∧ d6.regs rTD = tD ∧ d6.regs rPtsPtr = ptsPtr ∧
      d6.regs rPtsLen = pts.length ∧ d6.regs rMFst = mFst ∧ d6.regs rMSnd = mSnd ∧
      d6.regs rMLen = M.length) :
    RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M d6 := by
  have hfr_st := hS.state_end_le
  have hAL := hwf.alive_length_le; have hTL := hwf.terminals_length_le
  have h6_lt_off : ∀ a < offBase st S.adj.length, d6.mem a = d5.mem a :=
    fun a ha => hOut6 a (Or.inl ha)
  have h6_s_term : ∀ a, a < offBase st S.adj.length → a ≠ st + hdrAliveLen →
      ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
      ¬(isAliveBase st S.adj.length ≤ a ∧ a < isAliveBase st S.adj.length + S.adj.length) →
      d6.mem a = s.mem a := fun a ha h1 h2 h3 =>
    (h6_lt_off a ha).trans ((hOut5 a h1 h2 h3).trans
      (hOut4 a (Or.inl (by dsimp only [offBase, stateEnd] at ha hfr_st; omega))))
  have h6_ge_wt : ∀ a, wtPtrBase st S.adj.length ≤ a → a < offBase st S.adj.length →
      d6.mem a = mem0 a := fun a h1 h2 =>
    (h6_s_term a h2 (by dsimp only [wtPtrBase, hdrAliveLen] at h1 ⊢; omega)
      (by dsimp only [wtPtrBase, aliveBase] at h1 ⊢; omega)
      (by dsimp only [wtPtrBase, isAliveBase] at h1 ⊢; omega)).trans
      (hP1.mem_preserved a (by dsimp only [wtPtrBase, hdrK] at h1 ⊢; omega)
        (by dsimp only [wtPtrBase, termBase] at h1 ⊢; omega)
        (by dsimp only [wtPtrBase, isTermBase] at h1 ⊢; omega)
        (by dsimp only [wtPtrBase, capPtrBase] at h1 ⊢; omega)
        (by dsimp only [offBase, stateEnd] at h2 hfr_st; omega))
  obtain ⟨hK6, hTerm6, hIsT6, hCap6, hFlag6⟩ :=
    rrStage2_assemble_term_flag hwf hS hP1 hFlag4 hOut5 hOut6 h6_s_term
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hregs
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9,
    fun o ho h2 h5 => (h6_s_term (st + o) (by dsimp only [offBase]; omega)
      (by dsimp only [hdrAliveLen]; omega) (by dsimp only [aliveBase]; omega)
      (by dsimp only [isAliveBase]; omega)).trans
      (hP1.mem_preserved (st + o) (by dsimp only [hdrK]; omega)
        (by dsimp only [termBase]; omega) (by dsimp only [isTermBase]; omega)
        (by dsimp only [capPtrBase]; omega) (by dsimp only [stateEnd] at hfr_st; omega)),
    (h6_lt_off _ (by dsimp only [hdrAliveLen, offBase]; omega)).trans hALen5,
    hAlive5.frame fun a ha1 ha2 => h6_lt_off a (by
      have := List.length_filter_le (· ∉ D ++ pts) S.alive
      dsimp only [aliveBase, offBase] at ha1 ha2 ⊢; omega),
    fun v hv => (h6_lt_off _ (by dsimp only [isAliveBase, offBase]; omega)).trans (hIsA5 v hv),
    hK6, hTerm6, hIsT6, hCap6,
    fun v hv => h6_ge_wt _ (by omega) (by dsimp only [wtPtrBase, offBase]; omega),
    hS.part.frame fun a ha1 ha2 => h6_ge_wt a (by dsimp only [wtPtrBase, partBase] at ha1 ⊢; omega)
      (by rw [hwf.part_len] at ha2; dsimp only [partBase, offBase] at ha1 ha2 ⊢; omega),
    hCSR6,
    fun v hv => h6_ge_wt _ (by dsimp only [wtPtrBase, seenBase]; omega)
      (by dsimp only [seenBase, offBase]; omega),
    hFlag6, rrStage2_out hwf hS hP1 hOut4 hOut5 hOut6⟩

/-- Specification of `rrStage2Code`: marks `pts`, compacts `alive`, and compacts the CSR in
`7 * pts.length + 12 * S.alive.length + 14 * n + 12 * m + 37` instructions. -/
private theorem rrStage2Code_spec {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP1 : RRStage1Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hPts : Block.HoldsList ptsPtr pts mem0) (hPts_lt : ∀ x ∈ pts, x < S.adj.length)
    (hPts_out : ptsPtr + pts.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ ptsPtr ∧ ptsPtr + pts.length ≤ fr))
    (hfit : Fits w (fr + S.adj.length)) :
    ∃ y, ExecWithin w rrStage2Code s y
        (7 * pts.length + 12 * S.alive.length + 14 * S.adj.length +
          12 * Algorithm.numEdges S.adj + 37) ∧
      RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M y := by
  obtain ⟨d4, hd4Exec, hFlag4, hOut4, hd4St, hd4Fr, hd4DPtr, hd4DLen, hd4TD, hd4PtsPtr, hd4PtsLen,
    hd4MFst, hd4MSnd, hd4MLen⟩ := rrStage2_markPts hwf hS hP1 hPts hPts_lt hPts_out hfit
  obtain ⟨d5, d6, hd5Exec, hd6Exec, hALen5, hAlive5, hIsA5, hOut5, hCSR6, hOut6, hd6St, hd6Fr,
    hreg56⟩ := rrStage2_compact_del hwf hS hP1 hFlag4 hOut4 hd4St hd4Fr hfit
  exact ⟨d6, (hd4Exec.seq (hd5Exec.seq hd6Exec)).mono (by omega),
    rrStage2_assemble hwf hS hP1 hFlag4 hOut4 hALen5 hAlive5 hIsA5 hOut5 hCSR6 hOut6
      ⟨hd6St, hd6Fr, (hreg56 rDPtr (by decide)).trans hd4DPtr,
        (hreg56 rDLen (by decide)).trans hd4DLen, (hreg56 rTD (by decide)).trans hd4TD,
        (hreg56 rPtsPtr (by decide)).trans hd4PtsPtr, (hreg56 rPtsLen (by decide)).trans hd4PtsLen,
        (hreg56 rMFst (by decide)).trans hd4MFst, (hreg56 rMSnd (by decide)).trans hd4MSnd,
        (hreg56 rMLen (by decide)).trans hd4MLen⟩⟩

/-! ## Stage 3 specification and main theorem -/

/-- Helper: step 3a of `rrStage3Code`, executing `updatePartCode` on `s`. -/
private theorem rrStage3_updatePart {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (htD : tD < S.adj.length)
    (hMFst : Block.HoldsList mFst (M.map Prod.fst) mem0)
    (hMSnd : Block.HoldsList mSnd (M.map Prod.snd) mem0)
    (hM_lt : ∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length)
    (hMFst_out : mFst + M.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ mFst ∧ mFst + M.length ≤ fr))
    (hMSnd_out : mSnd + M.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ mSnd ∧ mSnd + M.length ≤ fr))
    (hfit : Fits w (fr + S.adj.length)) :
    ∃ d7, ExecWithin w (updatePartCode.rename fRRUpdatePart) s d7 (11 * M.length + 9) ∧
      Block.HoldsList (partBase st S.adj.length)
        (M.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) (S.part.set tD tD)) d7.mem ∧
      (∀ a, a < partBase st S.adj.length ∨ partBase st S.adj.length + S.adj.length ≤ a →
        d7.mem a = s.mem a) ∧
      d7.regs rSt = st ∧ d7.regs rFr = fr ∧ d7.regs rDPtr = dPtr ∧ d7.regs rDLen = D.length ∧
      d7.regs rPtsPtr = ptsPtr ∧ d7.regs rPtsLen = pts.length := by
  have hfr_st := hS.state_end_le
  have hse : st ≤ stateEnd st S.adj.length capE := by dsimp only [stateEnd]; omega
  have hMFst_lt_fr : mFst + M.length ≤ fr := by rcases hMFst_out with h1 | ⟨_, h2⟩ <;> omega
  have hMSnd_lt_fr : mSnd + M.length ≤ fr := by rcases hMSnd_out with h1 | ⟨_, h2⟩ <;> omega
  have hUP := updatePartCode_spec (capE := capE) (s := s.comap fRRUpdatePart) hwf.part_len htD
    ((hP2.hdr_other_eq 10 (by decide) (by decide) (by decide)).trans hS.header.part_ptr_eq)
    hP2.holds_part
    (hMFst.frame fun a ha1 ha2 => hP2.mem_out a (by
      rw [List.length_map] at ha2; rcases hMFst_out with h1 | ⟨h2, h3⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)))
    (hMSnd.frame fun a ha1 ha2 => hP2.mem_out a (by
      rw [List.length_map] at ha2; rcases hMSnd_out with h1 | ⟨h2, h3⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)))
    hM_lt
    (by rcases hMFst_out with h1 | ⟨h2, _⟩
        · exact Or.inl (by dsimp only [partBase]; omega)
        · exact Or.inr (by dsimp only [partBase, stateEnd] at h2 ⊢; omega))
    (by rcases hMSnd_out with h1 | ⟨h2, _⟩
        · exact Or.inl (by dsimp only [partBase]; omega)
        · exact Or.inr (by dsimp only [partBase, stateEnd] at h2 ⊢; omega))
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
    hP2.rSt_eq hP2.rTD_eq hP2.rMFst_eq hP2.rMSnd_eq hP2.rMLen_eq
  obtain ⟨d7, hd7Exec, ⟨hPart7, hOut7, hd7St, _, _, _, _⟩, hd7Frame⟩ :=
    ExecWithin.rename_post fRRUpdatePart_inj hUP
  exact ⟨d7, hd7Exec, hPart7, hOut7, hd7St,
    (hd7Frame rFr (fRRUpdatePart_ne rFr (by decide))).trans hP2.rFr_eq,
    (hd7Frame rDPtr (fRRUpdatePart_ne rDPtr (by decide))).trans hP2.rDPtr_eq,
    (hd7Frame rDLen (fRRUpdatePart_ne rDLen (by decide))).trans hP2.rDLen_eq,
    (hd7Frame rPtsPtr (fRRUpdatePart_ne rPtsPtr (by decide))).trans hP2.rPtsPtr_eq,
    (hd7Frame rPtsLen (fRRUpdatePart_ne rPtsLen (by decide))).trans hP2.rPtsLen_eq⟩

/-- Helper: memory outside `[st, stateEnd)` is restored to `mem0` after clearing flags. -/
private theorem rrStage3_clearFlags_outside {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)}
    {s d7 d9 d10 : Data 23}
    (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (h7_out_st : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → d7.mem a = s.mem a)
    (hFlag9 : ∀ v < S.adj.length, d9.mem (fr + v) = if v ∈ D then 0 else d7.mem (fr + v))
    (hOut9 : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d9.mem a = d7.mem a)
    (hFlag10 : ∀ v < S.adj.length, d10.mem (fr + v) = if v ∈ pts then 0 else d9.mem (fr + v))
    (hOut10 : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d10.mem a = d9.mem a) :
    ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → d10.mem a = mem0 a := by
  intro a ha
  by_cases ha_fr : a < fr
  · exact ((hOut10 a (Or.inl ha_fr)).trans (hOut9 a (Or.inl ha_fr))).trans
      ((h7_out_st a ha).trans
        (hP2.mem_out a (ha.elim Or.inl fun h2 => Or.inr (Or.inl ⟨h2, ha_fr⟩))))
  · by_cases ha_in : a < fr + S.adj.length
    · have hfr_a : fr + (a - fr) = a := Nat.add_sub_cancel' (by omega)
      have h10 : d10.mem a = if a - fr ∈ pts then 0 else d9.mem a := by
        have h := hFlag10 (a - fr) (by omega); rwa [hfr_a] at h
      have h9 : d9.mem a = if a - fr ∈ D then 0 else d7.mem a := by
        have h := hFlag9 (a - fr) (by omega); rwa [hfr_a] at h
      have h4 : s.mem a = if a - fr ∈ D ++ pts then 1 else 0 := by
        have h := hP2.flag_dp_eq (a - fr) (by omega); rwa [hfr_a] at h
      rw [h10, hS.zero_above a (by omega)]
      by_cases hp : a - fr ∈ pts
      · simp only [hp, ↓reduceIte]
      · by_cases hd : a - fr ∈ D
        · simp only [hp, hd, h9, ↓reduceIte]
        · have hnot : a - fr ∉ D ++ pts := by rw [List.mem_append]; push Not; exact ⟨hd, hp⟩
          simp only [hp, hd, h9, h7_out_st a ha, h4, hnot, ↓reduceIte]
    · exact (hOut10 a (Or.inr (by omega))).trans ((hOut9 a (Or.inr (by omega))).trans
        ((h7_out_st a ha).trans (hP2.mem_out a (Or.inr (Or.inr (by omega))))))

/-- Helper: step 3b of `rrStage3Code`, setting `rVal := 0` and clearing `D` and `pts` flags. -/
private theorem rrStage3_clearFlags {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s d7 : Data 23}
    (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hD : Block.HoldsList dPtr D mem0) (hD_lt : ∀ x ∈ D, x < S.adj.length)
    (hD_out : dPtr + D.length ≤ st ∨ (stateEnd st S.adj.length capE ≤ dPtr ∧ dPtr + D.length ≤ fr))
    (hPts : Block.HoldsList ptsPtr pts mem0) (hPts_lt : ∀ x ∈ pts, x < S.adj.length)
    (hPts_out : ptsPtr + pts.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ ptsPtr ∧ ptsPtr + pts.length ≤ fr))
    (hOut7 : ∀ a, a < partBase st S.adj.length ∨ partBase st S.adj.length + S.adj.length ≤ a →
      d7.mem a = s.mem a)
    (hd7St : d7.regs rSt = st) (hd7Fr : d7.regs rFr = fr)
    (hd7DPtr : d7.regs rDPtr = dPtr) (hd7DLen : d7.regs rDLen = D.length)
    (hd7PtsPtr : d7.regs rPtsPtr = ptsPtr) (hd7PtsLen : d7.regs rPtsLen = pts.length)
    (hfit : Fits w (fr + S.adj.length)) :
    ∃ d8 d9 d10,
      ExecWithin w (ram[ rVal ← #0 ] : Code .standard 23) d7 d8 1 ∧
      ExecWithin w (setFlagsCode.rename fRRSetD) d8 d9 (7 * D.length + 4) ∧
      ExecWithin w (setFlagsCode.rename fRRSetPts) d9 d10 (7 * pts.length + 4) ∧
      (∀ a < fr, d10.mem a = d7.mem a) ∧
      (∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → d10.mem a = mem0 a) ∧
      d10.regs rSt = st ∧ d10.regs rFr = fr := by
  have hfr_st := hS.state_end_le
  have hse : st ≤ stateEnd st S.adj.length capE := by dsimp only [stateEnd]; omega
  have hD_lt_fr : dPtr + D.length ≤ fr := by rcases hD_out with h1 | ⟨_, h2⟩ <;> omega
  have hPts_lt_fr : ptsPtr + pts.length ≤ fr := by
    dsimp only [stateEnd] at hfr_st; rcases hPts_out with h1 | ⟨_, h2⟩ <;> omega
  have hf1 : Fits w 1 := hfit.of_le (by dsimp only [stateEnd] at hfr_st; omega)
  have h7_out_st : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → d7.mem a = s.mem a :=
    fun a ha => hOut7 a (ha.elim
      (fun h1 => Or.inl (by dsimp only [partBase]; omega))
      (fun h2 => Or.inr (by dsimp only [partBase, stateEnd] at h2 ⊢; omega)))
  have hf0 : Fits w 0 := hf1.of_le (by omega)
  let d8 : Data 23 := d7.set rVal 0
  have hd8Exec : ExecWithin w (ram[ rVal ← #0 ] : Code .standard 23) d7 d8 1 :=
    ExecWithin.op (by simp only [Op.eval, Data.put, hf0, ↓reduceIte]; rfl)
  have hD8 : Block.HoldsList dPtr D d8.mem := hD.frame fun a ha1 ha2 =>
    (h7_out_st a (by rcases hD_out with h1 | ⟨h2, _⟩ <;> omega)).trans
      (hP2.mem_out a (hD_out.elim (fun h1 => Or.inl (by omega))
        (fun ⟨h2, h3⟩ => Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have hd8Fr : d8.regs rFr = fr := by dsimp only [d8]; wram_simp [hd7Fr]
  have hd8DPtr : d8.regs rDPtr = dPtr := by dsimp only [d8]; wram_simp [hd7DPtr]
  have hd8DLen : d8.regs rDLen = D.length := by dsimp only [d8]; wram_simp [hd7DLen]
  have hd8Val : d8.regs rVal = 0 := by dsimp only [d8]; wram_simp
  have hSF_D := setFlagsCode_spec (s := d8.comap fRRSetD) (val := 0) hD8 hD_lt (Or.inl hD_lt_fr)
    hfit (hfit.of_le (by omega)) hf1 hd8Fr hd8DPtr hd8DLen hd8Val
  obtain ⟨d9, hd9Exec, ⟨hFlag9, hOut9, hd9Fr, _, _, hd9Val⟩, hd9Frame⟩ :=
    ExecWithin.rename_post fRRSetD_inj hSF_D
  have hPts9 : Block.HoldsList ptsPtr pts d9.mem := hPts.frame fun a ha1 ha2 =>
    (hOut9 a (Or.inl (by omega))).trans
      ((h7_out_st a (by rcases hPts_out with h1 | ⟨h2, _⟩ <;> omega)).trans
        (hP2.mem_out a (hPts_out.elim (fun h1 => Or.inl (by omega))
          (fun ⟨h2, h3⟩ => Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  have hSF_P := setFlagsCode_spec (s := d9.comap fRRSetPts) hPts9 hPts_lt (Or.inl hPts_lt_fr)
    hfit (hfit.of_le (by omega)) hf1 hd9Fr
    ((hd9Frame rPtsPtr (fRRSetD_ne rPtsPtr (by decide))).trans
      (by dsimp only [d8]; wram_simp [hd7PtsPtr]))
    ((hd9Frame rPtsLen (fRRSetD_ne rPtsLen (by decide))).trans
      (by dsimp only [d8]; wram_simp [hd7PtsLen])) hd9Val
  obtain ⟨d10, hd10Exec, ⟨hFlag10, hOut10, hd10Fr, _, _, _⟩, hd10Frame⟩ :=
    ExecWithin.rename_post fRRSetPts_inj hSF_P
  refine ⟨d8, d9, d10, hd8Exec, hd9Exec, hd10Exec,
    fun a ha => (hOut10 a (Or.inl ha)).trans (hOut9 a (Or.inl ha)),
    rrStage3_clearFlags_outside hS hP2 h7_out_st hFlag9 hOut9 hFlag10 hOut10,
    (hd10Frame rSt (fRRSetPts_ne rSt (by decide))).trans
      ((hd9Frame rSt (fRRSetD_ne rSt (by decide))).trans (by dsimp only [d8]; wram_simp [hd7St])),
    hd10Fr⟩

/-- Helper: `HoldsHeader` for `roundAndRemoveState S D tD pts M`. -/
private theorem rrStage3_holdsHeader {mem0 mem10 : ℕ → ℕ}
    {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (h10_s : ∀ a, a < partBase st S.adj.length → mem10 a = s.mem a) :
    HoldsHeader mem10 st ℓ capE (roundAndRemoveState S D tD pts M) := by
  have hlen_adj : (Algorithm.deleteVertices S.adj (D ++ pts)).length = S.adj.length :=
    deleteVertices_length S.adj (D ++ pts)
  have hhdr : ∀ o < 16, o ≠ 2 → o ≠ 5 → mem10 (st + o) = mem0 (st + o) := fun o ho h2 h5 =>
    (h10_s (st + o) (by dsimp only [partBase]; omega)).trans (hP2.hdr_other_eq o ho h2 h5)
  exact
    { n_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 0 (by decide) (by decide) (by decide)).trans hS.header.n_eq
      limb_width_eq := (hhdr 1 (by decide) (by decide) (by decide)).trans hS.header.limb_width_eq
      alive_len_eq :=
        (h10_s _ (by dsimp only [hdrAliveLen, partBase]; omega)).trans hP2.hdr_alive_len_eq
      alive_ptr_eq := (hhdr 3 (by decide) (by decide) (by decide)).trans hS.header.alive_ptr_eq
      is_alive_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 4 (by decide) (by decide) (by decide)).trans hS.header.is_alive_ptr_eq
      k_eq := by
        dsimp only [roundAndRemoveState]; rw [List.length_map]
        exact (h10_s _ (by dsimp only [hdrK, partBase]; omega)).trans hP2.hdr_k_eq
      term_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 6 (by decide) (by decide) (by decide)).trans hS.header.term_ptr_eq
      is_term_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 7 (by decide) (by decide) (by decide)).trans hS.header.is_term_ptr_eq
      cap_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 8 (by decide) (by decide) (by decide)).trans hS.header.cap_ptr_eq
      wt_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 9 (by decide) (by decide) (by decide)).trans hS.header.wt_ptr_eq
      part_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 10 (by decide) (by decide) (by decide)).trans hS.header.part_ptr_eq
      off_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 11 (by decide) (by decide) (by decide)).trans hS.header.off_ptr_eq
      edge_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 12 (by decide) (by decide) (by decide)).trans hS.header.edge_ptr_eq
      seen_ptr_eq := by
        dsimp only [roundAndRemoveState]; rw [hlen_adj]
        exact (hhdr 13 (by decide) (by decide) (by decide)).trans hS.header.seen_ptr_eq
      cap_edges_eq := (hhdr 15 (by decide) (by decide) (by decide)).trans hS.header.cap_edges_eq }

/-- Helper: length invariance of the partition update fold. -/
private theorem rrPartFold_length (L : List (ℕ × ℕ)) (acc : List ℕ) :
    (L.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) acc).length = acc.length := by
  induction L generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, ih, List.length_set]

/-- Helper: CSR and `seen` array invariants of `roundAndRemoveState` after `rrStage3Code`. -/
private theorem rrStage3_holdsCSRSeen {mem0 mem10 : ℕ → ℕ}
    {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (h10_s : ∀ a, a < partBase st S.adj.length ∨
      (partBase st S.adj.length + S.adj.length ≤ a ∧ a < fr) → mem10 a = s.mem a) :
    HoldsCSR mem10 (offBase st S.adj.length) (edgeBase st S.adj.length)
        (Algorithm.deleteVertices S.adj (D ++ pts)) ∧
      (∀ v < S.adj.length, mem10 (seenBase st S.adj.length + v) ≤ mem10 (st + hdrStamp)) := by
  have hfr_st := hS.state_end_le
  have hlen_adj : (Algorithm.deleteVertices S.adj (D ++ pts)).length = S.adj.length :=
    deleteVertices_length S.adj (D ++ pts)
  refine ⟨hP2.holds_csr.frame
      (fun u hu => h10_s _ (Or.inr ⟨by dsimp only [partBase, offBase]; omega,
        by rw [hlen_adj] at hu; dsimp only [offBase, stateEnd] at hfr_st ⊢; omega⟩))
      (fun p _ => h10_s _ (Or.inr ⟨by dsimp only [partBase, edgeBase]; omega, by
        have := numEdges_deleteVertices_le S.adj (D ++ pts)
        have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega⟩)),
    fun v hv => by
      rw [h10_s _ (Or.inr ⟨by dsimp only [partBase, seenBase]; omega,
        by dsimp only [seenBase, stateEnd] at hfr_st ⊢; omega⟩), hP2.seen_eq v hv,
        (h10_s (st + 14) (Or.inl (by dsimp only [partBase]; omega))).trans
          (hP2.hdr_other_eq 14 (by decide) (by decide) (by decide))]
      exact hS.seen_le v hv⟩

/-- Helper: assemble `HoldsState` for `roundAndRemoveState S D tD pts M` after `rrStage3Code`. -/
private theorem rrStage3_holdsState {mem0 mem7 mem10 : ℕ → ℕ}
    {st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hPart7 : Block.HoldsList (partBase st S.adj.length)
      (M.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) (S.part.set tD tD)) mem7)
    (hOut7 : ∀ a, a < partBase st S.adj.length ∨ partBase st S.adj.length + S.adj.length ≤ a →
      mem7 a = s.mem a)
    (h10_7 : ∀ a < fr, mem10 a = mem7 a)
    (hOut10_st : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → mem10 a = mem0 a) :
    HoldsState mem10 st ℓ capE fr (roundAndRemoveState S D tD pts M) := by
  have hfr_st := hS.state_end_le
  have hAL := hwf.alive_length_le; have hTL := hwf.terminals_length_le
  have hlen_adj : (Algorithm.deleteVertices S.adj (D ++ pts)).length = S.adj.length :=
    deleteVertices_length S.adj (D ++ pts)
  have h10_s : ∀ a, a < partBase st S.adj.length ∨
      (partBase st S.adj.length + S.adj.length ≤ a ∧ a < fr) → mem10 a = s.mem a := fun a ha =>
    (h10_7 a (by
      dsimp only [partBase, stateEnd] at ha hfr_st
      rcases ha with h1 | ⟨_, h2⟩ <;> omega)).trans
      (hOut7 a (ha.elim Or.inl fun h => Or.inr h.left))
  have hkept_len : ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length ≤ S.adj.length := by
    have h1 := List.length_filter_le (·.1 ∉ D) (S.terminals.zip S.capacities)
    rw [List.length_zip, hwf.capacities_len, Nat.min_self] at h1; omega
  obtain ⟨hCSR10, hSeen10⟩ := rrStage3_holdsCSRSeen hS hP2 h10_s
  refine ⟨hS.one_le_limb_width, Nat.le_trans (numEdges_deleteVertices_le _ _) hS.edges_le_cap,
    by dsimp only [roundAndRemoveState]; rw [hlen_adj]; exact hS.state_end_le,
    rrStage3_holdsHeader hS hP2 (fun a ha => h10_s a (Or.inl ha)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by dsimp only [roundAndRemoveState]; rw [hlen_adj]; exact hCSR10,
    fun v hv => by
      dsimp only [roundAndRemoveState] at hv ⊢; rw [hlen_adj] at hv ⊢; exact hSeen10 v hv,
    fun a ha => (hOut10_st a (Or.inr (le_trans hfr_st ha))).trans (hS.zero_above a ha)⟩
  · dsimp only [roundAndRemoveState]
    exact hP2.holds_alive.frame fun a ha1 ha2 => h10_s a (Or.inl (by
      have := List.length_filter_le (· ∉ D ++ pts) S.alive
      dsimp only [aliveBase, partBase] at ha1 ha2 ⊢; omega))
  · intro v hv; dsimp only [roundAndRemoveState] at hv ⊢; rw [hlen_adj] at hv ⊢
    exact (h10_s _ (Or.inl (by dsimp only [isAliveBase, partBase]; omega))).trans
      (hP2.is_alive_eq v hv)
  · dsimp only [roundAndRemoveState]; rw [hlen_adj]
    exact hP2.holds_terms.frame fun a ha1 ha2 => h10_s a (Or.inl (by
      rw [List.length_map] at ha2; dsimp only [termBase, partBase] at ha1 ha2 ⊢; omega))
  · intro v hv; dsimp only [roundAndRemoveState] at hv ⊢; rw [hlen_adj] at hv ⊢
    exact (h10_s _ (Or.inl (by dsimp only [isTermBase, partBase]; omega))).trans
      (hP2.is_term_eq v hv)
  · intro j hj; dsimp only [roundAndRemoveState] at hj ⊢; rw [hlen_adj]
    have hj' : j < ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length := by
      rwa [List.length_map] at hj
    rw [List.getElem_map, h10_s _ (Or.inl (by dsimp only [capPtrBase, partBase]; omega))]
    obtain ⟨hnum, hout⟩ := hP2.holds_caps j hj'
    exact ⟨hnum.frame_of_inside hout hOut10_st, hout⟩
  · intro v hv; dsimp only [roundAndRemoveState] at hv ⊢; rw [hlen_adj]
    have hv_lt : v < S.adj.length := hwf.weights_len ▸ hv
    rw [h10_s _ (Or.inl (by dsimp only [wtPtrBase, partBase]; omega)), hP2.wt_ptr_eq v hv_lt]
    obtain ⟨hnum, hout⟩ := hS.wt v hv; exact ⟨hnum.frame_of_inside hout hOut10_st, hout⟩
  · dsimp only [roundAndRemoveState]; rw [hlen_adj]
    refine hPart7.frame fun a ha1 ha2 => h10_7 a (by
      rw [rrPartFold_length, List.length_set, hwf.part_len] at ha2
      dsimp only [partBase, stateEnd] at ha1 ha2 hfr_st; omega)

/-- Specification of `rrStage3Code`: updates `part`, clears `D` and `pts` flags at `[fr, fr + n)`,
and assembles `HoldsState` for `roundAndRemoveState S D tD pts M`. -/
private theorem rrStage3Code_spec {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {mem0 : ℕ → ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hP2 : RRStage2Post mem0 st ℓ capE fr dPtr tD ptsPtr mFst mSnd S D pts M s)
    (hD : Block.HoldsList dPtr D mem0) (hD_lt : ∀ x ∈ D, x < S.adj.length)
    (hD_out : dPtr + D.length ≤ st ∨ (stateEnd st S.adj.length capE ≤ dPtr ∧ dPtr + D.length ≤ fr))
    (htD : tD < S.adj.length)
    (hPts : Block.HoldsList ptsPtr pts mem0) (hPts_lt : ∀ x ∈ pts, x < S.adj.length)
    (hPts_out : ptsPtr + pts.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ ptsPtr ∧ ptsPtr + pts.length ≤ fr))
    (hMFst : Block.HoldsList mFst (M.map Prod.fst) mem0)
    (hMSnd : Block.HoldsList mSnd (M.map Prod.snd) mem0)
    (hM_lt : ∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length)
    (hMFst_out : mFst + M.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ mFst ∧ mFst + M.length ≤ fr))
    (hMSnd_out : mSnd + M.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ mSnd ∧ mSnd + M.length ≤ fr))
    (hfit : Fits w (fr + S.adj.length)) :
    ∃ y, ExecWithin w rrStage3Code s y (11 * M.length + 7 * D.length + 7 * pts.length + 18) ∧
      HoldsState y.mem st ℓ capE fr (roundAndRemoveState S D tD pts M) ∧
      (∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → y.mem a = mem0 a) ∧
      y.regs rSt = st ∧ y.regs rFr = fr := by
  obtain ⟨d7, hd7Exec, hPart7, hOut7, hd7St, hd7Fr, hd7DPtr, hd7DLen, hd7PtsPtr, hd7PtsLen⟩ :=
    rrStage3_updatePart hwf hS hP2 htD hMFst hMSnd hM_lt hMFst_out hMSnd_out hfit
  obtain ⟨d8, d9, d10, hd8Exec, hd9Exec, hd10Exec, h10_7, hOut10_st, hd10St, hd10Fr⟩ :=
    rrStage3_clearFlags hS hP2 hD hD_lt hD_out hPts hPts_lt hPts_out hOut7
      hd7St hd7Fr hd7DPtr hd7DLen hd7PtsPtr hd7PtsLen hfit
  exact ⟨d10, (hd7Exec.seq (hd8Exec.seq (hd9Exec.seq hd10Exec))).mono (by omega),
    rrStage3_holdsState hwf hS hP2 hPart7 hOut7 h10_7 hOut10_st, hOut10_st, hd10St, hd10Fr⟩

/-- Postcondition of `roundAndRemoveUpdateCode`: memory holds `roundAndRemoveState S D tD pts M`,
memory outside `[st, stateEnd st n capE)` is unchanged, and `rSt`/`rFr` are preserved. -/
structure RoundAndRemoveUpdatePost (st ℓ capE fr tD : ℕ) (S : Algorithm.GLWState)
    (D pts : List ℕ) (M : List (ℕ × ℕ)) (mem₀ : ℕ → ℕ) (y : Data 23) : Prop where
  /-- Updated memory holds `roundAndRemoveState S D tD pts M`. -/
  holdsState : HoldsState y.mem st ℓ capE fr (roundAndRemoveState S D tD pts M)
  /-- Memory outside `[st, stateEnd st n capE)` is unchanged. -/
  mem_out : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → y.mem a = mem₀ a
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Frontier register `rFr` is preserved. -/
  regs_rFr_eq : y.regs rFr = fr

/-- Specification of `roundAndRemoveUpdateCode`: updates a held state at `rSt` to
`roundAndRemoveState S D tD pts M` in `42 * n + 12 * m + 14 * |D| + 14 * |pts| + 11 * |M| + 81`
instructions without advancing `rFr`, preserving every cell outside `[st, stateEnd st n capE)`. -/
theorem roundAndRemoveUpdateCode_spec {w st ℓ capE fr dPtr tD ptsPtr mFst mSnd : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {s : Data 23}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hD : Block.HoldsList dPtr D s.mem) (hD_lt : ∀ x ∈ D, x < S.adj.length)
    (hD_out : dPtr + D.length ≤ st ∨ (stateEnd st S.adj.length capE ≤ dPtr ∧ dPtr + D.length ≤ fr))
    (htD : tD < S.adj.length)
    (hPts : Block.HoldsList ptsPtr pts s.mem) (hPts_lt : ∀ x ∈ pts, x < S.adj.length)
    (hPts_out : ptsPtr + pts.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ ptsPtr ∧ ptsPtr + pts.length ≤ fr))
    (hMFst : Block.HoldsList mFst (M.map Prod.fst) s.mem)
    (hMSnd : Block.HoldsList mSnd (M.map Prod.snd) s.mem)
    (hM_lt : ∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length)
    (hMFst_out : mFst + M.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ mFst ∧ mFst + M.length ≤ fr))
    (hMSnd_out : mSnd + M.length ≤ st ∨
      (stateEnd st S.adj.length capE ≤ mSnd ∧ mSnd + M.length ≤ fr))
    (hfit : Fits w (fr + S.adj.length))
    (hrSt : s.regs rSt = st) (hrFr : s.regs rFr = fr)
    (hrDPtr : s.regs rDPtr = dPtr) (hrDLen : s.regs rDLen = D.length)
    (hrTD : s.regs rTD = tD)
    (hrPtsPtr : s.regs rPtsPtr = ptsPtr) (hrPtsLen : s.regs rPtsLen = pts.length)
    (hrMFst : s.regs rMFst = mFst) (hrMSnd : s.regs rMSnd = mSnd)
    (hrMLen : s.regs rMLen = M.length) :
    ∃ y, ExecWithin w roundAndRemoveUpdateCode s y
        (42 * S.adj.length + 12 * Algorithm.numEdges S.adj +
          14 * D.length + 14 * pts.length + 11 * M.length + 81) ∧
      RoundAndRemoveUpdatePost st ℓ capE fr tD S D pts M s.mem y := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hse : st ≤ stateEnd st S.adj.length capE := by dsimp only [stateEnd]; omega
  have hD_lt_fr : dPtr + D.length ≤ fr := by rcases hD_out with h1 | ⟨_, h2⟩ <;> omega
  obtain ⟨d1, hd1Exec, hP1⟩ := rrStage1Code_spec hwf hS hD hD_lt hD_lt_fr hfit
    hrSt hrFr hrDPtr hrDLen hrTD hrPtsPtr hrPtsLen hrMFst hrMSnd hrMLen
  obtain ⟨d2, hd2Exec, hP2⟩ := rrStage2Code_spec hwf hS hP1 hPts hPts_lt hPts_out hfit
  obtain ⟨d3, hd3Exec, hS3, hOut3, hd3St, hd3Fr⟩ := rrStage3Code_spec hwf hS hP2
    hD hD_lt hD_out htD hPts hPts_lt hPts_out hMFst hMSnd hM_lt hMFst_out hMSnd_out hfit
  have hAL := hwf.alive_length_le
  have hTL := hwf.terminals_length_le
  exact ⟨d3, (hd1Exec.seq (hd2Exec.seq hd3Exec)).mono (by omega), ⟨hS3, hOut3, hd3St, hd3Fr⟩⟩

end RoundAndRemoveUpdate

end Papers.arxiv_2608_30945.RAM.Ops

end
