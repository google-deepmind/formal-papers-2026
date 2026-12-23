/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Ops.DeleteArc
public import Papers.arxiv_2608_30945.RAM.SafeEdge.OracleBounds

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2608_30945.Bridge.Choices

/-!
# Modular phases of the word-RAM safe-edge removal routine

This file defines the register layout, shared callee bank, and nine modular phases of
`safeEdgeProgram F` (Algorithm 4, lines 15–21), together with each phase's execution specification
lemma (`exec_phaseHeaderSec` through `exec_phaseDeleteArc`) and randomness-freedom proof
(`isRandFree_safeEdgeProgram`). `RAM/SafeEdge/Routine.lean` chains these phases to implement
`RAM.Step.SafeEdgeCallee` and `RAM.Step.SafeEdgeCalleeSpec F`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted
open Papers.arxiv_2608_30945.RAM.SplitCost

/-! ## Register layout and shared callee bank -/

/-- Size of the shared callee register bank of `safeEdgeProgram F`. -/
@[expose] def safeBankSize (F : FlowOracle) : ℕ :=
  max 22 (max (Criticality.regs (essCalleeCode F)) (SplitCostFromEss.numRegs F))

/-- Total register count of `safeEdgeProgram F`: 29 caller registers plus the shared callee bank. -/
@[expose] def safeEdgeRegs (F : FlowOracle) : ℕ :=
  29 + safeBankSize F

/-- Input/preserved register: state header address `st`. -/
abbrev rSt (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨0, by unfold safeEdgeRegs; omega⟩
/-- Input/output register: memory frontier `fr`. -/
abbrev rFr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨1, by unfold safeEdgeRegs; omega⟩
/-- Input/preserved register: base address `mPtr` of the saturating matching `M`. -/
abbrev rMatchPtr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨2, by unfold safeEdgeRegs; omega⟩
/-- Caller register: vertex count `n = S.adj.length`. -/
abbrev rN (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨3, by unfold safeEdgeRegs; omega⟩
/-- Caller register: terminal count `k = S.terminals.length`. -/
abbrev rK (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨4, by unfold safeEdgeRegs; omega⟩
/-- Caller register: limb width `ℓ`. -/
abbrev rEll (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨5, by unfold safeEdgeRegs; omega⟩
/-- Caller register: terminal list base `termBase st n`. -/
abbrev rTermPtr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨6, by unfold safeEdgeRegs; omega⟩
/-- Caller register: capacity pointer array base `capPtrBase st n`. -/
abbrev rCapPtr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨7, by unfold safeEdgeRegs; omega⟩
/-- Caller register: weight pointer array base `wtPtrBase st n`. -/
abbrev rWtPtr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨8, by unfold safeEdgeRegs; omega⟩
/-- Caller register: secondary-edge list base `eBase`. -/
abbrev rEBase (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨9, by unfold safeEdgeRegs; omega⟩
/-- Caller register: success flag `ok` from `SecondaryEdges`. -/
abbrev rOk (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨10, by unfold safeEdgeRegs; omega⟩
/-- Caller register: live non-terminal list base `ntBase`. -/
abbrev rNtBase (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨11, by unfold safeEdgeRegs; omega⟩
/-- Caller register: live non-terminal count `ntLen`. -/
abbrev rNtLen (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨12, by unfold safeEdgeRegs; omega⟩
/-- Caller register: essentiality table `essG` base. -/
abbrev rEssG (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨13, by unfold safeEdgeRegs; omega⟩
/-- Caller register: deleted-edge essentiality table `essDel` base. -/
abbrev rEssDel (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨14, by unfold safeEdgeRegs; omega⟩
/-- Caller register: criticality cost table `crt` base. -/
abbrev rCrt (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨15, by unfold safeEdgeRegs; omega⟩
/-- Caller register: table cell count `cells = ntLen * k`. -/
abbrev rCells (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨16, by unfold safeEdgeRegs; omega⟩
/-- Caller register: pre-encoded cost pointer table `numPtr` base. -/
abbrev rNumPtr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨17, by unfold safeEdgeRegs; omega⟩
/-- Caller register: multiword cost pointer matrix `costPtr` base. -/
abbrev rCostPtr (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨18, by unfold safeEdgeRegs; omega⟩
/-- Caller register: essentiality CSR offset array `essOff` base. -/
abbrev rEssOff (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨19, by unfold safeEdgeRegs; omega⟩
/-- Caller register: essentiality CSR target array `essTgt` base. -/
abbrev rEssTgt (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨20, by unfold safeEdgeRegs; omega⟩
/-- Caller register: feasibility flag `feasible` from `SplitCostFromEss`. -/
abbrev rFeas (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨21, by unfold safeEdgeRegs; omega⟩
/-- Caller register: `n * k` positivity matrix `posMat` base. -/
abbrev rPosMat (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨22, by unfold safeEdgeRegs; omega⟩
/-- Caller register: compacted `ntLen * k` positivity table `alphaPos` base. -/
abbrev rAlphaPos (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨23, by unfold safeEdgeRegs; omega⟩
/-- Caller register: safe-edge found flag `found`. -/
abbrev rFound (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨24, by unfold safeEdgeRegs; omega⟩
/-- Caller register: index `safeIdx` of the first safe edge in `E`. -/
abbrev rSafeIdx (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨25, by unfold safeEdgeRegs; omega⟩
/-- Caller register: tail `delA` of the safe edge to delete. -/
abbrev rDelA (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨26, by unfold safeEdgeRegs; omega⟩
/-- Caller register: head `delB` of the safe edge to delete. -/
abbrev rDelB (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨27, by unfold safeEdgeRegs; omega⟩
/-- Caller scratch register `tmp`. -/
abbrev rTmp (F : FlowOracle) : Fin (safeEdgeRegs F) := ⟨28, by unfold safeEdgeRegs; omega⟩

/-- Embeds a callee register of width `m ≤ safeBankSize F` into the disjoint bank `29 ..`. -/
@[expose] def safeBank (F : FlowOracle) {m : ℕ} (hm : m ≤ safeBankSize F) (q : Fin m) :
    Fin (safeEdgeRegs F) :=
  ⟨29 + q.1, by unfold safeEdgeRegs; omega⟩

/-- `safeBank F hm` is injective. -/
private theorem safeBank_injective (F : FlowOracle) {m : ℕ} (hm : m ≤ safeBankSize F) :
    Function.Injective (safeBank F hm) :=
  fun _ _ h => Fin.ext (by simp only [safeBank, Fin.mk.injEq] at h; omega)

/-- Every register in `safeBank F hm` is distinct from every caller register (`< 23`). -/
private theorem safeBank_ne_caller (F : FlowOracle) {m : ℕ} (hm : m ≤ safeBankSize F)
    {r : Fin (safeEdgeRegs F)} (hr : r.1 < 29) (q : Fin m) : safeBank F hm q ≠ r :=
  fun h => by have := congrArg Fin.val h; simp only [safeBank] at this; omega

/-- Any register in the caller slice (`< 23`) is preserved by a routine renamed into `safeBank`. -/
private theorem caller_after_rename (F : FlowOracle) {m : ℕ} (hm : m ≤ safeBankSize F)
    {s₁ s₂ : Data (safeEdgeRegs F)}
    (hframe : ∀ r : Fin (safeEdgeRegs F), (∀ q : Fin m, safeBank F hm q ≠ r) →
      s₂.regs r = s₁.regs r)
    {r : Fin (safeEdgeRegs F)} (hr : r.1 < 29) : s₂.regs r = s₁.regs r :=
  hframe r (safeBank_ne_caller F hm hr)

/-- Helper lifting `a < b` to `(⟨a, ha⟩ : Fin n).1 < b` without depending on `n`. -/
theorem regValLt {n a b : ℕ} {ha : a < n} (h : a < b) : (⟨a, ha⟩ : Fin n).1 < b := h

/-- Helper lifting `a ≠ b` to `(⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩` without depending on `n`. -/
theorem regNe {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Register `r` with `r.val < b` is distinct from register `⟨b, hb⟩`. -/
private theorem ne_of_lt_val {n b : ℕ} {r : Fin n} {hb : b < n} (h : r.1 < b) :
    r ≠ ⟨b, hb⟩ :=
  fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega

/-! ## Sub-programs for the safe-edge pipeline -/

/-- Phase 1: read state header fields and compute secondary edges `E` via `SecondaryEdges`. -/
@[expose] def phaseHeaderSec (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 22) (by unfold safeBankSize; omega)
  let st := rSt F; let fr := rFr F; let mp := rMatchPtr F
  let n := rN F; let k := rK F; let ell := rEll F
  let tp := rTermPtr F; let cp := rCapPtr F; let wp := rWtPtr F
  let eb := rEBase F; let ok := rOk F; let tmp := rTmp F
  let bSt := b SecondaryEdges.rSt; let bMb := b SecondaryEdges.rMBase
  let bMl := b SecondaryEdges.rMLen; let bFr := b SecondaryEdges.rFr
  let bEb := b SecondaryEdges.rEBase; let bOk := b SecondaryEdges.rOk
  ram[
    n ← *st;
    tmp ← #1; tmp ← st + tmp; ell ← *tmp;
    tmp ← #5; tmp ← st + tmp; k ← *tmp;
    tmp ← #6; tmp ← st + tmp; tp ← *tmp;
    tmp ← #8; tmp ← st + tmp; cp ← *tmp;
    tmp ← #9; tmp ← st + tmp; wp ← *tmp;
    bSt ← st; bMb ← mp; bMl ← k; bFr ← fr;
    ⟪SecondaryEdges.program.rename b⟫;
    eb ← bEb; ok ← bOk; fr ← bFr ]

/-- Phase 2: run `Criticality (essCalleeCode F)` and compute `cells = ntLen * k`. -/
@[expose] def phaseCrit (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := Criticality.regs (essCalleeCode F)) (by unfold safeBankSize; omega)
  let st := rSt F; let eb := rEBase F; let k := rK F; let fr := rFr F
  let ntb := rNtBase F; let ntl := rNtLen F; let eg := rEssG F
  let ed := rEssDel F; let crt := rCrt F; let cells := rCells F
  let bSt := b Criticality.rSt; let bEb := b Criticality.rEBase
  let bEl := b Criticality.rELen; let bFr := b Criticality.rFr
  let bNtb := b Criticality.rNtBase; let bNtl := b Criticality.rNtLen
  let bEg := b Criticality.rEssG; let bEd := b Criticality.rEssDel
  let bCrt := b Criticality.rCrt
  ram[
    bSt ← st; bEb ← eb; bEl ← k; bFr ← fr;
    ⟪(Criticality.program (essCalleeCode F)).rename b⟫;
    ntb ← bNtb; ntl ← bNtl; eg ← bEg; ed ← bEd; crt ← bCrt; fr ← bFr;
    cells ← ntl * k ]

/-- Phase 3a: pre-encode costs `0 .. k` in base `2 ^ ℓ` via `PreEncodeRange`. -/
@[expose] def phasePreEncode (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 16) (by unfold safeBankSize; omega)
  let k := rK F; let ell := rEll F; let fr := rFr F; let np := rNumPtr F
  let bMv := b PreEncodeRange.rMaxVal; let bEll := b PreEncodeRange.rEll
  let bFr := b PreEncodeRange.rFr; let bNp := b PreEncodeRange.rNumPtr
  ram[
    bMv ← k; bEll ← ell; bFr ← fr;
    ⟪PreEncodeRange.program.rename b⟫;
    np ← bNp; fr ← bFr ]

/-- Phase 3b: populate the `n × k` multiword cost pointer table via `FillCostPtrs`. -/
@[expose] def phaseFillCost (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 16) (by unfold safeBankSize; omega)
  let n := rN F; let k := rK F; let ntb := rNtBase F; let ntl := rNtLen F
  let crt := rCrt F; let np := rNumPtr F; let fr := rFr F; let cp := rCostPtr F
  let bN := b FillCostPtrs.rN; let bK := b FillCostPtrs.rK
  let bNtb := b FillCostPtrs.rNtBase; let bNtl := b FillCostPtrs.rNtLen
  let bCrt := b FillCostPtrs.rCrt; let bNp := b FillCostPtrs.rNumPtr
  let bFr := b FillCostPtrs.rFr; let bCp := b FillCostPtrs.rCostPtr
  ram[
    bN ← n; bK ← k; bNtb ← ntb; bNtl ← ntl; bCrt ← crt; bNp ← np; bFr ← fr;
    ⟪FillCostPtrs.program.rename b⟫;
    cp ← bCp; fr ← bFr ]

/-- Phase 3c: convert the essentiality table `essG` into CSR format via `EssTableToCSR`. -/
@[expose] def phaseEssCSR (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 16) (by unfold safeBankSize; omega)
  let k := rK F; let ntl := rNtLen F; let tp := rTermPtr F; let eg := rEssG F
  let fr := rFr F; let eo := rEssOff F; let et := rEssTgt F
  let bK := b EssTableToCSR.rK; let bNtl := b EssTableToCSR.rNtLen
  let bTp := b EssTableToCSR.rTermPtr; let bEg := b EssTableToCSR.rEssG
  let bFr := b EssTableToCSR.rFr; let bEo := b EssTableToCSR.rEssOff
  let bEt := b EssTableToCSR.rEssTgt
  ram[
    bK ← k; bNtl ← ntl; bTp ← tp; bEg ← eg; bFr ← fr;
    ⟪EssTableToCSR.program.rename b⟫;
    eo ← bEo; et ← bEt; fr ← bFr ]

/-- Phase 4 input copy for `SplitCostFromEss.program F`. -/
@[expose] def phaseSplitIn (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega)
  let n := rN F; let k := rK F; let ell := rEll F; let ntl := rNtLen F
  let ntb := rNtBase F; let tp := rTermPtr F; let eo := rEssOff F; let et := rEssTgt F
  let cp := rCapPtr F; let wp := rWtPtr F; let cs := rCostPtr F; let fr := rFr F
  let bN := b (SplitCostFromEss.nReg F); let bK := b (SplitCostFromEss.kReg F)
  let bEll := b (SplitCostFromEss.ell F); let bPl := b (SplitCostFromEss.psLen F)
  let bPa := b (SplitCostFromEss.psAddr F); let bTa := b (SplitCostFromEss.tsAddr F)
  let bEo := b (SplitCostFromEss.essOff F); let bEt := b (SplitCostFromEss.essTgt F)
  let bCp := b (SplitCostFromEss.capPtr F); let bWp := b (SplitCostFromEss.wtPtr F)
  let bCs := b (SplitCostFromEss.costPtr F); let bFr := b (SplitCostFromEss.fr F)
  ram[
    bN ← n; bK ← k; bEll ← ell; bPl ← ntl; bPa ← ntb; bTa ← tp;
    bEo ← eo; bEt ← et; bCp ← cp; bWp ← wp; bCs ← cs; bFr ← fr ]

/-- Phase 4 output copy from `SplitCostFromEss.program F`. -/
@[expose] def phaseSplitOut (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega)
  let feas := rFeas F; let pm := rPosMat F; let fr := rFr F
  let bFeas := b (SplitCostFromEss.feasible F)
  let bPm := b (SplitCostFromEss.posAddr F)
  let bFr := b (SplitCostFromEss.fr F)
  ram[ feas ← bFeas; pm ← bPm; fr ← bFr ]

/-- Phase 4: solve minimum-cost split-assignment via `SplitCostFromEss.program F`. -/
@[expose] def phaseSplit (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega)
  ram[
    ⟪phaseSplitIn F⟫;
    ⟪(SplitCostFromEss.program F).rename b⟫;
    ⟪phaseSplitOut F⟫ ]

/-- Phase 5a: compact `n × k` positivity matrix `posMat` into `nt × k` table `alphaPos`. -/
@[expose] def phaseExtractPos (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 16) (by unfold safeBankSize; omega)
  let k := rK F; let ntb := rNtBase F; let ntl := rNtLen F
  let pm := rPosMat F; let fr := rFr F; let ap := rAlphaPos F
  let bK := b ExtractPosTable.rK; let bNtb := b ExtractPosTable.rNtBase
  let bNtl := b ExtractPosTable.rNtLen; let bPm := b ExtractPosTable.rPosMat
  let bFr := b ExtractPosTable.rFr; let bAp := b ExtractPosTable.rAlphaPos
  ram[
    bK ← k; bNtb ← ntb; bNtl ← ntl; bPm ← pm; bFr ← fr;
    ⟪ExtractPosTable.program.rename b⟫;
    ap ← bAp; fr ← bFr ]

/-- Phase 5b: scan `E` for the first safe edge via `FindSafeEdge`. -/
@[expose] def phaseFindSafe (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 16) (by unfold safeBankSize; omega)
  let k := rK F; let cells := rCells F; let eg := rEssG F; let ed := rEssDel F
  let ap := rAlphaPos F; let found := rFound F; let sIdx := rSafeIdx F
  let bEl := b FindSafeEdge.rELen; let bCells := b FindSafeEdge.rCells
  let bEg := b FindSafeEdge.rEssG; let bEd := b FindSafeEdge.rEssDel
  let bAp := b FindSafeEdge.rAlphaPos; let bFound := b FindSafeEdge.rFound
  let bIdx := b FindSafeEdge.rSafeIdx
  ram[
    bEl ← k; bCells ← cells; bEg ← eg; bEd ← ed; bAp ← ap;
    ⟪FindSafeEdge.program.rename b⟫;
    found ← bFound; sIdx ← bIdx ]

/-- Phase 5c: load `(delA, delB) = E[safeIdx]` and delete all arcs `(delA, delB)` in place via
`Ops.deleteArcCode`. -/
@[expose] def phaseDeleteArc (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  let b := safeBank F (m := 14) (by unfold safeBankSize; omega)
  let st := rSt F; let eb := rEBase F; let sIdx := rSafeIdx F
  let da := rDelA F; let db := rDelB F; let tmp := rTmp F
  let bSt := b Ops.DeleteArcReg.rSt
  let bA := b Ops.DeleteArcReg.rA
  let bB := b Ops.DeleteArcReg.rB
  ram[
    tmp ← #2;
    tmp ← sIdx * tmp;
    tmp ← eb + tmp;
    da ← *tmp;
    db ← #1;
    tmp ← tmp + db;
    db ← *tmp;
    bSt ← st; bA ← da; bB ← db;
    ⟪Ops.deleteArcCode.rename b⟫ ]

/-- Full word-RAM routine implementing Algorithm 4, lines 15–21 (`removeSafeEdgeWith`). -/
@[expose] def safeEdgeProgram (F : FlowOracle) : Code .standard (safeEdgeRegs F) :=
  ram[
    ⟪phaseHeaderSec F⟫;
    ⟪phaseCrit F⟫;
    ⟪phasePreEncode F⟫;
    ⟪phaseFillCost F⟫;
    ⟪phaseEssCSR F⟫;
    ⟪phaseSplit F⟫;
    ⟪phaseExtractPos F⟫;
    ⟪phaseFindSafe F⟫;
    ⟪phaseDeleteArc F⟫ ]

/-- `safeEdgeProgram F` contains no `rand` instruction. -/
theorem isRandFree_safeEdgeProgram (F : FlowOracle) : (safeEdgeProgram F).IsRandFree := by
  have hrf_crit : (Criticality.program (essCalleeCode F)).IsRandFree := by
    rw [criticality_program_essCalleeCode_eq F]
    exact Criticality.isRandFree (essCalleeSpec F).isRandFree
  unfold safeEdgeProgram phaseHeaderSec phaseCrit phasePreEncode phaseFillCost phaseEssCSR
    phaseSplit phaseSplitIn phaseSplitOut phaseExtractPos phaseFindSafe phaseDeleteArc
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, isRandFree_rename SecondaryEdges.isRandFree, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, isRandFree_rename hrf_crit, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, isRandFree_rename PreEncodeRange.isRandFree, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename FillCostPtrs.isRandFree, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename EssTableToCSR.isRandFree, trivial, trivial, trivial⟩,
    ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩, isRandFree_rename (SplitCostFromEss.isRandFree F),
      ⟨trivial, trivial, trivial⟩⟩,
    ⟨trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename ExtractPosTable.isRandFree, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename FindSafeEdge.isRandFree, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename Ops.isRandFree_deleteArcCode⟩⟩

/-! ## Framing and combinatorics helpers -/

/-- Frame rule for `HoldsMultiCosts` under memory writes at or above `fr`. -/
theorem holdsMultiCosts_frame {mem mem' : ℕ → ℕ} {costPtr n k ℓ fr fr' : ℕ}
    {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ}
    (h : HoldsMultiCosts mem costPtr n k ℓ fr ps ts ess crt) (hfr : fr ≤ fr')
    (heq : ∀ p < fr, mem' p = mem p) :
    HoldsMultiCosts mem' costPtr n k ℓ fr' ps ts ess crt where
  arr_le := h.arr_le.trans hfr
  at_ess v hv hvlt i hi hik ht := by
    have hidx : v * k + i < n * k := by
      have h1 : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k hvlt
      rw [Nat.add_mul, one_mul] at h1; omega
    have hptr : mem' (costPtr + v * k + i) = mem (costPtr + v * k + i) :=
      heq _ (by have := h.arr_le; omega)
    obtain ⟨hnum, hle⟩ := h.at_ess v hv hvlt i hi hik ht
    rw [hptr]
    exact ⟨hnum.frame fun p _ hp => heq p (lt_of_lt_of_le hp hle), hle.trans hfr⟩

/-- `SplitCostNetValid` holds for the live graph of any `IsValidWState S` with
`essFn S.terminals P`. -/
private theorem splitCostNetValid_live {S : Algorithm.GLWState} (hS : IsValidWState S)
    (P : ℕ → ℕ → Bool) :
    SplitCostNetValid S.adj.length S.nonterminals S.terminals S.capacities
      (EssTableToCSR.essFn S.terminals P) where
  ps_nodup := hS.alive_nodup.filter _
  ts_nodup := hS.terminals_nodup
  disj := fun v hv ht => by
    have hnt : v ∉ S.terminals := decide_eq_true_iff.mp (List.mem_filter.mp hv).2
    exact hnt ht
  ps_lt := fun v hv => hS.alive_lt v (List.mem_filter.mp hv).1
  ts_lt := fun t ht => hS.alive_lt t (hS.terminals_subset t ht)
  caps_length := hS.capacities_length
  ess_nodup := fun _ _ => hS.terminals_nodup.filter _
  ess_subset := fun _ _ _ ht => (List.mem_filter.mp ht).1

/-! ## Modular phase execution theorems -/

/-- Helper: invokes `SecondaryEdges.program.rename` on staged state `a` inside `phaseHeaderSec`. -/
private theorem exec_phaseHeaderSec_call (F : FlowOracle) {w st ℓ capE mPtr fr : ℕ}
    {S : Algorithm.GLWState} {M E : List (ℕ × ℕ)} {x a : Data (safeEdgeRegs F)}
    (hState : HoldsState x.mem st ℓ capE fr S)
    (hM_pairs : HoldsPairs x.mem mPtr M) (hM_le : mPtr + 2 * M.length ≤ fr)
    (hE : Algorithm.secondaryEdges S.adj M = some E)
    (hfit : Fits w (fr + 2 * E.length)) (ha_mem : a.mem = x.mem)
    (hb_st : a.regs (safeBank F (m := 22) (by unfold safeBankSize; omega) SecondaryEdges.rSt) = st)
    (hb_mb : a.regs (safeBank F (m := 22) (by unfold safeBankSize; omega) SecondaryEdges.rMBase) =
      mPtr)
    (hb_ml : a.regs (safeBank F (m := 22) (by unfold safeBankSize; omega) SecondaryEdges.rMLen) =
      M.length)
    (hb_fr : a.regs (safeBank F (m := 22) (by unfold safeBankSize; omega) SecondaryEdges.rFr) =
      fr) :
    let b := safeBank F (m := 22) (by unfold safeBankSize; omega)
    ∃ z, ExecWithin w (SecondaryEdges.program.rename b) a z (SecondaryEdges.timeBound S.adj M) ∧
      (∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = a.regs r) ∧
      z.regs (b SecondaryEdges.rEBase) = fr ∧ z.regs (b SecondaryEdges.rOk) = 1 ∧
      z.regs (b SecondaryEdges.rFr) = fr + 2 * E.length ∧
      HoldsPairs z.mem fr E ∧ MemUnchangedOutside x.mem z.mem fr (fr + 2 * E.length) ∧
      ZeroAbove z.mem (fr + 2 * E.length) := by
  intro b
  have hE_len : E.length = M.length := secondaryEdges_eq_some_length hE
  obtain ⟨y_s, he_s, hspec_s⟩ := SecondaryEdges.exec (st := st) (ℓ := ℓ) (capE := capE)
    (mBase := mPtr) (a.comap b)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, hb_fr]; exact hState)
    (by rw [Data.comap_mem, ha_mem]; exact hM_pairs)
    (by rw [Data.comap_regs, hb_fr]; exact hM_le) hb_st hb_mb hb_ml
    (by rw [Data.comap_regs, hb_fr, ← hE_len]; exact hfit)
  obtain ⟨z, hz_ex, hz_eq, hz_reg⟩ := ExecWithin.rename_post
    (safeBank_injective F (m := 22) (by unfold safeBankSize; omega))
    (Q := fun z => z = y_s) ⟨y_s, he_s, rfl⟩
  have hz_mem : z.mem = y_s.mem := congrArg Data.mem hz_eq
  have hget : ∀ q : Fin 22, z.regs (b q) = y_s.regs q := fun q => by rw [← hz_eq]; rfl
  have ⟨hz_ok, hz_pairs⟩ : z.regs (b SecondaryEdges.rOk) = 1 ∧ HoldsPairs z.mem fr E := by
    rcases hspec_s.result with ⟨hno, _⟩ | ⟨E', hE', hok, _, hps⟩
    · rw [hE] at hno; cases hno
    · rw [hE] at hE'; obtain rfl := Option.some.inj hE'
      exact ⟨(hget _).trans hok, by
        rw [hz_mem]; rw [hspec_s.eBase_eq, Data.comap_regs, hb_fr] at hps; exact hps⟩
  refine ⟨z, hz_ex, fun r hr => caller_after_rename F _ hz_reg hr,
    (hget _).trans (by
      have h1 := hspec_s.eBase_eq; rw [Data.comap_regs] at h1; exact h1.trans hb_fr), hz_ok,
    (hget _).trans (by
      have h1 := hspec_s.fr_eq; rw [Data.comap_regs, ← hE_len] at h1
      exact h1.trans (congrArg (· + 2 * E.length) hb_fr)),
    hz_pairs, ?_, ?_⟩
  · have h1 := hspec_s.frame
    rw [Data.comap_mem, ha_mem, Data.comap_regs, hb_fr, hspec_s.fr_eq, Data.comap_regs, hb_fr,
      ← hE_len] at h1
    rw [hz_mem]; exact h1
  · have h1 := hspec_s.zero; rw [hspec_s.fr_eq, Data.comap_regs, hb_fr, ← hE_len] at h1
    rw [hz_mem]; exact h1

/-- Postcondition of `phaseHeaderSec`: header fields and secondary edges `E` are loaded and stored
at `fr`, advancing `rFr` to `fr + 2 * E.length`. -/
structure PhaseHeaderSecPost (F : FlowOracle) (st ℓ capE mPtr fr : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (mem₀ : ℕ → ℕ) (y : Data (safeEdgeRegs F)) : Prop where
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs (rSt F) = st
  /-- Matching pointer register `rMatchPtr` is preserved. -/
  regs_rMatchPtr_eq : y.regs (rMatchPtr F) = mPtr
  /-- Vertex count register `rN` holds `S.adj.length`. -/
  regs_rN_eq : y.regs (rN F) = S.adj.length
  /-- Terminal count register `rK` holds `S.terminals.length`. -/
  regs_rK_eq : y.regs (rK F) = S.terminals.length
  /-- Limb-width register `rEll` holds `ℓ`. -/
  regs_rEll_eq : y.regs (rEll F) = ℓ
  /-- Terminal array pointer register `rTermPtr` holds `termBase st n`. -/
  regs_rTermPtr_eq : y.regs (rTermPtr F) = termBase st S.adj.length
  /-- Capacity pointer array register `rCapPtr` holds `capPtrBase st n`. -/
  regs_rCapPtr_eq : y.regs (rCapPtr F) = capPtrBase st S.adj.length
  /-- Weight pointer array register `rWtPtr` holds `wtPtrBase st n`. -/
  regs_rWtPtr_eq : y.regs (rWtPtr F) = wtPtrBase st S.adj.length
  /-- Secondary-edges base register `rEBase` holds `fr`. -/
  regs_rEBase_eq : y.regs (rEBase F) = fr
  /-- Status register `rOk` equals `1`. -/
  regs_rOk_eq : y.regs (rOk F) = 1
  /-- Frontier register `rFr` advances to `fr + 2 * E.length`. -/
  regs_rFr_eq : y.regs (rFr F) = fr + 2 * E.length
  /-- State `S` remains held at frontier `fr + 2 * E.length`. -/
  holdsState : HoldsState y.mem st ℓ capE (fr + 2 * E.length) S
  /-- Secondary edges `E` are stored as pairs at `fr`. -/
  holdsPairs : HoldsPairs y.mem fr E
  /-- Memory outside `[fr, fr + 2 * E.length)` is unchanged. -/
  frame : MemUnchangedOutside mem₀ y.mem fr (fr + 2 * E.length)

/-- Phase 1 execution: reads header fields and computes secondary edges `E`. -/
theorem exec_phaseHeaderSec (F : FlowOracle) {w st ℓ capE mPtr fr : ℕ}
    {S : Algorithm.GLWState} {M E : List (ℕ × ℕ)} (x : Data (safeEdgeRegs F))
    (hwf : StateWellFormed S) (hState : HoldsState x.mem st ℓ capE fr S)
    (hM_pairs : HoldsPairs x.mem mPtr M) (hM_le : mPtr + 2 * M.length ≤ fr)
    (hM_len : M.length = S.terminals.length) (hE : Algorithm.secondaryEdges S.adj M = some E)
    (hrSt : x.regs (rSt F) = st) (hrFr : x.regs (rFr F) = fr) (hrMPtr : x.regs (rMatchPtr F) = mPtr)
    (hfit : Fits w (fr + 2 * E.length)) :
    ∃ y, ExecWithin w (phaseHeaderSec F) x y (23 + SecondaryEdges.timeBound S.adj M) ∧
      PhaseHeaderSecPost F st ℓ capE mPtr fr S E x.mem y := by
  have hse : stateEnd st S.adj.length capE ≤ fr := hState.state_end_le
  have hf9 : Fits w 9 := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfst9 : Fits w (st + 9) := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hN : x.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hState.header.n_eq
  refine WP.exists_execWithin ?_; unfold phaseHeaderSec
  wram_exec [hrSt, hrFr, hrMPtr, hN, hState.header.limb_width_eq, hState.header.k_eq,
    hState.header.term_ptr_eq,
    hState.header.cap_ptr_eq, hState.header.wt_ptr_eq,
    hf9.of_le (u := 1) (by omega), hf9.of_le (u := 5) (by omega), hf9.of_le (u := 6) (by omega),
    hf9.of_le (u := 8) (by omega), hf9, hfst9.of_le (u := st + 1) (by omega),
    hfst9.of_le (u := st + 5) (by omega), hfst9.of_le (u := st + 6) (by omega),
    hfst9.of_le (u := st + 8) (by omega), hfst9]
  refine WP.name fun a ha => ?_
  have hcall := exec_phaseHeaderSec_call F (x := x) (a := a) hState hM_pairs hM_le hE hfit
    (by rw [ha]; rfl) (by rw [ha]; wram_simp [hrSt]) (by rw [ha]; wram_simp [hrMPtr])
    (by rw [ha]; wram_simp [hM_len]) (by rw [ha]; wram_simp [hrFr])
  refine WP.of_spec hcall fun z ⟨hz_low, hz_eb, hz_ok, hz_fr, hz_pairs, hframe_z, hzero_z⟩ => ?_
  wram_exec [hz_eb, hz_ok, hz_fr]
  exact ⟨by wram_simp [hz_low (rSt F) (regValLt (by decide)), ha, hrSt],
    by wram_simp [hz_low (rMatchPtr F) (regValLt (by decide)), ha, hrMPtr],
    by wram_simp [hz_low (rN F) (regValLt (by decide)), ha],
    by wram_simp [hz_low (rK F) (regValLt (by decide)), ha],
    by wram_simp [hz_low (rEll F) (regValLt (by decide)), ha],
    by wram_simp [hz_low (rTermPtr F) (regValLt (by decide)), ha],
    by wram_simp [hz_low (rCapPtr F) (regValLt (by decide)), ha],
    by wram_simp [hz_low (rWtPtr F) (regValLt (by decide)), ha],
    by wram_simp, by wram_simp, by wram_simp,
    hState.frame_above_fr hwf (by omega) (fun p hp => hframe_z.eq_of_lt hp) hzero_z,
    hz_pairs, hframe_z⟩

/-- Helper: `Criticality.regs (essCalleeCode F)` fits in `safeBankSize F`. -/
private theorem crit_le_safeBankSize (F : FlowOracle) :
    Criticality.regs (essCalleeCode F) ≤ safeBankSize F := by unfold safeBankSize; omega

/-- Helper: invokes `Criticality.program (essCallee F)` in `safeBank` on staged state `a`. -/
private theorem exec_phaseCrit_call (F : FlowOracle) {w st ℓ capE eBase f₁ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {x a : Data (safeEdgeRegs F)}
    (hw : 2 ≤ w) (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hState : HoldsState x.mem st ℓ capE f₁ S)
    (hE_pairs : HoldsPairs x.mem eBase E) (hE_le : eBase + 2 * E.length ≤ f₁)
    (hfit : Fits w (f₁ + critMemBound (essCallee F) S E))
    (ha_mem : a.mem = x.mem) (ha_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → a.regs r = x.regs r)
    (hb_st : a.regs (safeBank F (m := Criticality.regs (essCalleeCode F))
      (crit_le_safeBankSize F) Criticality.rSt) = st)
    (hb_eb : a.regs (safeBank F (m := Criticality.regs (essCalleeCode F))
      (crit_le_safeBankSize F) Criticality.rEBase) = eBase)
    (hb_el : a.regs (safeBank F (m := Criticality.regs (essCalleeCode F))
      (crit_le_safeBankSize F) Criticality.rELen) = E.length)
    (hb_fr : a.regs (safeBank F (m := Criticality.regs (essCalleeCode F))
      (crit_le_safeBankSize F) Criticality.rFr) = f₁) :
    let b := safeBank F (m := Criticality.regs (essCalleeCode F)) (crit_le_safeBankSize F)
    ∃ z, ExecWithin w ((Criticality.program (essCallee F)).rename b) a z
        (critTimeBound (essCallee F) S E) ∧
      (∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r) ∧
      ∃ x_c y_c : Data (Criticality.regs (essCallee F)),
        x_c.mem = x.mem ∧ x_c.regs Criticality.rFr = f₁ ∧
        z.mem = y_c.mem ∧ (∀ q, z.regs (b q) = y_c.regs q) ∧
        Criticality.Spec (essCallee F) x_c y_c S E := by
  intro b
  let x_c : Data (Criticality.regs (essCallee F)) := a.comap b
  obtain ⟨y_c, he_c, hspec_c⟩ := Criticality.exec (st := st) (ℓ := ℓ) (capE := capE)
    (eBase := eBase) x_c (essCalleeSpec F) hw hwf hV
    (by rw [show x_c.mem = x.mem from ha_mem, show x_c.regs Criticality.rFr = f₁ from hb_fr]
        exact hState)
    (by rw [show x_c.mem = x.mem from ha_mem]; exact hE_pairs)
    (by rw [show x_c.regs Criticality.rFr = f₁ from hb_fr]; exact hE_le) hb_st hb_eb hb_el
    (by rw [show x_c.regs Criticality.rFr = f₁ from hb_fr]; exact hfit)
  obtain ⟨z, hz_ex, hz_eq, hz_reg⟩ := ExecWithin.rename_post
    (safeBank_injective F (m := Criticality.regs (essCalleeCode F)) (crit_le_safeBankSize F))
    (Q := fun z => z = y_c) ⟨y_c, he_c, rfl⟩
  exact ⟨z, hz_ex, fun r hr => (caller_after_rename F _ hz_reg hr).trans (ha_low r hr),
    x_c, y_c, ha_mem, hb_fr, congrArg Data.mem hz_eq, fun q => by rw [← hz_eq]; rfl, hspec_c⟩

/-- Postcondition of `phaseCrit`: criticality tables and non-terminals list are computed above `f₁`,
low caller registers are preserved, and `S` and `E` remain valid. -/
structure PhaseCritPost (F : FlowOracle) (st ℓ capE eBase f₁ : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Caller registers `< 11` other than `rFr` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 11 → r ≠ rFr F → y.regs r = x.regs r
  /-- Frontier does not decrease. -/
  fr_ge : f₁ ≤ y.regs (rFr F)
  /-- Frontier stays within `f₁ + critMemBound (essCallee F) S E`. -/
  fr_le : y.regs (rFr F) ≤ f₁ + critMemBound (essCallee F) S E
  /-- Non-terminal count register `rNtLen` holds `S.nonterminals.length`. -/
  regs_rNtLen_eq : y.regs (rNtLen F) = S.nonterminals.length
  /-- Cell count register `rCells` holds `|nonterminals| * |terminals|`. -/
  regs_rCells_eq : y.regs (rCells F) = S.nonterminals.length * S.terminals.length
  /-- Non-terminals array fits below the output frontier. -/
  ntBase_le : y.regs (rNtBase F) + S.nonterminals.length ≤ y.regs (rFr F)
  /-- Essentiality table for `G` fits below the output frontier. -/
  essG_le : y.regs (rEssG F) + S.nonterminals.length * S.terminals.length ≤ y.regs (rFr F)
  /-- Deleted-arc essentiality table fits below the output frontier. -/
  essDel_le : y.regs (rEssDel F) + E.length * (S.nonterminals.length * S.terminals.length) ≤
    y.regs (rFr F)
  /-- Criticality cost table fits below the output frontier. -/
  crt_le : y.regs (rCrt F) + S.nonterminals.length * S.terminals.length ≤ y.regs (rFr F)
  /-- Non-terminals list is stored at `rNtBase`. -/
  holdsNonterms : Block.HoldsList (y.regs (rNtBase F)) S.nonterminals y.mem
  /-- Essentiality table for `G` is stored at `rEssG`. -/
  holdsEssG : HoldsEssTable y.mem (y.regs (rEssG F)) S.nonterminals S.terminals
    (fun v t => Algorithm.isEssential S.adj S.terminals t v)
  /-- Deleted-arc essentiality table is stored at `rEssDel`. -/
  holdsEssDel : HoldsEssDelTable y.mem (y.regs (rEssDel F)) E S.nonterminals S.terminals
    (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v)
  /-- Criticality cost table is stored at `rCrt`. -/
  holdsCrt : HoldsCrtTable y.mem (y.regs (rCrt F)) S.nonterminals S.terminals (S.criticalityCost E)
  /-- State `S` remains held at the output frontier. -/
  holdsState : HoldsState y.mem st ℓ capE (y.regs (rFr F)) S
  /-- Secondary edges `E` remain stored at `eBase`. -/
  holdsPairs : HoldsPairs y.mem eBase E
  /-- Memory outside `[f₁, y.regs (rFr F))` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem f₁ (y.regs (rFr F))

/-- Helper: frontier and table-end bounds extracted from `Criticality.Spec`. -/
private theorem phaseCrit_bounds (F : FlowOracle) {f₁ : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {x_c y_c : Data (Criticality.regs (essCallee F))}
    (hx_fr : x_c.regs Criticality.rFr = f₁)
    (hspec_c : Criticality.Spec (essCallee F) x_c y_c S E) :
    f₁ ≤ y_c.regs Criticality.rFr ∧
    y_c.regs Criticality.rFr ≤ f₁ + critMemBound (essCallee F) S E ∧
    y_c.regs Criticality.rNtBase + S.nonterminals.length ≤ y_c.regs Criticality.rFr ∧
    y_c.regs Criticality.rEssG + S.nonterminals.length * S.terminals.length ≤
      y_c.regs Criticality.rFr ∧
    y_c.regs Criticality.rEssDel + E.length * (S.nonterminals.length * S.terminals.length) ≤
      y_c.regs Criticality.rFr := by
  have hfr_le : y_c.regs Criticality.rFr ≤ f₁ + critMemBound (essCallee F) S E := by
    have h1 := hspec_c.fr_le; rw [hx_fr] at h1; exact h1
  have h1 := hspec_c.nt_base_eq; have h2 := hspec_c.essG_eq; have h3 := hspec_c.essDel_eq
  have h4 := hspec_c.crt_eq; have h5 := hspec_c.crt_le_fr
  rw [hx_fr] at h1
  exact ⟨by omega, hfr_le, by omega, by omega, by omega⟩

/-- Phase 2 execution: runs `Criticality (essCalleeCode F)` and computes `cells`. -/
theorem exec_phaseCrit (F : FlowOracle) {w st ℓ capE eBase f₁ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} (x : Data (safeEdgeRegs F))
    (hw : 2 ≤ w) (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hState : HoldsState x.mem st ℓ capE f₁ S)
    (hE_pairs : HoldsPairs x.mem eBase E) (hE_le : eBase + 2 * E.length ≤ f₁)
    (hE_len : E.length = S.terminals.length)
    (hrSt : x.regs (rSt F) = st) (hrEBase : x.regs (rEBase F) = eBase)
    (hrK : x.regs (rK F) = S.terminals.length) (hrFr : x.regs (rFr F) = f₁)
    (hfit : Fits w (f₁ + critMemBound (essCallee F) S E)) :
    ∃ y, ExecWithin w (phaseCrit F) x y (11 + critTimeBound (essCallee F) S E) ∧
      PhaseCritPost F st ℓ capE eBase f₁ S E x y := by
  refine WP.exists_execWithin ?_; unfold phaseCrit; rw [criticality_program_essCalleeCode_eq F]
  wram_exec [hrSt, hrEBase, hrK, hrFr]
  refine WP.name fun a ha => ?_
  have ha_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → a.regs r = x.regs r := fun r hr => by
    rw [ha]; have hne : ∀ q : Fin (Criticality.regs (essCalleeCode F)), r ≠ safeBank F
      (m := Criticality.regs (essCalleeCode F)) (by unfold safeBankSize; omega) q :=
      fun q h => safeBank_ne_caller F _ hr q h.symm
    simp only [Data.set, Function.update_of_ne (hne _)]
  have ha_fr : a.regs (safeBank F (m := Criticality.regs (essCalleeCode F))
      (crit_le_safeBankSize F) Criticality.rFr) = f₁ := by rw [ha]; wram_simp [hrFr]
  have hcall := exec_phaseCrit_call F (x := x) (a := a) hw hwf hV hState hE_pairs hE_le hfit
    (by rw [ha]; rfl) ha_low (by rw [ha]; wram_simp [hrSt]) (by rw [ha]; wram_simp [hrEBase])
    (by rw [ha]; wram_simp [hrK, hE_len]) ha_fr
  refine WP.of_spec hcall fun z ⟨hz_low, x_c, y_c, hx_mem, hx_fr, hz_mem, hget, hspec_c⟩ => ?_
  obtain ⟨hfr_ge, hfr_le, hnt_le, hessG_le, hessDel_le⟩ := phaseCrit_bounds F hx_fr hspec_c
  have hframe_z : MemUnchangedOutside x.mem z.mem f₁ (y_c.regs Criticality.rFr) := by
    have h1 := hspec_c.frame; rw [hx_mem, hx_fr, ← hz_mem] at h1; exact h1
  wram_exec [(hget Criticality.rNtLen).trans hspec_c.nt_len_eq, hget,
    hz_low (rK F) (regValLt (by decide)), hrK,
    hfit.of_le (u := S.nonterminals.length * S.terminals.length)
      (by have := hspec_c.crt_le_fr; omega)]
  refine ⟨fun r hr hneF => by
      wram_simp [ne_of_lt_val (r := r) (b := 11) (by omega),
        ne_of_lt_val (r := r) (b := 12) (by omega), ne_of_lt_val (r := r) (b := 13) (by omega),
        ne_of_lt_val (r := r) (b := 14) (by omega), ne_of_lt_val (r := r) (b := 15) (by omega),
        ne_of_lt_val (r := r) (b := 16) (by omega), hneF, hz_low r (by omega)],
    by wram_simp; exact hfr_ge, by wram_simp; exact hfr_le, by wram_simp, by wram_simp,
    by wram_simp; exact hnt_le, by wram_simp; exact hessG_le, by wram_simp; exact hessDel_le,
    by wram_simp; exact hspec_c.crt_le_fr,
    by wram_simp [hz_mem]; exact hspec_c.nonterms,
    by wram_simp [hz_mem]; exact hspec_c.holds_essG,
    by wram_simp [hz_mem]; exact hspec_c.holds_essDel,
    by wram_simp [hz_mem]; exact hspec_c.crt,
    by
      wram_simp
      exact hState.frame_above_fr hwf hfr_ge (fun p hp => hframe_z.eq_of_lt hp)
        (hz_mem ▸ hspec_c.zero),
    hE_pairs.frame fun p _ hp => hframe_z.eq_of_lt (by omega),
    by wram_simp; exact hframe_z⟩

/-- Postcondition of `phasePreEncode`: base-`2 ^ ℓ` encodings of `0 .. k` are stored above `f₂`,
low caller registers are preserved, and memory outside `[f₂, rFr)` is framed and zero above. -/
structure PhasePreEncodePost (F : FlowOracle) (k ℓ f₂ : ℕ)
    (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Caller registers `< 17` other than `rFr` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 17 → r ≠ rFr F → y.regs r = x.regs r
  /-- Pre-encoded number pointer table base `rNumPtr` equals `f₂`. -/
  regs_rNumPtr_eq : y.regs (rNumPtr F) = f₂
  /-- Frontier is at least `f₂ + (k + 1)`. -/
  fr_ge : f₂ + (k + 1) ≤ y.regs (rFr F)
  /-- Frontier stays within `f₂ + PreEncodeRange.memBound k`. -/
  fr_le : y.regs (rFr F) ≤ f₂ + PreEncodeRange.memBound k
  /-- Each `val ≤ k` is stored at `y.mem (f₂ + val)` and fits below the output frontier. -/
  holdsNums : ∀ val ≤ k, let a := y.mem (f₂ + val)
    Lib.HoldsNum y.mem a ℓ val ∧ a + (encodeNum ℓ val).length ≤ y.regs (rFr F)
  /-- Memory outside `[f₂, y.regs (rFr F))` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem f₂ (y.regs (rFr F))
  /-- Memory at or above the output frontier is zero. -/
  zero_above : ZeroAbove y.mem (y.regs (rFr F))

/-- Phase 3a execution: pre-encodes costs `0 .. k` in base `2 ^ ℓ`. -/
theorem exec_phasePreEncode (F : FlowOracle) {w k ℓ f₂ : ℕ}
    (x : Data (safeEdgeRegs F)) (hℓ : 1 ≤ ℓ) (hZero : ZeroAbove x.mem f₂)
    (hrK : x.regs (rK F) = k) (hrEll : x.regs (rEll F) = ℓ) (hrFr : x.regs (rFr F) = f₂)
    (hfPow : Fits w (2 ^ ℓ)) (hfit : Fits w (f₂ + PreEncodeRange.memBound k)) :
    ∃ y, ExecWithin w (phasePreEncode F) x y (5 + PreEncodeRange.timeBound k) ∧
      PhasePreEncodePost F k ℓ f₂ x y := by
  refine WP.exists_execWithin ?_
  unfold phasePreEncode
  wram_exec [hrK, hrEll, hrFr]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; rfl
  have hb_inj := safeBank_injective F (m := 16) (by unfold safeBankSize; omega)
  have ha_fr : a.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) PreEncodeRange.rFr) =
      f₂ := by rw [ha]; wram_simp [hrFr]
  obtain ⟨y_p, he_p, hspec_p⟩ := PreEncodeRange.exec (maxVal := k) (ℓ := ℓ)
    (a.comap (safeBank F (m := 16) (by unfold safeBankSize; omega))) hℓ
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr]; exact hZero)
    (by rw [Data.comap_regs, ha]; wram_simp [hrK])
    (by rw [Data.comap_regs, ha]; wram_simp [hrEll])
    hfPow (by rw [Data.comap_regs, ha_fr]; exact hfit)
  have hren := ExecWithin.rename_post hb_inj (Q := fun z => z = y_p) ⟨y_p, he_p, rfl⟩
  refine WP.of_spec hren fun z ⟨hz_eq, hz_reg⟩ => ?_
  have hz_mem : z.mem = y_p.mem := congrArg Data.mem hz_eq
  have hz_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r := fun r hr => by
    rw [caller_after_rename F _ hz_reg hr, ha]
    have hne : ∀ q : Fin 16, r ≠ safeBank F (m := 16) (by unfold safeBankSize; omega) q :=
      fun q h => safeBank_ne_caller F _ hr q h.symm
    simp only [Data.set, Function.update_of_ne (hne _)]
  have hget : ∀ q : Fin 16,
      z.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) q) = y_p.regs q :=
    fun q => by rw [← hz_eq]; rfl
  wram_exec [hget]
  refine ⟨fun r hr hneF => by
      wram_simp [ne_of_lt_val (r := r) (b := 17) (by omega), hneF, hz_low r (by omega)],
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_p.numPtr_eq,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_p.numPtr_le,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_p.fr_le,
    fun val hv => by
      wram_simp [hz_mem]; simpa only [Data.comap_regs, ha_fr] using hspec_p.holdsNum val hv,
    by wram_simp [hz_mem]
       simpa only [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr] using hspec_p.frame,
    by wram_simp [hz_mem]; exact hspec_p.zero_above⟩

/-- Postcondition of `phaseFillCost`: multiword cost pointer table is populated at `f₃`, `rFr`
advances to `f₃ + n * ts.length`, and memory outside is framed and zero above. -/
structure PhaseFillCostPost (F : FlowOracle) (n ℓ f₃ : ℕ) (nt ts : List ℕ)
    (ess : ℕ → List ℕ) (crt : ℕ → ℕ → ℕ) (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Caller registers `< 18` other than `rFr` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 18 → r ≠ rFr F → y.regs r = x.regs r
  /-- Cost pointer table base `rCostPtr` equals `f₃`. -/
  regs_rCostPtr_eq : y.regs (rCostPtr F) = f₃
  /-- Frontier register `rFr` advances to `f₃ + n * ts.length`. -/
  regs_rFr_eq : y.regs (rFr F) = f₃ + n * ts.length
  /-- Multiword cost pointer table holds `crt` for `(nt, ts)`. -/
  holdsCosts : HoldsMultiCosts y.mem f₃ n ts.length ℓ (f₃ + n * ts.length) nt ts ess crt
  /-- Memory outside `[f₃, f₃ + n * ts.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem f₃ (f₃ + n * ts.length)
  /-- Memory at or above `f₃ + n * ts.length` is zero. -/
  zero_above : ZeroAbove y.mem (f₃ + n * ts.length)

/-- Phase 3b execution: populates the `n × k` multiword cost pointer table `HoldsMultiCosts`. -/
theorem exec_phaseFillCost (F : FlowOracle) {w n ℓ ntBase crtBase numPtr f₃ : ℕ}
    {nt ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} (x : Data (safeEdgeRegs F))
    (hNtNd : nt.Nodup) (hNtLt : ∀ v ∈ nt, v < n)
    (hNt : Block.HoldsList ntBase nt x.mem) (hNtLe : ntBase + nt.length ≤ f₃)
    (hCrt : HoldsCrtTable x.mem crtBase nt ts crt)
    (hCrtLe : crtBase + nt.length * ts.length ≤ f₃)
    (hNum : ∀ val ≤ ts.length, let a := x.mem (numPtr + val)
      Lib.HoldsNum x.mem a ℓ val ∧ a + (encodeNum ℓ val).length ≤ f₃)
    (hNumLe : numPtr + (ts.length + 1) ≤ f₃)
    (hCrtMax : ∀ v ∈ nt, ∀ t ∈ ts, crt v t ≤ ts.length)
    (hZero : ZeroAbove x.mem f₃)
    (hrN : x.regs (rN F) = n) (hrK : x.regs (rK F) = ts.length)
    (hrNtB : x.regs (rNtBase F) = ntBase) (hrNtL : x.regs (rNtLen F) = nt.length)
    (hrCrt : x.regs (rCrt F) = crtBase) (hrNum : x.regs (rNumPtr F) = numPtr)
    (hrFr : x.regs (rFr F) = f₃) (hfit : Fits w (f₃ + n * ts.length)) (hf1 : Fits w 1) :
    ∃ y, ExecWithin w (phaseFillCost F) x y (9 + FillCostPtrs.timeBound nt.length ts.length) ∧
      PhaseFillCostPost F n ℓ f₃ nt ts ess crt x y := by
  refine WP.exists_execWithin ?_
  unfold phaseFillCost
  wram_exec [hrN, hrK, hrNtB, hrNtL, hrCrt, hrNum, hrFr]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; rfl
  have hb_inj := safeBank_injective F (m := 16) (by unfold safeBankSize; omega)
  have ha_fr : a.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) FillCostPtrs.rFr) =
      f₃ := by rw [ha]; wram_simp [hrFr]
  obtain ⟨y_f, he_f, hspec_f⟩ := FillCostPtrs.exec (ess := ess)
    (a.comap (safeBank F (m := 16) (by unfold safeBankSize; omega))) hNtNd hNtLt
    (by rw [Data.comap_mem, ha_mem]; exact hNt) (by rw [Data.comap_regs, ha_fr]; exact hNtLe)
    (by rw [Data.comap_mem, ha_mem]; exact hCrt) (by rw [Data.comap_regs, ha_fr]; exact hCrtLe)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr]; exact hNum)
    (by rw [Data.comap_regs, ha_fr]; exact hNumLe) hCrtMax
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr]; exact hZero)
    (by rw [Data.comap_regs, ha]; wram_simp [hrN])
    (by rw [Data.comap_regs, ha]; wram_simp [hrK])
    (by rw [Data.comap_regs, ha]; wram_simp [hrNtB])
    (by rw [Data.comap_regs, ha]; wram_simp [hrNtL])
    (by rw [Data.comap_regs, ha]; wram_simp [hrCrt])
    (by rw [Data.comap_regs, ha]; wram_simp [hrNum])
    (by rw [Data.comap_regs, ha_fr]; exact hfit) hf1
  have hren := ExecWithin.rename_post hb_inj (Q := fun z => z = y_f) ⟨y_f, he_f, rfl⟩
  refine WP.of_spec hren fun z ⟨hz_eq, hz_reg⟩ => ?_
  have hz_mem : z.mem = y_f.mem := congrArg Data.mem hz_eq
  have hz_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r := fun r hr => by
    rw [caller_after_rename F _ hz_reg hr, ha]
    have hne : ∀ q : Fin 16, r ≠ safeBank F (m := 16) (by unfold safeBankSize; omega) q :=
      fun q h => safeBank_ne_caller F _ hr q h.symm
    simp only [Data.set, Function.update_of_ne (hne _)]
  have hget : ∀ q : Fin 16,
      z.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) q) = y_f.regs q :=
    fun q => by rw [← hz_eq]; rfl
  wram_exec [hget]
  refine ⟨fun r hr hneF => by
      wram_simp [ne_of_lt_val (r := r) (b := 18) (by omega), hneF, hz_low r (by omega)],
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_f.costPtr_eq,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_f.fr_eq,
    by wram_simp [hz_mem]; simpa only [Data.comap_regs, ha_fr] using hspec_f.holdsCosts,
    by wram_simp [hz_mem]
       simpa only [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr] using hspec_f.frame,
    by wram_simp [hz_mem]; simpa only [Data.comap_regs, ha_fr] using hspec_f.zero_above⟩

/-- Postcondition of `phaseEssCSR`: essentiality CSR arrays are built at `f₄`, low caller registers
are preserved, and memory outside `[f₄, rFr)` is framed and zero above. -/
structure PhaseEssCSRPost (F : FlowOracle) (ntBase f₄ : ℕ) (nt ts : List ℕ)
    (P : ℕ → ℕ → Bool) (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Caller registers `< 19` other than `rFr` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 19 → r ≠ rFr F → y.regs r = x.regs r
  /-- CSR offset pointer register `rEssOff` equals `f₄`. -/
  regs_rEssOff_eq : y.regs (rEssOff F) = f₄
  /-- CSR target pointer register `rEssTgt` equals `f₄ + (nt.length + 1)`. -/
  regs_rEssTgt_eq : y.regs (rEssTgt F) = f₄ + (nt.length + 1)
  /-- Frontier register `rFr` advances past the CSR arrays. -/
  regs_rFr_eq : y.regs (rFr F) = f₄ + (nt.length + 1) + essTotal nt (EssTableToCSR.essFn ts P)
  /-- Output frontier is at most `f₄ + (nt.length + 1) + nt.length * ts.length`. -/
  fr_le : y.regs (rFr F) ≤ f₄ + (nt.length + 1) + nt.length * ts.length
  /-- CSR arrays hold `EssTableToCSR.essFn ts P`. -/
  holdsCSR : HoldsEssCSR y.mem ntBase f₄ (f₄ + (nt.length + 1)) nt (EssTableToCSR.essFn ts P)
  /-- Memory outside `[f₄, y.regs (rFr F))` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem f₄ (y.regs (rFr F))
  /-- Memory at or above the output frontier is zero. -/
  zero_above : ZeroAbove y.mem (y.regs (rFr F))

/-- Phase 3c execution: converts `essG` into CSR format (`HoldsEssCSR`). -/
theorem exec_phaseEssCSR (F : FlowOracle) {w ntBase termPtr essG f₄ : ℕ}
    {nt ts : List ℕ} {P : ℕ → ℕ → Bool} (x : Data (safeEdgeRegs F))
    (hNt : Block.HoldsList ntBase nt x.mem) (hNtLe : ntBase + nt.length ≤ f₄)
    (hTerm : Block.HoldsList termPtr ts x.mem) (hTermLe : termPtr + ts.length ≤ f₄)
    (hEssG : HoldsEssTable x.mem essG nt ts P) (hEssGLe : essG + nt.length * ts.length ≤ f₄)
    (hZero : ZeroAbove x.mem f₄)
    (hrK : x.regs (rK F) = ts.length) (hrNtL : x.regs (rNtLen F) = nt.length)
    (hrTp : x.regs (rTermPtr F) = termPtr) (hrEG : x.regs (rEssG F) = essG)
    (hrFr : x.regs (rFr F) = f₄)
    (hfit : Fits w (f₄ + (nt.length + 1) + nt.length * ts.length)) :
    ∃ y, ExecWithin w (phaseEssCSR F) x y (8 + EssTableToCSR.timeBound nt.length ts.length) ∧
      PhaseEssCSRPost F ntBase f₄ nt ts P x y := by
  refine WP.exists_execWithin ?_
  unfold phaseEssCSR
  wram_exec [hrK, hrNtL, hrTp, hrEG, hrFr]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; rfl
  have hb_inj := safeBank_injective F (m := 16) (by unfold safeBankSize; omega)
  have ha_fr : a.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) EssTableToCSR.rFr) =
      f₄ := by rw [ha]; wram_simp [hrFr]
  obtain ⟨y_e, he_e, hspec_e⟩ := EssTableToCSR.exec
    (a.comap (safeBank F (m := 16) (by unfold safeBankSize; omega)))
    (by rw [Data.comap_mem, ha_mem]; exact hNt) (by rw [Data.comap_regs, ha_fr]; exact hNtLe)
    (by rw [Data.comap_mem, ha_mem]; exact hTerm) (by rw [Data.comap_regs, ha_fr]; exact hTermLe)
    (by rw [Data.comap_mem, ha_mem]; exact hEssG) (by rw [Data.comap_regs, ha_fr]; exact hEssGLe)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr]; exact hZero)
    (by rw [Data.comap_regs, ha]; wram_simp [hrK])
    (by rw [Data.comap_regs, ha]; wram_simp [hrNtL])
    (by rw [Data.comap_regs, ha]; wram_simp [hrTp])
    (by rw [Data.comap_regs, ha]; wram_simp [hrEG])
    (by rw [Data.comap_regs, ha_fr]; exact hfit)
  have hren := ExecWithin.rename_post hb_inj (Q := fun z => z = y_e) ⟨y_e, he_e, rfl⟩
  refine WP.of_spec hren fun z ⟨hz_eq, hz_reg⟩ => ?_
  have hz_mem : z.mem = y_e.mem := congrArg Data.mem hz_eq
  have hz_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r := fun r hr => by
    rw [caller_after_rename F _ hz_reg hr, ha]
    have hne : ∀ q : Fin 16, r ≠ safeBank F (m := 16) (by unfold safeBankSize; omega) q :=
      fun q h => safeBank_ne_caller F _ hr q h.symm
    simp only [Data.set, Function.update_of_ne (hne _)]
  have hget : ∀ q : Fin 16,
      z.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) q) = y_e.regs q :=
    fun q => by rw [← hz_eq]; rfl
  wram_exec [hget]
  refine ⟨fun r hr hneF => by
      wram_simp [ne_of_lt_val (r := r) (b := 19) (by omega),
        ne_of_lt_val (r := r) (b := 20) (by omega), hneF, hz_low r (by omega)],
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_e.essOff_eq,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_e.essTgt_eq,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_e.fr_eq,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_e.fr_le,
    by wram_simp [hz_mem]; simpa only [Data.comap_regs, ha_fr] using hspec_e.holdsCSR,
    by wram_simp [hz_mem]
       simpa only [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr] using hspec_e.frame,
    by wram_simp [hz_mem]; exact hspec_e.zero_above⟩

/-- Helper: `SplitCostFromEss.numRegs F` fits in `safeBankSize F`. -/
private theorem splitCost_le_safeBankSize (F : FlowOracle) :
    SplitCostFromEss.numRegs F ≤ safeBankSize F := by unfold safeBankSize; omega

/-- Helper: stages the 12 input registers of `SplitCostFromEss.program F` into `safeBank`. -/
private theorem exec_phaseSplitIn (F : FlowOracle)
    {w n k ℓ ntLen ntBase tp essOff essTgt cp wp costPtr f₅ : ℕ} (x : Data (safeEdgeRegs F))
    (hrN : x.regs (rN F) = n) (hrK : x.regs (rK F) = k) (hrEll : x.regs (rEll F) = ℓ)
    (hrNtL : x.regs (rNtLen F) = ntLen) (hrNtB : x.regs (rNtBase F) = ntBase)
    (hrTp : x.regs (rTermPtr F) = tp) (hrEo : x.regs (rEssOff F) = essOff)
    (hrEt : x.regs (rEssTgt F) = essTgt) (hrCp : x.regs (rCapPtr F) = cp)
    (hrWp : x.regs (rWtPtr F) = wp) (hrCs : x.regs (rCostPtr F) = costPtr)
    (hrFr : x.regs (rFr F) = f₅) :
    ∃ a, ExecWithin w (phaseSplitIn F) x a 12 ∧ a.mem = x.mem ∧
      (∀ r : Fin (safeEdgeRegs F), r.1 < 29 → a.regs r = x.regs r) ∧
      let b := safeBank F (m := SplitCostFromEss.numRegs F) (splitCost_le_safeBankSize F)
      a.regs (b (SplitCostFromEss.nReg F)) = n ∧ a.regs (b (SplitCostFromEss.kReg F)) = k ∧
      a.regs (b (SplitCostFromEss.ell F)) = ℓ ∧ a.regs (b (SplitCostFromEss.psLen F)) = ntLen ∧
      a.regs (b (SplitCostFromEss.psAddr F)) = ntBase ∧
      a.regs (b (SplitCostFromEss.tsAddr F)) = tp ∧
      a.regs (b (SplitCostFromEss.essOff F)) = essOff ∧
      a.regs (b (SplitCostFromEss.essTgt F)) = essTgt ∧
      a.regs (b (SplitCostFromEss.capPtr F)) = cp ∧ a.regs (b (SplitCostFromEss.wtPtr F)) = wp ∧
      a.regs (b (SplitCostFromEss.costPtr F)) = costPtr ∧
      a.regs (b (SplitCostFromEss.fr F)) = f₅ := by
  refine WP.exists_execWithin ?_; unfold phaseSplitIn
  wram_exec [hrN, hrK, hrEll, hrNtL, hrNtB, hrTp, hrEo, hrEt, hrCp, hrWp, hrCs, hrFr]
  have hne_s : ∀ q₁ q₂ : Fin (SplitCostFromEss.numRegs F), q₁.val ≠ q₂.val →
      safeBank F (m := SplitCostFromEss.numRegs F) (splitCost_le_safeBankSize F) q₁ ≠
      safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega) q₂ :=
    fun q₁ q₂ hne heq => hne (by have := congrArg Fin.val heq; simp only [safeBank] at this; omega)
  have hsame : ∀ q : Fin (SplitCostFromEss.numRegs F),
      safeBank F (m := SplitCostFromEss.numRegs F) (splitCost_le_safeBankSize F) q =
      safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega) q :=
    fun _ => rfl
  refine ⟨rfl, fun r hr => ?_,
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; repeat first | (rw [hsame, Function.update_self]) |
         rw [Function.update_of_ne (hne_s _ _ (by dsimp only; omega))],
    by dsimp only [Data.set]; rw [hsame, Function.update_self]⟩
  have hne : ∀ q : Fin (SplitCostFromEss.numRegs F),
      r ≠ safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega) q :=
    fun q h => safeBank_ne_caller F _ hr q h.symm
  wram_simp [hne]

/-- Helper: decodes the flow answer of `splitCostLiveInstance` from `flowSplitAssignmentOracle`. -/
private theorem decode_splitCost_of_oracle (F : FlowOracle) {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} (hV : IsValidWState S)
    (hα_eq : flowSplitAssignmentOracle F (flowEssentialOracle F) S (S.criticalityCost E) = some α) :
    let ess := EssTableToCSR.essFn S.terminals
      (fun u t => Algorithm.isEssential S.adj S.terminals t u)
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    ∃ vals, decodeFlowAnswer inst (F.answer inst) = some vals ∧
      splitMatrixOfFlow S.adj.length S.nonterminals S.terminals S.capacities
        (fun v => S.weights.getD v 0) (S.criticalityCost E) ess vals = α := by
  intro ess inst
  have hess_agree : ∀ v ∈ S.nonterminals, flowEssentialOracle F S.adj S.terminals v = ess v :=
    fun v hv => flowEssentialOracle_eq_essFn F hV hv
  have hI_eq : splitCostLiveInstance S (S.criticalityCost E)
      (flowEssentialOracle F S.adj S.terminals) = inst :=
    splitCostFlowInstance_congr_ess hess_agree
  rw [flowSplitAssignmentOracle_def, hI_eq] at hα_eq
  dsimp only at hα_eq
  rcases hdec : decodeFlowAnswer inst (F.answer inst) with _ | vals
  · rw [hdec] at hα_eq; cases hα_eq
  · rw [hdec] at hα_eq
    exact ⟨vals, rfl,
      by rw [← splitMatrixOfFlow_congr_ess vals hess_agree]; exact Option.some.inj hα_eq⟩

/-- Postcondition of `phaseSplit`: the split-cost flow succeeded with `rFeas = 1`, `posMat` holds
the positivity matrix of `α`, low caller registers are preserved, and `S` remains held. -/
structure PhaseSplitPost (F : FlowOracle) (st ℓ capE f₅ : ℕ) (S : Algorithm.GLWState)
    (inst : MinCostFlow.Instance) (W : ℕ) (α : List (List ℕ))
    (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Caller registers `< 21` other than `rFr` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 21 → r ≠ rFr F → y.regs r = x.regs r
  /-- Frontier does not decrease. -/
  fr_ge : f₅ ≤ y.regs (rFr F)
  /-- Frontier stays within `f₅ + SplitCostFromEss.memBound ...`. -/
  fr_le : y.regs (rFr F) ≤ f₅ + SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ
    S.nonterminals inst W
  /-- Feasibility flag register `rFeas` equals `1`. -/
  regs_rFeas_eq : y.regs (rFeas F) = 1
  /-- Positivity matrix fits below the output frontier. -/
  posMat_le : y.regs (rPosMat F) + S.adj.length * S.terminals.length ≤ y.regs (rFr F)
  /-- Positivity matrix of `α` is stored at `rPosMat`. -/
  holdsPosMat : HoldsPosMatrix y.mem (y.regs (rPosMat F)) S.adj.length S.terminals.length
    S.terminals α
  /-- State `S` remains held at the output frontier. -/
  holdsState : HoldsState y.mem st ℓ capE (y.regs (rFr F)) S
  /-- Memory outside `[f₅, y.regs (rFr F))` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem f₅ (y.regs (rFr F))

/-- Helper: extracts `feasible = 1` and `HoldsPosMatrix` for `α` from `SplitCostFromEss.Spec`
when the decoded flow answer matches `α`. -/
private theorem phaseSplit_decode_feas (F : FlowOracle) {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {vals : List ℤ}
    {x_s y_s : Data (SplitCostFromEss.numRegs F)} {ℓ : ℕ}
    (hdec_some : decodeFlowAnswer
      (splitCostLiveInstance S (S.criticalityCost E)
        (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))
      (F.answer (splitCostLiveInstance S (S.criticalityCost E)
        (EssTableToCSR.essFn S.terminals
          (fun u t => Algorithm.isEssential S.adj S.terminals t u)))) = some vals)
    (hmat_eq : splitMatrixOfFlow S.adj.length S.nonterminals S.terminals S.capacities
      (fun v => S.weights.getD v 0) (S.criticalityCost E)
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u))
      vals = α)
    (hspec_s : SplitCostFromEss.Spec F x_s y_s S.adj.length S.terminals.length ℓ S.nonterminals
      S.terminals S.capacities (fun v => S.weights.getD v 0) (S.criticalityCost E)
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u))) :
    y_s.regs (SplitCostFromEss.feasible F) = 1 ∧
      HoldsPosMatrix y_s.mem (y_s.regs (SplitCostFromEss.posAddr F))
        S.adj.length S.terminals.length S.terminals α := by
  dsimp only [splitCostLiveInstance] at hdec_some
  rcases hspec_s.post.result with ⟨_, hnone⟩ | ⟨hf1, _, vals', hdec', hpm, _⟩
  · rw [hdec_some] at hnone; cases hnone
  · rw [hdec_some] at hdec'; obtain rfl := Option.some.inj hdec'; exact ⟨hf1, hmat_eq ▸ hpm⟩

/-- Helper: copies `phaseSplit` output registers from `safeBank` and assembles `PhaseSplitPost`. -/
private theorem exec_phaseSplitOut (F : FlowOracle) {w st ℓ capE f₅ W : ℕ}
    {S : Algorithm.GLWState} {inst : MinCostFlow.Instance} {α : List (List ℕ)}
    {x z : Data (safeEdgeRegs F)} {y_s : Data (SplitCostFromEss.numRegs F)}
    (hwf : StateWellFormed S) (hState : HoldsState x.mem st ℓ capE f₅ S)
    (hz_mem : z.mem = y_s.mem)
    (hz_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r)
    (hget : ∀ q : Fin (SplitCostFromEss.numRegs F),
      z.regs (safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega) q) =
        y_s.regs q)
    (hfeas_eq : y_s.regs (SplitCostFromEss.feasible F) = 1)
    (hpos_mat : HoldsPosMatrix y_s.mem (y_s.regs (SplitCostFromEss.posAddr F))
      S.adj.length S.terminals.length S.terminals α)
    (hpos_le : y_s.regs (SplitCostFromEss.posAddr F) + S.adj.length * S.terminals.length ≤
      y_s.regs (SplitCostFromEss.fr F))
    (hfr_ge : f₅ ≤ y_s.regs (SplitCostFromEss.fr F))
    (hfr_le : y_s.regs (SplitCostFromEss.fr F) ≤
      f₅ + SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ S.nonterminals inst W)
    (hframe_z : MemUnchangedOutside x.mem z.mem f₅ (y_s.regs (SplitCostFromEss.fr F)))
    (hzero : ZeroAbove y_s.mem (y_s.regs (SplitCostFromEss.fr F))) :
    ∃ y, ExecWithin w (phaseSplitOut F) z y 3 ∧
      PhaseSplitPost F st ℓ capE f₅ S inst W α x y := by
  refine WP.exists_execWithin ?_; unfold phaseSplitOut; wram_exec [hget]
  exact ⟨fun r hr hneF => by
      wram_simp [ne_of_lt_val (r := r) (b := 21) (by omega),
        ne_of_lt_val (r := r) (b := 22) (by omega), hneF, hz_low r (by omega)],
    by wram_simp [hfr_ge], by wram_simp [hfr_le], by wram_simp [hfeas_eq],
    by wram_simp; exact hpos_le, by wram_simp [hz_mem, hpos_mat],
    by wram_simp; exact hState.frame_above_fr hwf hfr_ge (fun p hp => hframe_z.eq_of_lt hp)
        (hz_mem ▸ hzero),
    by wram_simp [hframe_z]⟩

/-- Phase 4 execution: invokes `SplitCostFromEss.program F` on the live split-cost instance. -/
theorem exec_phaseSplit (F : FlowOracle)
    {w st ℓ capE ntBase essOff essTgt costPtr f₅ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {α : List (List ℕ)} (x : Data (safeEdgeRegs F))
    (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hState : HoldsState x.mem st ℓ capE f₅ S)
    (hα_eq : flowSplitAssignmentOracle F (flowEssentialOracle F) S (S.criticalityCost E) = some α)
    (hEssCSR : HoldsEssCSR x.mem ntBase essOff essTgt S.nonterminals
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))
    (hNtLe : ntBase + S.nonterminals.length ≤ f₅)
    (hEoLe : essOff + (S.nonterminals.length + 1) ≤ f₅)
    (hEtLe : essTgt + essTotal S.nonterminals
      (EssTableToCSR.essFn S.terminals
        (fun u t => Algorithm.isEssential S.adj S.terminals t u)) ≤ f₅)
    (hCosts : HoldsMultiCosts x.mem costPtr S.adj.length S.terminals.length ℓ f₅ S.nonterminals
      S.terminals
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u))
      (S.criticalityCost E))
    (hrN : x.regs (rN F) = S.adj.length) (hrK : x.regs (rK F) = S.terminals.length)
    (hrEll : x.regs (rEll F) = ℓ) (hrNtL : x.regs (rNtLen F) = S.nonterminals.length)
    (hrNtB : x.regs (rNtBase F) = ntBase)
    (hrTp : x.regs (rTermPtr F) = termBase st S.adj.length)
    (hrEo : x.regs (rEssOff F) = essOff) (hrEt : x.regs (rEssTgt F) = essTgt)
    (hrCp : x.regs (rCapPtr F) = capPtrBase st S.adj.length)
    (hrWp : x.regs (rWtPtr F) = wtPtrBase st S.adj.length)
    (hrCs : x.regs (rCostPtr F) = costPtr) (hrFr : x.regs (rFr F) = f₅)
    (hfPow : Fits w (2 ^ ℓ))
    (hfPow' : Fits w (2 ^ (splitCostLiveInstance S (S.criticalityCost E)
      (EssTableToCSR.essFn S.terminals
        (fun u t => Algorithm.isEssential S.adj S.terminals t u))).limbWidth))
    (hfit : Fits w (f₅ + SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ
      S.nonterminals (splitCostLiveInstance S (S.criticalityCost E)
        (EssTableToCSR.essFn S.terminals
          (fun u t => Algorithm.isEssential S.adj S.terminals t u)))
      (S.nonterminals.map fun v => S.weights.getD v 0).sum)) :
    let ess := EssTableToCSR.essFn S.terminals
      (fun u t => Algorithm.isEssential S.adj S.terminals t u)
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    let W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
    ∃ y T_sc, ExecWithin w (phaseSplit F) x y (15 + T_sc) ∧
      (T_sc : ℝ) ≤
        (SplitCostFromEss.overheadTime S.adj.length S.terminals.length ℓ S.nonterminals
          inst W : ℝ) +
        (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε inst + inst.encode.length + 1) ∧
      PhaseSplitPost F st ℓ capE f₅ S inst W α x y := by
  intro ess inst W
  obtain ⟨vals, hdec_some, hmat_eq⟩ := decode_splitCost_of_oracle F hV hα_eq
  have hts_le : termBase st S.adj.length + S.terminals.length ≤ f₅ := by
    have h1 := hState.state_end_le; have h2 := hwf.terminals_length_le
    dsimp only [termBase, stateEnd] at h1 ⊢; omega
  obtain ⟨a, ha_ex, ha_mem, ha_low, ha_n, ha_k, ha_ell, ha_ntL, ha_ntB, ha_tp, ha_eo, ha_et,
    ha_cp, ha_wp, ha_cs, ha_fr⟩ :=
    exec_phaseSplitIn F x hrN hrK hrEll hrNtL hrNtB hrTp hrEo hrEt hrCp hrWp hrCs hrFr
  obtain ⟨y_s, T_sc, he_s, hspec_s, hT_le⟩ := SplitCostFromEss.exec F
    (a.comap (safeBank F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega)))
    (splitCostNetValid_live hV _) ha_n ha_k rfl ha_ell hState.one_le_limb_width ha_ntL
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs,
          ha_ntB, ha_eo, ha_et]; exact hEssCSR)
    (by rw [Data.comap_regs, Data.comap_regs, ha_ntB, ha_fr]; exact hNtLe)
    (by rw [Data.comap_regs, Data.comap_regs, ha_eo, ha_fr]; exact hEoLe)
    (by rw [Data.comap_regs, Data.comap_regs, ha_et, ha_fr]; exact hEtLe)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_tp]; exact hState.terms)
    (by rw [Data.comap_regs, Data.comap_regs, ha_tp, ha_fr]; exact hts_le)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, Data.comap_regs, ha_cp, ha_fr]
        exact holdsCapPtrs_of_holdsState hwf hState)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, Data.comap_regs, ha_wp, ha_fr]
        exact holdsWtPtrs_of_holdsState hwf hState)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, Data.comap_regs, ha_cs, ha_fr]; exact hCosts)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr]; exact hState.zero_above)
    hfPow hfPow' (by rw [Data.comap_regs, ha_fr]; exact hfit)
  obtain ⟨z, hz_ex, hz_eq, hz_reg⟩ := ExecWithin.rename_post
    (safeBank_injective F (m := SplitCostFromEss.numRegs F) (by unfold safeBankSize; omega))
    (Q := fun u => u = y_s) ⟨y_s, he_s, rfl⟩
  have hz_mem : z.mem = y_s.mem := congrArg Data.mem hz_eq
  have ⟨hfeas_eq, hpos_mat⟩ := phaseSplit_decode_feas F hdec_some hmat_eq hspec_s
  have hfr_ge : f₅ ≤ y_s.regs (SplitCostFromEss.fr F) := by
    simpa only [Data.comap_regs, ha_fr] using hspec_s.post.fr_le
  have hfr_le : y_s.regs (SplitCostFromEss.fr F) ≤
      f₅ + SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ S.nonterminals inst W := by
    dsimp only [inst, W, splitCostLiveInstance]
    simpa only [Data.comap_regs, ha_fr] using hspec_s.fr_le
  have hframe_z : MemUnchangedOutside x.mem z.mem f₅ (y_s.regs (SplitCostFromEss.fr F)) := by
    have h1 := hspec_s.frame; rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr] at h1
    rw [hz_mem]; exact h1
  obtain ⟨y, hy_ex, hpost⟩ := exec_phaseSplitOut F hwf hState hz_mem
    (fun r hr => (caller_after_rename F _ hz_reg hr).trans (ha_low r hr))
    (fun q => by rw [← hz_eq]; rfl) hfeas_eq hpos_mat (hspec_s.posAddr_le (by omega))
    hfr_ge hfr_le hframe_z hspec_s.zero_above
  exact ⟨y, T_sc, (ha_ex.seq (hz_ex.seq hy_ex)).mono (by omega), hT_le, hpost⟩

/-- Postcondition of `phaseExtractPos`: compacted positivity table is stored at `f₆`, `rFr`
advances to `f₆ + nt.length * ts.length`, and memory outside is framed and zero above. -/
structure PhaseExtractPosPost (F : FlowOracle) (f₆ : ℕ) (nt ts : List ℕ) (α : List (List ℕ))
    (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Caller registers `< 23` other than `rFr` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 23 → r ≠ rFr F → y.regs r = x.regs r
  /-- Compacted positivity table base `rAlphaPos` equals `f₆`. -/
  regs_rAlphaPos_eq : y.regs (rAlphaPos F) = f₆
  /-- Frontier register `rFr` advances to `f₆ + nt.length * ts.length`. -/
  regs_rFr_eq : y.regs (rFr F) = f₆ + nt.length * ts.length
  /-- Compacted positivity table of `α` is stored at `f₆`. -/
  holdsPos : HoldsPosTable y.mem f₆ nt ts α
  /-- Memory outside `[f₆, f₆ + nt.length * ts.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem f₆ (f₆ + nt.length * ts.length)
  /-- Memory at or above `f₆ + nt.length * ts.length` is zero. -/
  zero_above : ZeroAbove y.mem (f₆ + nt.length * ts.length)

/-- Phase 5a execution: compacts `posMat` into `alphaPos` (`HoldsPosTable`). -/
theorem exec_phaseExtractPos (F : FlowOracle) {w n ntBase posMat f₆ : ℕ}
    {nt ts : List ℕ} {α : List (List ℕ)} (x : Data (safeEdgeRegs F))
    (hNtLt : ∀ v ∈ nt, v < n) (hNt : Block.HoldsList ntBase nt x.mem)
    (hNtLe : ntBase + nt.length ≤ f₆)
    (hPos : HoldsPosMatrix x.mem posMat n ts.length ts α)
    (hPosLe : posMat + n * ts.length ≤ f₆) (hZero : ZeroAbove x.mem f₆)
    (hrK : x.regs (rK F) = ts.length) (hrNtB : x.regs (rNtBase F) = ntBase)
    (hrNtL : x.regs (rNtLen F) = nt.length) (hrPm : x.regs (rPosMat F) = posMat)
    (hrFr : x.regs (rFr F) = f₆)
    (hfit : Fits w (f₆ + nt.length * ts.length)) (hf1 : Fits w 1) :
    ∃ y, ExecWithin w (phaseExtractPos F) x y (7 + ExtractPosTable.timeBound nt.length ts.length) ∧
      PhaseExtractPosPost F f₆ nt ts α x y := by
  refine WP.exists_execWithin ?_
  unfold phaseExtractPos
  wram_exec [hrK, hrNtB, hrNtL, hrPm, hrFr]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; rfl
  have hb_inj := safeBank_injective F (m := 16) (by unfold safeBankSize; omega)
  have ha_fr : a.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) ExtractPosTable.rFr) =
      f₆ := by rw [ha]; wram_simp [hrFr]
  obtain ⟨y_e, he_e, hspec_e⟩ := ExtractPosTable.exec
    (a.comap (safeBank F (m := 16) (by unfold safeBankSize; omega))) hNtLt
    (by rw [Data.comap_mem, ha_mem]; exact hNt) (by rw [Data.comap_regs, ha_fr]; exact hNtLe)
    (by rw [Data.comap_mem, ha_mem]; exact hPos) (by rw [Data.comap_regs, ha_fr]; exact hPosLe)
    (by rw [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr]; exact hZero)
    (by rw [Data.comap_regs, ha]; wram_simp [hrK])
    (by rw [Data.comap_regs, ha]; wram_simp [hrNtB])
    (by rw [Data.comap_regs, ha]; wram_simp [hrNtL])
    (by rw [Data.comap_regs, ha]; wram_simp [hrPm])
    (by rw [Data.comap_regs, ha_fr]; exact hfit) hf1
  have hren := ExecWithin.rename_post hb_inj (Q := fun z => z = y_e) ⟨y_e, he_e, rfl⟩
  refine WP.of_spec hren fun z ⟨hz_eq, hz_reg⟩ => ?_
  have hz_mem : z.mem = y_e.mem := congrArg Data.mem hz_eq
  have hz_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r := fun r hr => by
    rw [caller_after_rename F _ hz_reg hr, ha]
    have hne : ∀ q : Fin 16, r ≠ safeBank F (m := 16) (by unfold safeBankSize; omega) q :=
      fun q h => safeBank_ne_caller F _ hr q h.symm
    simp only [Data.set, Function.update_of_ne (hne _)]
  have hget : ∀ q : Fin 16,
      z.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) q) = y_e.regs q :=
    fun q => by rw [← hz_eq]; rfl
  wram_exec [hget]
  refine ⟨fun r hr hneF => by
      wram_simp [ne_of_lt_val (r := r) (b := 23) (by omega), hneF, hz_low r (by omega)],
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_e.alphaPos_eq,
    by wram_simp; simpa only [Data.comap_regs, ha_fr] using hspec_e.fr_eq,
    by wram_simp [hz_mem]; simpa only [Data.comap_regs, ha_fr] using hspec_e.holdsPos,
    by wram_simp [hz_mem]
       simpa only [Data.comap_mem, ha_mem, Data.comap_regs, ha_fr] using hspec_e.frame,
    by wram_simp [hz_mem]; simpa only [Data.comap_regs, ha_fr] using hspec_e.zero_above⟩

/-- Postcondition of `phaseFindSafe`: memory and caller registers `< 24` are unchanged, `rFound`
equals `1`, and `rSafeIdx` indexes `e` in `E`. -/
structure PhaseFindSafePost (F : FlowOracle) (E : List (ℕ × ℕ)) (e : ℕ × ℕ)
    (x y : Data (safeEdgeRegs F)) : Prop where
  /-- Memory is unchanged. -/
  mem_eq : y.mem = x.mem
  /-- Caller registers `< 24` are preserved. -/
  low_regs : ∀ r : Fin (safeEdgeRegs F), r.1 < 24 → y.regs r = x.regs r
  /-- Found flag register `rFound` equals `1`. -/
  regs_rFound_eq : y.regs (rFound F) = 1
  /-- Index register `rSafeIdx` is a valid index into `E` pointing to `e`. -/
  safeIdx_eq : ∃ hlt : y.regs (rSafeIdx F) < E.length, E[y.regs (rSafeIdx F)]'hlt = e

/-- Phase 5b execution: finds the first safe edge index `safeIdx`. -/
theorem exec_phaseFindSafe (F : FlowOracle) {w essG essDel alphaPos : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {α : List (List ℕ)} {e : ℕ × ℕ}
    (x : Data (safeEdgeRegs F))
    (hEssG : HoldsEssTable x.mem essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable x.mem essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hPos : HoldsPosTable x.mem alphaPos S.nonterminals S.terminals α)
    (he_find : E.find? (FindSafeEdge.isSafeEdge S α) = some e)
    (hrK : x.regs (rK F) = E.length)
    (hrCells : x.regs (rCells F) = S.nonterminals.length * S.terminals.length)
    (hrEG : x.regs (rEssG F) = essG) (hrED : x.regs (rEssDel F) = essDel)
    (hrAp : x.regs (rAlphaPos F) = alphaPos)
    (hfit_g : Fits w (essG + S.nonterminals.length * S.terminals.length))
    (hfit_d : Fits w (essDel + E.length * (S.nonterminals.length * S.terminals.length)))
    (hfit_a : Fits w (alphaPos + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length) (hf1 : Fits w 1) :
    ∃ y, ExecWithin w (phaseFindSafe F) x y
        (7 + ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8)) ∧
      PhaseFindSafePost F E e x y := by
  refine WP.exists_execWithin ?_
  unfold phaseFindSafe
  wram_exec [hrK, hrCells, hrEG, hrED, hrAp]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; rfl
  have hb_inj := safeBank_injective F (m := 16) (by unfold safeBankSize; omega)
  obtain ⟨y_f, he_f, hspec_f⟩ := FindSafeEdge.exec
    (a.comap (safeBank F (m := 16) (by unfold safeBankSize; omega)))
    (by rw [Data.comap_mem, ha_mem]; exact hEssG)
    (by rw [Data.comap_mem, ha_mem]; exact hEssDel)
    (by rw [Data.comap_mem, ha_mem]; exact hPos)
    (by rw [Data.comap_regs, ha]; wram_simp [hrK])
    (by rw [Data.comap_regs, ha]; wram_simp [hrCells])
    (by rw [Data.comap_regs, ha]; wram_simp [hrEG])
    (by rw [Data.comap_regs, ha]; wram_simp [hrED])
    (by rw [Data.comap_regs, ha]; wram_simp [hrAp])
    hfit_g hfit_d hfit_a hfit_e hf1
  have hren := ExecWithin.rename_post hb_inj (Q := fun z => z = y_f) ⟨y_f, he_f, rfl⟩
  refine WP.of_spec hren fun z ⟨hz_eq, hz_reg⟩ => ?_
  have hz_mem : z.mem = x.mem :=
    (congrArg Data.mem hz_eq).trans (hspec_f.mem_eq.trans ha_mem)
  have hz_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 29 → z.regs r = x.regs r := fun r hr => by
    rw [caller_after_rename F _ hz_reg hr, ha]
    have hne : ∀ q : Fin 16, r ≠ safeBank F (m := 16) (by unfold safeBankSize; omega) q :=
      fun q h => safeBank_ne_caller F _ hr q h.symm
    simp only [Data.set, Function.update_of_ne (hne _)]
  have hget : ∀ q : Fin 16,
      z.regs (safeBank F (m := 16) (by unfold safeBankSize; omega) q) = y_f.regs q :=
    fun q => by rw [← hz_eq]; rfl
  obtain ⟨hf1_eq, hlt, he_idx⟩ :
      y_f.regs FindSafeEdge.rFound = 1 ∧
      ∃ hlt : y_f.regs FindSafeEdge.rSafeIdx < E.length,
        E[y_f.regs FindSafeEdge.rSafeIdx]'hlt = e := by
    rcases hspec_f.result with ⟨hno, _⟩ | ⟨e', he', hf1', hlt', hget'⟩
    · rw [he_find] at hno; cases hno
    · rw [he_find] at he'; obtain rfl := Option.some.inj he'
      exact ⟨hf1', hlt', hget'⟩
  wram_exec [hget]
  refine ⟨by wram_simp [hz_mem],
    fun r hr => by
      wram_simp [ne_of_lt_val (r := r) (b := 24) (by omega),
        ne_of_lt_val (r := r) (b := 25) (by omega), hz_low r (by omega)],
    by wram_simp [hf1_eq],
    by wram_simp; exact ⟨hlt, he_idx⟩⟩

/-- Postcondition of `phaseDeleteArc`: `rSt` and `rFr` are preserved, and memory holds
`{ S with adj := Algorithm.deleteArc S.adj e.1 e.2 }`. -/
structure PhaseDeleteArcPost (F : FlowOracle) (st ℓ capE fr : ℕ) (S : Algorithm.GLWState)
    (e : ℕ × ℕ) (y : Data (safeEdgeRegs F)) : Prop where
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs (rSt F) = st
  /-- Frontier register `rFr` is preserved. -/
  regs_rFr_eq : y.regs (rFr F) = fr
  /-- Updated memory holds `{ S with adj := Algorithm.deleteArc S.adj e.1 e.2 }`. -/
  holdsState : HoldsState y.mem st ℓ capE fr { S with adj := Algorithm.deleteArc S.adj e.1 e.2 }

/-- Phase 5c execution: loads `E[safeIdx] = e` and deletes `(e.1, e.2)` in place via
`Ops.deleteArcCode`. -/
theorem exec_phaseDeleteArc (F : FlowOracle) {w st ℓ capE fr eBase idx : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (x : Data (safeEdgeRegs F))
    (hwf : StateWellFormed S) (hState : HoldsState x.mem st ℓ capE fr S)
    (hE_pairs : HoldsPairs x.mem eBase E) (hE_le : eBase + 2 * E.length ≤ fr)
    (hlt : idx < E.length) (he_idx : E[idx]'hlt = e)
    (hrSt : x.regs (rSt F) = st) (hrFr : x.regs (rFr F) = fr)
    (hrEB : x.regs (rEBase F) = eBase) (hrIdx : x.regs (rSafeIdx F) = idx)
    (hfit : Fits w fr) :
    ∃ y, ExecWithin w (phaseDeleteArc F) x y
        (10 + (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17)) ∧
      PhaseDeleteArcPost F st ℓ capE fr S e y := by
  have hse : stateEnd st S.adj.length capE ≤ fr := hState.state_end_le
  have hf2 : Fits w 2 := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hf1 : Fits w 1 := hf2.of_le (by omega)
  have hf_2i : Fits w (idx * 2) := hfit.of_le (by omega)
  have hf_a0 : Fits w (eBase + idx * 2) := hfit.of_le (by omega)
  have hf_a1 : Fits w (eBase + idx * 2 + 1) := hfit.of_le (by omega)
  have hmem_a : x.mem (eBase + idx * 2) = e.1 := by
    rw [show idx * 2 = 2 * idx by omega, hE_pairs.fst idx hlt, he_idx]
  have hmem_b : x.mem (eBase + idx * 2 + 1) = e.2 := by
    rw [show idx * 2 = 2 * idx by omega, hE_pairs.snd idx hlt, he_idx]
  refine WP.exists_execWithin ?_
  unfold phaseDeleteArc
  wram_exec [hrSt, hrEB, hrIdx, hf1, hf2, hf_2i, hf_a0, hf_a1, hmem_a, hmem_b]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = x.mem := by rw [ha]; rfl
  have hb_inj := safeBank_injective F (m := 14) (by unfold safeBankSize; omega)
  obtain ⟨y_d, he_d, hdelPost⟩ := Ops.deleteArcCode_spec
    (s := a.comap (safeBank F (m := 14) (by unfold safeBankSize; omega))) (a := e.1) (b := e.2)
    hwf (by rw [Data.comap_mem, ha_mem]; exact hState) hfit
    (by rw [Data.comap_regs, ha]; wram_simp [hrSt])
    (by rw [Data.comap_regs, ha]; wram_simp)
    (by rw [Data.comap_regs, ha]; wram_simp)
  have hS' := hdelPost.holdsState
  have hren := ExecWithin.rename_post hb_inj (Q := fun z => z = y_d) ⟨y_d, he_d, rfl⟩
  refine WP.of_spec hren fun z ⟨hz_eq, hz_reg⟩ => ?_
  have hz_mem : z.mem = y_d.mem := congrArg Data.mem hz_eq
  have hz_st : z.regs (rSt F) = st := by
    rw [caller_after_rename F _ hz_reg (regValLt (by decide)), ha]; wram_simp [hrSt]
  have hz_fr : z.regs (rFr F) = fr := by
    rw [caller_after_rename F _ hz_reg (regValLt (by decide)), ha]; wram_simp [hrFr]
  exact ⟨by omega, ⟨hz_st, hz_fr, hz_mem ▸ hS'⟩⟩

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
