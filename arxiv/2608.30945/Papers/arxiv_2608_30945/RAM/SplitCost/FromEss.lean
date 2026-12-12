/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Call.Flow
public import Papers.arxiv_2608_30945.RAM.Lib.Encode
public import Papers.arxiv_2608_30945.RAM.SplitCost.BuildInstance
public import Papers.arxiv_2608_30945.RAM.SplitCost.Extract
public import Papers.arxiv_2608_30945.RAM.SplitCost.Prep
public import Papers.arxiv_2608_30945.RAM.SplitCost.SumWeights

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath

/-!
# Core minimum-cost split-assignment routine from precomputed essential lists

This file implements `SplitCostFromEss F` for an unpacked flow oracle `F : RAM.FlowOracle`.
Given held non-terminals `ps`, terminals `ts`, essential-terminal CSR table `HoldsEssCSR`,
capacities `HoldsCapPtrs`, weights `HoldsWtPtrs`, and multiword essential costs `HoldsMultiCosts`
in base `2 ^ ℓ` below a zero-initialized frontier `fr`, it runs:

1. `BuildTermIdx` to map terminals to their indices in `ts`;
2. `SumWeights` to compute `W = (ps.map weight).sum` and `-W`;
3. `ComputeMinCaps` to compute clamped capacities `min c_t W`;
4. `BuildSplitInstance` to build `HoldsInstance` for `splitCostFlowInstance`;
5. `EncodeInstance` to write `I.encode.length :: I.encode` at `b`;
6. `RAM.callFlow F` on `I.encode` in window `[b, b + 2 ^ wordSize F.c I.encode)`;
7. `ExtractMatrices` to produce `feasible`, `posAddr` (`HoldsPosMatrix`), and `ptrAddr`
   (`HoldsFlowPtrMatrix`), satisfying `SplitCostFromEssPost`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure digit/bit-length helpers for `EncodeInstance` -/

/-- For `1 ≤ ℓ`, `intDigits ℓ z ≤ MinCostFlow.intBits z`. -/
theorem intDigits_le_intBits {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℤ) :
    intDigits ℓ z ≤ MinCostFlow.intBits z := by
  have hnd : numDigits ℓ z.natAbs ≤ numBits z.natAbs := numDigits_le_numBits hℓ
  have hb := intBits_eq_numBits_succ z
  dsimp only [intDigits, numDigits] at hnd ⊢
  omega

/-- For `1 ≤ ℓ`, `instanceInputDigits ℓ I ≤ I.bitLength`. -/
theorem instanceInputDigits_le_bitLength {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (I : MinCostFlow.Instance) :
    instanceInputDigits ℓ I ≤ I.bitLength := by
  unfold instanceInputDigits edgeInputDigits MinCostFlow.Instance.bitLength
  have h1 : (I.edges.map fun e => intDigits ℓ e.lower + intDigits ℓ e.upper +
      intDigits ℓ e.cost).sum ≤ (I.edges.map MinCostFlow.Edge.bits).sum := by
    induction I.edges with
    | nil => simp only [List.map_nil, List.sum_nil, le_rfl]
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, MinCostFlow.Edge.bits]
      have hl := intDigits_le_intBits hℓ e.lower
      have hu := intDigits_le_intBits hℓ e.upper
      have hc := intDigits_le_intBits hℓ e.cost
      omega
  have h2 : (I.demand.map (intDigits ℓ)).sum ≤ (I.demand.map MinCostFlow.intBits).sum := by
    induction I.demand with
    | nil => simp only [List.map_nil, List.sum_nil, le_rfl]
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons]
      have hd := intDigits_le_intBits hℓ d
      omega
  omega

/-! ## `SplitCostFromEss`: full 7-phase split-cost flow pipeline -/

namespace SplitCostFromEss

/-- Total register count of `SplitCostFromEss F`: 27 caller registers plus a shared callee bank. -/
@[expose] def numRegs (F : FlowOracle) : ℕ :=
  27 + max 33 (flowRegs F)

/-- Input: vertex count `n` (preserved). -/
abbrev nReg (F : FlowOracle) : Fin (numRegs F) := ⟨0, by unfold numRegs; omega⟩
/-- Input: terminal count `k` (preserved). -/
abbrev kReg (F : FlowOracle) : Fin (numRegs F) := ⟨1, by unfold numRegs; omega⟩
/-- Input: input limb width `ℓ` (preserved). -/
abbrev ell (F : FlowOracle) : Fin (numRegs F) := ⟨2, by unfold numRegs; omega⟩
/-- Input: non-terminal count `|ps|` (preserved). -/
abbrev psLen (F : FlowOracle) : Fin (numRegs F) := ⟨3, by unfold numRegs; omega⟩
/-- Input: base address of `ps` (preserved). -/
abbrev psAddr (F : FlowOracle) : Fin (numRegs F) := ⟨4, by unfold numRegs; omega⟩
/-- Input: base address of `ts` (preserved). -/
abbrev tsAddr (F : FlowOracle) : Fin (numRegs F) := ⟨5, by unfold numRegs; omega⟩
/-- Input: CSR offsets of `ess` (preserved). -/
abbrev essOff (F : FlowOracle) : Fin (numRegs F) := ⟨6, by unfold numRegs; omega⟩
/-- Input: CSR targets of `ess` (preserved). -/
abbrev essTgt (F : FlowOracle) : Fin (numRegs F) := ⟨7, by unfold numRegs; omega⟩
/-- Input: capacity pointer array `capPtr` (preserved). -/
abbrev capPtr (F : FlowOracle) : Fin (numRegs F) := ⟨8, by unfold numRegs; omega⟩
/-- Input: weight pointer array `wtPtr` (preserved). -/
abbrev wtPtr (F : FlowOracle) : Fin (numRegs F) := ⟨9, by unfold numRegs; omega⟩
/-- Input: multiword cost pointer table `costPtr` (preserved). -/
abbrev costPtr (F : FlowOracle) : Fin (numRegs F) := ⟨10, by unfold numRegs; omega⟩
/-- Input/output: memory frontier `fr`. -/
abbrev fr (F : FlowOracle) : Fin (numRegs F) := ⟨11, by unfold numRegs; omega⟩
/-- Output: `1` if feasible, `0` if infeasible. -/
abbrev feasible (F : FlowOracle) : Fin (numRegs F) := ⟨12, by unfold numRegs; omega⟩
/-- Output: flow instance limb width `I.limbWidth`. -/
abbrev ellOut (F : FlowOracle) : Fin (numRegs F) := ⟨13, by unfold numRegs; omega⟩
/-- Output: base address of `n * k` positivity matrix `posMat`. -/
abbrev posAddr (F : FlowOracle) : Fin (numRegs F) := ⟨14, by unfold numRegs; omega⟩
/-- Output: base address of `n * k` flow-pointer matrix `ptrMat`. -/
abbrev ptrAddr (F : FlowOracle) : Fin (numRegs F) := ⟨15, by unfold numRegs; omega⟩
/-- Intermediate: terminal index table base `termIdx`. -/
abbrev termIdx (F : FlowOracle) : Fin (numRegs F) := ⟨16, by unfold numRegs; omega⟩
/-- Intermediate: address holding `W`. -/
abbrev wAddr (F : FlowOracle) : Fin (numRegs F) := ⟨17, by unfold numRegs; omega⟩
/-- Intermediate: address holding `-W`. -/
abbrev negWAddr (F : FlowOracle) : Fin (numRegs F) := ⟨18, by unfold numRegs; omega⟩
/-- Intermediate: clamped capacity pointer array base `minCapPtr`. -/
abbrev minCapPtr (F : FlowOracle) : Fin (numRegs F) := ⟨19, by unfold numRegs; omega⟩
/-- Intermediate: `HoldsInstance` demand pointer array base. -/
abbrev demBase (F : FlowOracle) : Fin (numRegs F) := ⟨20, by unfold numRegs; omega⟩
/-- Intermediate: `HoldsInstance` edge record array base. -/
abbrev edgeBase (F : FlowOracle) : Fin (numRegs F) := ⟨21, by unfold numRegs; omega⟩
/-- Intermediate: `I.n`. -/
abbrev numNodes (F : FlowOracle) : Fin (numRegs F) := ⟨22, by unfold numRegs; omega⟩
/-- Intermediate: `I.m`. -/
abbrev numEdges (F : FlowOracle) : Fin (numRegs F) := ⟨23, by unfold numRegs; omega⟩
/-- Intermediate: window base `b` where `I.encode` is written. -/
abbrev encAddr (F : FlowOracle) : Fin (numRegs F) := ⟨24, by unfold numRegs; omega⟩
/-- Intermediate: answer address returned by `callFlow F`. -/
abbrev flowOut (F : FlowOracle) : Fin (numRegs F) := ⟨25, by unfold numRegs; omega⟩
/-- Scratch register. -/
abbrev tmp (F : FlowOracle) : Fin (numRegs F) := ⟨26, by unfold numRegs; omega⟩

/-- Shared callee bank embedding for any callee with `m ≤ max 33 (flowRegs F)` registers. -/
@[expose] def bank (F : FlowOracle) {m : ℕ} (hm : m ≤ max 33 (flowRegs F)) :
    Fin m → Fin (numRegs F) := fun r => ⟨27 + r.1, by unfold numRegs; omega⟩

private theorem bank_injective (F : FlowOracle) {m : ℕ} (hm : m ≤ max 33 (flowRegs F)) :
    Function.Injective (bank F hm) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [bank] at this; omega)

private theorem bank_ne_caller (F : FlowOracle) {m : ℕ} (hm : m ≤ max 33 (flowRegs F))
    {r : Fin (numRegs F)} (hr : r.1 < 27) (q : Fin m) : bank F hm q ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [bank] at this; omega

/-! ### Phase definitions -/

/-- Copy inputs into `BuildTermIdx`'s callee bank. -/
@[expose] def phase1In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 8) (by omega)
  let rN := nReg F; let rK := kReg F; let rTs := tsAddr F; let rFr := fr F
  let bN := b BuildTermIdx.nReg; let bK := b BuildTermIdx.kReg
  let bTs := b BuildTermIdx.termPtr; let bFr := b BuildTermIdx.fr
  ram[ bN ← rN; bK ← rK; bTs ← rTs; bFr ← rFr ]

/-- Copy `termIdx` and `fr` out of `BuildTermIdx`'s callee bank. -/
@[expose] def phase1Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 8) (by omega)
  let rTi := termIdx F; let rFr := fr F
  let bOut := b BuildTermIdx.idxAddr; let bFr := b BuildTermIdx.fr
  ram[ rTi ← bOut; rFr ← bFr ]

/-- Phase 1: build `termIdx` via `BuildTermIdx`. -/
@[expose] def phase1 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase1In F⟫;
  ⟪BuildTermIdx.program.rename (bank F (m := 8) (by omega))⟫;
  ⟪phase1Out F⟫ ]

/-- Copy inputs into `SumWeights`'s callee bank. -/
@[expose] def phase2In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 25) (by omega)
  let rPl := psLen F; let rPa := psAddr F; let rWp := wtPtr F; let rEll := ell F; let rFr := fr F
  let bPl := b SumWeights.psLen; let bPa := b SumWeights.psAddr; let bWp := b SumWeights.wtPtr
  let bEll := b SumWeights.ell; let bFr := b SumWeights.fr
  ram[ bPl ← rPl; bPa ← rPa; bWp ← rWp; bEll ← rEll; bFr ← rFr ]

/-- Copy `wAddr`, `negWAddr`, and `fr` out of `SumWeights`'s callee bank. -/
@[expose] def phase2Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 25) (by omega)
  let rW := wAddr F; let rNW := negWAddr F; let rFr := fr F
  let bW := b SumWeights.wAddr; let bNW := b SumWeights.negWAddr; let bFr := b SumWeights.fr
  ram[ rW ← bW; rNW ← bNW; rFr ← bFr ]

/-- Phase 2: compute `W` and `-W` via `SumWeights`. -/
@[expose] def phase2 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase2In F⟫;
  ⟪SumWeights.program.rename (bank F (m := 25) (by omega))⟫;
  ⟪phase2Out F⟫ ]

/-- Copy inputs into `ComputeMinCaps`'s callee bank. -/
@[expose] def phase3In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 20) (by omega)
  let rK := kReg F; let rCp := capPtr F; let rW := wAddr F; let rFr := fr F
  let bK := b ComputeMinCaps.kReg; let bCp := b ComputeMinCaps.capPtr
  let bW := b ComputeMinCaps.wAddr; let bFr := b ComputeMinCaps.fr
  ram[ bK ← rK; bCp ← rCp; bW ← rW; bFr ← rFr ]

/-- Copy `minCapPtr` and `fr` out of `ComputeMinCaps`'s callee bank. -/
@[expose] def phase3Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 20) (by omega)
  let rMc := minCapPtr F; let rFr := fr F
  let bOut := b ComputeMinCaps.outAddr; let bFr := b ComputeMinCaps.fr
  ram[ rMc ← bOut; rFr ← bFr ]

/-- Phase 3: compute `min caps[i] W` pointers via `ComputeMinCaps`. -/
@[expose] def phase3 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase3In F⟫;
  ⟪ComputeMinCaps.program.rename (bank F (m := 20) (by omega))⟫;
  ⟪phase3Out F⟫ ]

/-- Copy inputs into `BuildSplitInstance`'s callee bank. -/
@[expose] def phase4In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 29) (by omega)
  let rN := nReg F; let rK := kReg F; let rPl := psLen F; let rPa := psAddr F
  let rTs := tsAddr F; let rEo := essOff F; let rEt := essTgt F; let rTi := termIdx F
  let rWp := wtPtr F; let rMc := minCapPtr F; let rCp := costPtr F
  let rW := wAddr F; let rNW := negWAddr F; let rFr := fr F
  let bN := b BuildSplitInstance.nReg; let bK := b BuildSplitInstance.kReg
  let bPl := b BuildSplitInstance.psLen; let bPa := b BuildSplitInstance.psAddr
  let bTs := b BuildSplitInstance.tsAddr; let bEo := b BuildSplitInstance.essOff
  let bEt := b BuildSplitInstance.essTgt; let bTi := b BuildSplitInstance.termIdx
  let bWp := b BuildSplitInstance.wtPtr; let bMc := b BuildSplitInstance.minCapPtr
  let bCp := b BuildSplitInstance.costPtr; let bW := b BuildSplitInstance.wAddr
  let bNW := b BuildSplitInstance.negWAddr; let bFr := b BuildSplitInstance.fr
  ram[ bN ← rN; bK ← rK; bPl ← rPl; bPa ← rPa; bTs ← rTs; bEo ← rEo; bEt ← rEt;
       bTi ← rTi; bWp ← rWp; bMc ← rMc; bCp ← rCp; bW ← rW; bNW ← rNW; bFr ← rFr ]

/-- Copy `HoldsInstance` pointers, dimensions, and `fr` out of `BuildSplitInstance`'s bank. -/
@[expose] def phase4Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 29) (by omega)
  let rDb := demBase F; let rEb := edgeBase F; let rNn := numNodes F
  let rNe := numEdges F; let rFr := fr F
  let bDb := b BuildSplitInstance.demBase; let bEb := b BuildSplitInstance.edgeBase
  let bNn := b BuildSplitInstance.numNodes; let bNe := b BuildSplitInstance.numEdges
  let bFr := b BuildSplitInstance.fr
  ram[ rDb ← bDb; rEb ← bEb; rNn ← bNn; rNe ← bNe; rFr ← bFr ]

/-- Phase 4: build `HoldsInstance` via `BuildSplitInstance`. -/
@[expose] def phase4 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase4In F⟫;
  ⟪BuildSplitInstance.program.rename (bank F (m := 29) (by omega))⟫;
  ⟪phase4Out F⟫ ]

/-- Copy inputs into `EncodeInstance`'s callee bank. -/
@[expose] def phase5In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 32) (by omega)
  let rNn := numNodes F; let rNe := numEdges F; let rEb := edgeBase F
  let rDb := demBase F; let rEll := ell F; let rFr := fr F
  let bN := b EncodeInstance.nReg; let bM := b EncodeInstance.mReg
  let bEb := b EncodeInstance.edgeBase; let bDb := b EncodeInstance.demBase
  let bEll := b EncodeInstance.ellIn; let bFr := b EncodeInstance.fr
  ram[ bN ← rNn; bM ← rNe; bEb ← rEb; bDb ← rDb; bEll ← rEll; bFr ← rFr ]

/-- Copy `encAddr`, `ellOut`, and `fr` out of `EncodeInstance`'s callee bank. -/
@[expose] def phase5Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 32) (by omega)
  let rEnc := encAddr F; let rEo := ellOut F; let rFr := fr F
  let bOut := b EncodeInstance.outAddr; let bLw := b EncodeInstance.limbW
  let bFr := b EncodeInstance.fr
  ram[ rEnc ← bOut; rEo ← bLw; rFr ← bFr ]

/-- Phase 5: encode `I.encode` at the frontier via `EncodeInstance`. -/
@[expose] def phase5 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase5In F⟫;
  ⟪EncodeInstance.program.rename (bank F (m := 32) (by omega))⟫;
  ⟪phase5Out F⟫ ]

/-- Copy `encAddr` into `RAM.callFlow F`'s window-base register. -/
@[expose] def phase6In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := flowRegs F) (le_max_right 33 (flowRegs F))
  let rEnc := encAddr F; let bBase := b (FlowReg.base F)
  ram[ bBase ← rEnc ]

/-- Copy `flowOut` out of `RAM.callFlow F`'s bank and advance `fr` past the flow window. -/
@[expose] def phase6Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := flowRegs F) (le_max_right 33 (flowRegs F))
  let rEnc := encAddr F; let rOut := flowOut F; let rFr := fr F; let rTmp := tmp F
  let bOut := b (FlowReg.outAddr F); let bW := b (FlowReg.width F)
  ram[ rOut ← bOut; rTmp ← #1; rTmp ← rTmp <<< bW; rFr ← rEnc + rTmp ]

/-- Phase 6: call `RAM.callFlow F` on `I.encode` at `encAddr` and advance `fr` past the window. -/
@[expose] def phase6 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase6In F⟫;
  ⟪(callFlow F).rename (bank F (m := flowRegs F) (le_max_right 33 (flowRegs F)))⟫;
  ⟪phase6Out F⟫ ]

/-- Copy inputs into `ExtractMatrices`'s callee bank. -/
@[expose] def phase7In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 33) (by omega)
  let rN := nReg F; let rK := kReg F; let rPl := psLen F; let rPa := psAddr F
  let rEo := essOff F; let rEt := essTgt F; let rTi := termIdx F
  let rFo := flowOut F; let rFr := fr F
  let bN := b ExtractMatrices.nReg; let bK := b ExtractMatrices.kReg
  let bPl := b ExtractMatrices.psLen; let bPa := b ExtractMatrices.psAddr
  let bEo := b ExtractMatrices.essOff; let bEt := b ExtractMatrices.essTgt
  let bTi := b ExtractMatrices.termIdx; let bFo := b ExtractMatrices.outAddr
  let bFr := b ExtractMatrices.fr
  ram[ bN ← rN; bK ← rK; bPl ← rPl; bPa ← rPa; bEo ← rEo; bEt ← rEt; bTi ← rTi;
       bFo ← rFo; bFr ← rFr ]

/-- Copy `feasible`, `posAddr`, `ptrAddr`, and `fr` out of `ExtractMatrices`'s callee bank. -/
@[expose] def phase7Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 33) (by omega)
  let rFeas := feasible F; let rPos := posAddr F; let rPtr := ptrAddr F; let rFr := fr F
  let bFeas := b ExtractMatrices.feasible; let bPos := b ExtractMatrices.posAddr
  let bPtr := b ExtractMatrices.ptrAddr; let bFr := b ExtractMatrices.fr
  ram[ rFeas ← bFeas; rPos ← bPos; rPtr ← bPtr; rFr ← bFr ]

/-- Phase 7: index flow answer and extract `posAddr` and `ptrAddr` via `ExtractMatrices`. -/
@[expose] def phase7 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase7In F⟫;
  ⟪ExtractMatrices.program.rename (bank F (m := 33) (by omega))⟫;
  ⟪phase7Out F⟫ ]

/-- Complete `SplitCostFromEss` program. -/
@[expose] def program (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase1 F⟫;
  ⟪phase2 F⟫;
  ⟪phase3 F⟫;
  ⟪phase4 F⟫;
  ⟪phase5 F⟫;
  ⟪phase6 F⟫;
  ⟪phase7 F⟫ ]

/-- `SplitCostFromEss.program F` contains no `rand` instruction. -/
theorem isRandFree (F : FlowOracle) : (program F).IsRandFree := by
  unfold program phase1 phase1In phase1Out phase2 phase2In phase2Out phase3 phase3In phase3Out
    phase4 phase4In phase4Out phase5 phase5In phase5Out phase6 phase6In phase6Out
    phase7 phase7In phase7Out
  simp only [Code.IsRandFree, true_and, and_true]
  exact ⟨RAM.isRandFree_rename _ BuildTermIdx.isRandFree,
    RAM.isRandFree_rename _ SumWeights.isRandFree,
    RAM.isRandFree_rename _ ComputeMinCaps.isRandFree,
    RAM.isRandFree_rename _ BuildSplitInstance.isRandFree,
    RAM.isRandFree_rename _ EncodeInstance.isRandFree,
    RAM.isRandFree_rename _ (isRandFree_callFlow F),
    RAM.isRandFree_rename _ ExtractMatrices.isRandFree⟩

/-- Frontier growth bound of `SplitCostFromEss F`. -/
@[expose] def memBound (F : FlowOracle) (n k ℓ : ℕ) (ps : List ℕ) (I : MinCostFlow.Instance)
    (W : ℕ) : ℕ :=
  2 * n + k + 6 + (ps.length + 1) * (2 + numDigits ℓ W) + 6 * I.m + 2 * (n * k) +
    2 ^ MinCostFlow.wordSize F.c I.encode

/-- Non-flow-call instruction overhead of `SplitCostFromEss F`. -/
@[expose] def overheadTime (n k ℓ : ℕ) (ps : List ℕ) (I : MinCostFlow.Instance) (W : ℕ) : ℕ :=
  5 * n + (13 * numDigits ℓ W + 55) * k + (21 * numDigits ℓ W + 41 * k + 86) * ps.length +
    7 * numDigits ℓ W + 9 * I.m + 77 * I.bitLength + 380

/-- Postcondition of `SplitCostFromEss.program F`. -/
structure Spec (F : FlowOracle) (x y : Data (numRegs F)) (n k ℓ : ℕ)
    (ps ts caps : List ℕ) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) : Prop where
  /-- Core split-cost postcondition (`Spec.lean`). -/
  post : SplitCostFromEssPost F n ps ts caps weight crt ess x.mem y.mem (x.regs (fr F))
    (y.regs (fr F)) (y.regs (feasible F)) (y.regs (ellOut F)) (y.regs (posAddr F))
    (y.regs (ptrAddr F))
  /-- Frontier growth bound. -/
  fr_le : y.regs (fr F) ≤ x.regs (fr F) +
    memBound F n k ℓ ps (splitCostFlowInstance n ps ts caps weight crt ess) (ps.map weight).sum
  /-- Zero-above invariant preserved at the new frontier. -/
  zero_above : ZeroAbove y.mem (y.regs (fr F))
  /-- Memory outside `[x.regs (fr F), y.regs (fr F))` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs (fr F)) (y.regs (fr F))
  /-- `ellOut` holds the flow instance limb width `I.limbWidth`. -/
  ellOut_eq : y.regs (ellOut F) = (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth
  /-- When feasible, `posAddr` lies below the output frontier. -/
  posAddr_le : 0 < y.regs (feasible F) → y.regs (posAddr F) + n * k ≤ y.regs (fr F)
  /-- When feasible, `ptrAddr` lies below the output frontier. -/
  ptrAddr_le : 0 < y.regs (feasible F) → y.regs (ptrAddr F) + n * k ≤ y.regs (fr F)
  /-- Input register `nReg` is preserved. -/
  n_eq : y.regs (nReg F) = x.regs (nReg F)
  /-- Input register `kReg` is preserved. -/
  k_eq : y.regs (kReg F) = x.regs (kReg F)
  /-- Input register `ell` is preserved. -/
  ell_eq : y.regs (ell F) = x.regs (ell F)

/-! ### Phase verification helpers -/

private theorem caller_regs_after_rename (F : FlowOracle) {m : ℕ}
    (hm : m ≤ max 33 (flowRegs F)) {s₁ s₂ : Data (numRegs F)}
    (hframe : ∀ r : Fin (numRegs F), (∀ q : Fin m, bank F hm q ≠ r) → s₂.regs r = s₁.regs r)
    {r : Fin (numRegs F)} (hr : r.1 < 27) : s₂.regs r = s₁.regs r :=
  hframe r (bank_ne_caller F hm hr)

/-- Bundled static inputs of `SplitCostFromEss` held below `f₀`. -/
private structure Inputs (n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ : ℕ)
    (ps ts caps : List ℕ) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ)
    (m₀ : ℕ → ℕ) : Prop where
  valid : SplitCostNetValid n ps ts caps ess
  k_eq : ts.length = k
  one_le_ell : 1 ≤ ℓ
  ess_csr : HoldsEssCSR m₀ pAddr eOff eTgt ps ess
  ps_le : pAddr + ps.length ≤ f₀
  eo_le : eOff + (ps.length + 1) ≤ f₀
  et_le : eTgt + essTotal ps ess ≤ f₀
  ts_holds : Block.HoldsList tAddr ts m₀
  ts_le : tAddr + k ≤ f₀
  caps_ptrs : HoldsCapPtrs m₀ cPtr ℓ f₀ caps
  wt_ptrs : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight
  costs_ptrs : HoldsMultiCosts m₀ csPtr n k ℓ f₀ ps ts ess crt
  zero_above : ZeroAbove m₀ f₀

/-- Predicate stating caller input registers `0..10` hold the static inputs. -/
private structure InputRegs (F : FlowOracle) (n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr : ℕ)
    (ps : List ℕ) (s : Data (numRegs F)) : Prop where
  n_eq : s.regs (nReg F) = n
  k_eq : s.regs (kReg F) = k
  ell_eq : s.regs (ell F) = ℓ
  psLen_eq : s.regs (psLen F) = ps.length
  psAddr_eq : s.regs (psAddr F) = pAddr
  tsAddr_eq : s.regs (tsAddr F) = tAddr
  essOff_eq : s.regs (essOff F) = eOff
  essTgt_eq : s.regs (essTgt F) = eTgt
  capPtr_eq : s.regs (capPtr F) = cPtr
  wtPtr_eq : s.regs (wtPtr F) = wPtr
  costPtr_eq : s.regs (costPtr F) = csPtr

private theorem InputRegs.of_eq {F : FlowOracle} {n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr : ℕ}
    {ps : List ℕ} {s s' : Data (numRegs F)}
    (h : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s)
    (heq : ∀ r : Fin (numRegs F), r.1 < 11 → s'.regs r = s.regs r) :
    InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s' where
  n_eq := (heq _ (fin_lt_of_val (by decide))).trans h.n_eq
  k_eq := (heq _ (fin_lt_of_val (by decide))).trans h.k_eq
  ell_eq := (heq _ (fin_lt_of_val (by decide))).trans h.ell_eq
  psLen_eq := (heq _ (fin_lt_of_val (by decide))).trans h.psLen_eq
  psAddr_eq := (heq _ (fin_lt_of_val (by decide))).trans h.psAddr_eq
  tsAddr_eq := (heq _ (fin_lt_of_val (by decide))).trans h.tsAddr_eq
  essOff_eq := (heq _ (fin_lt_of_val (by decide))).trans h.essOff_eq
  essTgt_eq := (heq _ (fin_lt_of_val (by decide))).trans h.essTgt_eq
  capPtr_eq := (heq _ (fin_lt_of_val (by decide))).trans h.capPtr_eq
  wtPtr_eq := (heq _ (fin_lt_of_val (by decide))).trans h.wtPtr_eq
  costPtr_eq := (heq _ (fin_lt_of_val (by decide))).trans h.costPtr_eq

/-- Phase 1 spec: builds `termIdx` at `f₀` and advances `fr` to `f₀ + n`. -/
private theorem exec_phase1 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {x : Data (numRegs F)}
    (inp : Inputs n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ ps ts caps weight crt ess x.mem)
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps x)
    (hfr : x.regs (fr F) = f₀) (hfit : Fits w (f₀ + n)) (hfit1 : Fits w 1) :
    ∃ s, ExecWithin w (phase1 F) x s (7 * k + 13) ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s ∧
      s.regs (termIdx F) = f₀ ∧ s.regs (fr F) = f₀ + n ∧
      HoldsTermIdx s.mem f₀ n ts ∧ MemUnchangedOutside x.mem s.mem f₀ (f₀ + n) := by
  let b := bank F (m := 8) (by omega)
  have hp1 : ∃ s₁, ExecWithin w (phase1In F) x s₁ 4 ∧ s₁.mem = x.mem ∧
      s₁.regs (b BuildTermIdx.nReg) = n ∧ s₁.regs (b BuildTermIdx.kReg) = k ∧
      s₁.regs (b BuildTermIdx.termPtr) = tAddr ∧ s₁.regs (b BuildTermIdx.fr) = f₀ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → s₁.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    unfold phase1In
    wram_exec [hregs.n_eq, hregs.k_eq, hregs.tsAddr_eq, hfr]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun r hr => by
      wram_simp [bank_ne_caller F _ hr]⟩
  obtain ⟨s₁, hs1, hs1_mem, hs1_n, hs1_k, hs1_ts, hs1_fr, hs1_low⟩ := hp1
  have hbt := BuildTermIdx.exec (w := w) (ts := ts) (s₁.comap b)
    (by rw [Data.comap_regs, hs1_k, inp.k_eq]) inp.valid.ts_nodup
    (by rw [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_ts]; exact inp.ts_holds)
    (by rw [Data.comap_regs, hs1_n]; exact inp.valid.ts_lt)
    (by rw [Data.comap_regs, Data.comap_regs, hs1_ts, hs1_fr, inp.k_eq]; exact inp.ts_le)
    (by rw [Data.comap_regs, Data.comap_regs, hs1_fr, hs1_n]; exact hfit) hfit1
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hbt
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → s₂.regs r = x.regs r := fun r hr =>
    (caller_regs_after_rename F _ hs2_frame hr).trans (hs1_low r hr)
  have hs2_out : s₂.regs (bank F (m := 8) (by omega) BuildTermIdx.idxAddr) = f₀ := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.idxAddr_eq
  have hs2_fr : s₂.regs (bank F (m := 8) (by omega) BuildTermIdx.fr) = f₀ + n := by
    simpa only [Data.comap_regs, hs1_fr, hs1_n] using hs2_spec.fr_eq
  have hp3 : ∃ s, ExecWithin w (phase1Out F) s₂ s 2 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s ∧
      s.regs (termIdx F) = f₀ ∧ s.regs (fr F) = f₀ + n ∧
      HoldsTermIdx s.mem f₀ n ts ∧ MemUnchangedOutside x.mem s.mem f₀ (f₀ + n) := by
    refine WP.exists_execWithin ?_
    unfold phase1Out
    wram_exec [hs2_out, hs2_fr]
    refine ⟨hregs.of_eq fun r hr => ?_, by wram_simp, by wram_simp, ?_, ?_⟩
    · have h1 : r ≠ termIdx F := fin_ne_mk_of_lt (by omega)
      have h2 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
      wram_simp [h1, h2, hlow2 r (by omega)]
    · simpa only [Data.set_mem, Data.comap_mem, Data.comap_regs, hs1_fr, hs1_n] using
        hs2_spec.holds
    · simpa only [Data.set_mem, Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr, hs1_n] using
        hs2_spec.frame
  obtain ⟨s, hs3, h1, h2, h3, h4, h5⟩ := hp3
  have hs2' : ExecWithin w (BuildTermIdx.program.rename b) s₁ s₂ (7 * k + 7) := by
    simpa only [inp.k_eq] using hs2
  exact ⟨s, (hs1.seq (hs2'.seq hs3)).mono (by omega), h1, h2, h3, h4, h5⟩

/-- Helper: copy `SumWeights` outputs out of the callee bank in phase 2. -/
private theorem exec_phase2Out (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₁ : ℕ}
    {ps : List ℕ} {weight : ℕ → ℕ} {s₁ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₁)
    (ht1_mem : t₁.mem = s₁.mem)
    (ht1_ell : t₁.regs (bank F (m := 25) (by omega) SumWeights.ell) = ℓ)
    (ht1_fr : t₁.regs (bank F (m := 25) (by omega) SumWeights.fr) = f₁)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₁.regs r)
    (ht2_spec : SumWeights.Spec (t₁.comap (bank F (m := 25) (by omega)))
      (t₂.comap (bank F (m := 25) (by omega))) ps weight) :
    ∃ s₂, ExecWithin w (phase2Out F) t₂ s₂ 3 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₂ ∧
      s₂.regs (termIdx F) = s₁.regs (termIdx F) ∧
      HoldsNum s₂.mem (s₂.regs (wAddr F)) ℓ (ps.map weight).sum ∧
      s₂.regs (wAddr F) + (encodeNum ℓ (ps.map weight).sum).length ≤ s₂.regs (fr F) ∧
      HoldsInt s₂.mem (s₂.regs (negWAddr F)) ℓ (-((ps.map weight).sum : ℤ)) ∧
      s₂.regs (negWAddr F) + (MinCostFlow.encodeInt ℓ (-((ps.map weight).sum : ℤ))).length ≤
        s₂.regs (fr F) ∧
      f₁ ≤ s₂.regs (fr F) ∧
      s₂.regs (fr F) ≤ f₁ + 2 + (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum) ∧
      MemUnchangedOutside s₁.mem s₂.mem f₁ (s₂.regs (fr F)) := by
  refine WP.exists_execWithin ?_
  unfold phase2Out
  wram_exec
  refine ⟨hregs.of_eq fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : r ≠ wAddr F := fin_ne_mk_of_lt (by omega)
    have h2 : r ≠ negWAddr F := fin_ne_mk_of_lt (by omega)
    have h3 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
    wram_simp [h1, h2, h3, hlow2 r (by omega)]
  · wram_simp [hlow2 (termIdx F) (fin_lt_of_val (by decide))]
  · wram_simp; simpa only [Data.comap_mem, Data.comap_regs, ht1_ell] using ht2_spec.holds_W
  · wram_simp; simpa only [Data.comap_regs, ht1_ell] using ht2_spec.wAddr_le
  · wram_simp; simpa only [Data.comap_mem, Data.comap_regs, ht1_ell] using ht2_spec.holds_negW
  · wram_simp; simpa only [Data.comap_regs, ht1_ell] using ht2_spec.negWAddr_le
  · wram_simp; simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_ge
  · wram_simp; simpa only [Data.comap_regs, ht1_fr, ht1_ell] using ht2_spec.fr_le
  · wram_simp; simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using ht2_spec.frame

/-- Phase 2 spec: computes `W` and `-W` via `SumWeights`. -/
private theorem exec_phase2 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ f₁ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s₁ : Data (numRegs F)}
    (inp : Inputs n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ ps ts caps weight crt ess m₀)
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₁)
    (hfr : s₁.regs (fr F) = f₁) (hf0 : f₀ ≤ f₁)
    (hframe1 : MemUnchangedOutside m₀ s₁.mem f₀ f₁)
    (hf_pow : Fits w (2 ^ ℓ))
    (hfit : Fits w (f₁ + 3 + (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum))) :
    ∃ s₂, ExecWithin w (phase2 F) s₁ s₂
        ((21 * numDigits ℓ (ps.map weight).sum + 42) * ps.length +
          7 * numDigits ℓ (ps.map weight).sum + 42) ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₂ ∧
      s₂.regs (termIdx F) = s₁.regs (termIdx F) ∧
      HoldsNum s₂.mem (s₂.regs (wAddr F)) ℓ (ps.map weight).sum ∧
      s₂.regs (wAddr F) + (encodeNum ℓ (ps.map weight).sum).length ≤ s₂.regs (fr F) ∧
      HoldsInt s₂.mem (s₂.regs (negWAddr F)) ℓ (-((ps.map weight).sum : ℤ)) ∧
      s₂.regs (negWAddr F) + (MinCostFlow.encodeInt ℓ (-((ps.map weight).sum : ℤ))).length ≤
        s₂.regs (fr F) ∧
      f₁ ≤ s₂.regs (fr F) ∧
      s₂.regs (fr F) ≤ f₁ + 2 + (ps.length + 1) * (2 + numDigits ℓ (ps.map weight).sum) ∧
      MemUnchangedOutside s₁.mem s₂.mem f₁ (s₂.regs (fr F)) := by
  let b := bank F (m := 25) (by omega)
  have hp1 : ∃ t₁, ExecWithin w (phase2In F) s₁ t₁ 5 ∧
      t₁.mem = s₁.mem ∧ t₁.regs (b SumWeights.psLen) = ps.length ∧
      t₁.regs (b SumWeights.psAddr) = pAddr ∧ t₁.regs (b SumWeights.wtPtr) = wPtr ∧
      t₁.regs (b SumWeights.ell) = ℓ ∧ t₁.regs (b SumWeights.fr) = f₁ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → t₁.regs r = s₁.regs r) := by
    refine WP.exists_execWithin ?_
    unfold phase2In
    wram_exec [hregs.psLen_eq, hregs.psAddr_eq, hregs.wtPtr_eq, hregs.ell_eq, hfr]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩
  obtain ⟨t₁, ht1, ht1_mem, ht1_pl, ht1_pa, ht1_wp, ht1_ell, ht1_fr, ht1_low⟩ := hp1
  have hps_s1 : Block.HoldsList pAddr ps s₁.mem :=
    holdsList_of_memUnchangedOutside_left inp.ess_csr.ps_holds hframe1 inp.ps_le
  have hwt_s1 : HoldsWtPtrs s₁.mem wPtr n ℓ f₁ ps weight :=
    inp.wt_ptrs.frame_below hf0 fun a ha => hframe1.eq_of_lt ha
  have hsw := SumWeights.exec (w := w) (n := n) (ps := ps) (weight := weight) (t₁.comap b)
    (by rw [Data.comap_regs, ht1_pl]) (by rw [Data.comap_regs, ht1_ell]; exact inp.one_le_ell)
    (by rw [Data.comap_regs, ht1_ell]; exact hf_pow)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_pa]; exact hps_s1)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_pa, ht1_fr]; have := inp.ps_le; omega)
    inp.valid.ps_lt
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_wp,
          ht1_ell, ht1_fr]; exact hwt_s1)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_fr, ht1_ell]; exact hfit)
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hsw
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₁.regs r := fun r hr =>
    (caller_regs_after_rename F _ ht2_frame hr).trans (ht1_low r hr)
  obtain ⟨s₂, ht3, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exec_phase2Out F hregs ht1_mem ht1_ell ht1_fr hlow2 ht2_spec
  have ht2' : ExecWithin w (SumWeights.program.rename b) t₁ t₂
      ((21 * numDigits ℓ (ps.map weight).sum + 42) * ps.length +
        7 * numDigits ℓ (ps.map weight).sum + 34) := by
    simpa only [Data.comap_regs, ht1_ell] using ht2
  exact ⟨s₂, (ht1.seq (ht2'.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Helper: copy `ComputeMinCaps` outputs out of the callee bank in phase 3. -/
private theorem exec_phase3Out (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₂ : ℕ}
    {ps caps : List ℕ} {weight : ℕ → ℕ} {s₂ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₂)
    (hcaps_len : caps.length = k) (ht1_mem : t₁.mem = s₂.mem)
    (ht1_fr : t₁.regs (bank F (m := 20) (by omega) ComputeMinCaps.fr) = f₂)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₂.regs r)
    (ht2_spec : ComputeMinCaps.Spec (t₁.comap (bank F (m := 20) (by omega)))
      (t₂.comap (bank F (m := 20) (by omega))) ℓ (ps.map weight).sum caps) :
    ∃ s₃, ExecWithin w (phase3Out F) t₂ s₃ 2 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₃ ∧
      s₃.regs (termIdx F) = s₂.regs (termIdx F) ∧ s₃.regs (wAddr F) = s₂.regs (wAddr F) ∧
      s₃.regs (negWAddr F) = s₂.regs (negWAddr F) ∧
      s₃.regs (minCapPtr F) = f₂ ∧ s₃.regs (fr F) = f₂ + k ∧
      HoldsCapPtrs s₃.mem f₂ ℓ (f₂ + k) (caps.map fun c => min c (ps.map weight).sum) ∧
      MemUnchangedOutside s₂.mem s₃.mem f₂ (f₂ + k) := by
  have ht2_out : t₂.regs (bank F (m := 20) (by omega) ComputeMinCaps.outAddr) = f₂ := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.outAddr_eq
  have ht2_fr : t₂.regs (bank F (m := 20) (by omega) ComputeMinCaps.fr) = f₂ + k := by
    simpa only [Data.comap_regs, ht1_fr, hcaps_len] using ht2_spec.fr_eq
  refine WP.exists_execWithin ?_
  unfold phase3Out
  wram_exec [ht2_out, ht2_fr]
  refine ⟨hregs.of_eq fun r hr => ?_,
    by wram_simp [hlow2 (termIdx F) (fin_lt_of_val (by decide))],
    by wram_simp [hlow2 (wAddr F) (fin_lt_of_val (by decide))],
    by wram_simp [hlow2 (negWAddr F) (fin_lt_of_val (by decide))],
    by wram_simp, by wram_simp, ?_, ?_⟩
  · have h1 : r ≠ minCapPtr F := fin_ne_mk_of_lt (by omega)
    have h2 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
    wram_simp [h1, h2, hlow2 r (by omega)]
  · simpa only [Data.set_mem, Data.comap_mem, Data.comap_regs, ht1_fr, hcaps_len] using
      ht2_spec.holds
  · simpa only [Data.set_mem, Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr, hcaps_len] using
      ht2_spec.frame

/-- Phase 3 spec: computes `minCapPtr` via `ComputeMinCaps`. -/
private theorem exec_phase3 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ f₂ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s₂ : Data (numRegs F)}
    (inp : Inputs n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ ps ts caps weight crt ess m₀)
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₂)
    (hfr : s₂.regs (fr F) = f₂) (hf0 : f₀ ≤ f₂)
    (hframe : MemUnchangedOutside m₀ s₂.mem f₀ f₂)
    (hW : HoldsNum s₂.mem (s₂.regs (wAddr F)) ℓ (ps.map weight).sum)
    (hW_le : s₂.regs (wAddr F) + (encodeNum ℓ (ps.map weight).sum).length ≤ f₂)
    (hfit : Fits w (f₂ + k)) (hfit1 : Fits w 1) :
    ∃ s₃, ExecWithin w (phase3 F) s₂ s₃
        ((13 * numDigits ℓ (ps.map weight).sum + 30) * k + 12) ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₃ ∧
      s₃.regs (termIdx F) = s₂.regs (termIdx F) ∧
      s₃.regs (wAddr F) = s₂.regs (wAddr F) ∧
      s₃.regs (negWAddr F) = s₂.regs (negWAddr F) ∧
      s₃.regs (minCapPtr F) = f₂ ∧ s₃.regs (fr F) = f₂ + k ∧
      HoldsCapPtrs s₃.mem f₂ ℓ (f₂ + k) (caps.map fun c => min c (ps.map weight).sum) ∧
      MemUnchangedOutside s₂.mem s₃.mem f₂ (f₂ + k) := by
  let b := bank F (m := 20) (by omega)
  have hcaps_len : caps.length = k := inp.valid.caps_length.trans inp.k_eq
  have hp1 : ∃ t₁, ExecWithin w (phase3In F) s₂ t₁ 4 ∧ t₁.mem = s₂.mem ∧
      t₁.regs (b ComputeMinCaps.kReg) = k ∧ t₁.regs (b ComputeMinCaps.capPtr) = cPtr ∧
      t₁.regs (b ComputeMinCaps.wAddr) = s₂.regs (wAddr F) ∧ t₁.regs (b ComputeMinCaps.fr) = f₂ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → t₁.regs r = s₂.regs r) := by
    refine WP.exists_execWithin ?_
    unfold phase3In
    wram_exec [hregs.k_eq, hregs.capPtr_eq, hfr]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun r hr => by
      wram_simp [bank_ne_caller F _ hr]⟩
  obtain ⟨t₁, ht1, ht1_mem, ht1_k, ht1_cp, ht1_w, ht1_fr, ht1_low⟩ := hp1
  have hcaps_s2 : HoldsCapPtrs s₂.mem cPtr ℓ f₂ caps :=
    inp.caps_ptrs.frame_below hf0 fun a ha => hframe.eq_of_lt ha
  have hmc := ComputeMinCaps.exec (w := w) (ℓ := ℓ) (W := (ps.map weight).sum) (caps := caps)
    (t₁.comap b) (by rw [Data.comap_regs, ht1_k, hcaps_len]) inp.one_le_ell
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_cp, ht1_fr]
        exact hcaps_s2)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_w]; exact hW)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_w, ht1_fr]; exact hW_le)
    (by rw [Data.comap_regs, ht1_fr, hcaps_len]; exact hfit) hfit1
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hmc
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₂.regs r := fun r hr =>
    (caller_regs_after_rename F _ ht2_frame hr).trans (ht1_low r hr)
  obtain ⟨s₃, ht3, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exec_phase3Out F hregs hcaps_len ht1_mem ht1_fr hlow2 ht2_spec
  have ht2' : ExecWithin w (ComputeMinCaps.program.rename b) t₁ t₂
      ((13 * numDigits ℓ (ps.map weight).sum + 30) * k + 6) := by
    simpa only [hcaps_len] using ht2
  exact ⟨s₃, (ht1.seq (ht2'.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Helper: transport `HoldsMultiCosts` across a memory frame preserving `[0, f₀)`. -/
private theorem holdsMultiCosts_frame_below {m₀ m : ℕ → ℕ} {csPtr n k ℓ f₀ f₃ : ℕ}
    {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ}
    (hcosts : HoldsMultiCosts m₀ csPtr n k ℓ f₀ ps ts ess crt)
    (hf0 : f₀ ≤ f₃) (hframe : MemUnchangedOutside m₀ m f₀ f₃) :
    HoldsMultiCosts m csPtr n k ℓ f₃ ps ts ess crt where
  arr_le := hcosts.arr_le.trans hf0
  at_ess v hv hvlt i hi hik ht := by
    have hlt_nk : v * k + i < n * k :=
      calc v * k + i < v * k + k := Nat.add_lt_add_left hik _
        _ = (v + 1) * k := by rw [Nat.succ_mul]
        _ ≤ n * k := Nat.mul_le_mul_right k hvlt
    have hptr : m (csPtr + v * k + i) = m₀ (csPtr + v * k + i) :=
      hframe.eq_of_lt (by have := hcosts.arr_le; omega)
    obtain ⟨hnum, hle⟩ := hcosts.at_ess v hv hvlt i hi hik ht
    dsimp only; rw [hptr]
    exact ⟨hnum.of_memUnchangedOutside_left hframe (by rw [encodeNum_length] at hle; omega),
      hle.trans hf0⟩

/-- Helper: copy inputs into `BuildSplitInstance`'s callee bank in phase 4. -/
private theorem exec_phase4In (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₃ : ℕ} {ps : List ℕ}
    {s₃ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₃)
    (hfr : s₃.regs (fr F) = f₃) :
    let b := bank F (m := 29) (by omega)
    ∃ t₁, ExecWithin w (phase4In F) s₃ t₁ 14 ∧ t₁.mem = s₃.mem ∧
      t₁.regs (b BuildSplitInstance.nReg) = n ∧ t₁.regs (b BuildSplitInstance.kReg) = k ∧
      t₁.regs (b BuildSplitInstance.psLen) = ps.length ∧
      t₁.regs (b BuildSplitInstance.psAddr) = pAddr ∧
      t₁.regs (b BuildSplitInstance.tsAddr) = tAddr ∧
      t₁.regs (b BuildSplitInstance.essOff) = eOff ∧
      t₁.regs (b BuildSplitInstance.essTgt) = eTgt ∧
      t₁.regs (b BuildSplitInstance.termIdx) = s₃.regs (termIdx F) ∧
      t₁.regs (b BuildSplitInstance.wtPtr) = wPtr ∧
      t₁.regs (b BuildSplitInstance.minCapPtr) = s₃.regs (minCapPtr F) ∧
      t₁.regs (b BuildSplitInstance.costPtr) = csPtr ∧
      t₁.regs (b BuildSplitInstance.wAddr) = s₃.regs (wAddr F) ∧
      t₁.regs (b BuildSplitInstance.negWAddr) = s₃.regs (negWAddr F) ∧
      t₁.regs (b BuildSplitInstance.fr) = f₃ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → t₁.regs r = s₃.regs r) := by
  refine WP.exists_execWithin ?_
  unfold phase4In
  wram_exec [hregs.n_eq, hregs.k_eq, hregs.psLen_eq, hregs.psAddr_eq, hregs.tsAddr_eq,
    hregs.essOff_eq, hregs.essTgt_eq, hregs.wtPtr_eq, hregs.costPtr_eq, hfr]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩

/-- Helper: copy `BuildSplitInstance` outputs out of the callee bank in phase 4. -/
private theorem exec_phase4Out (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₃ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {s₃ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₃)
    (ht1_mem : t₁.mem = s₃.mem)
    (ht1_fr : t₁.regs (bank F (m := 29) (by omega) BuildSplitInstance.fr) = f₃)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₃.regs r)
    (ht2_spec : BuildSplitInstance.Spec (t₁.comap (bank F (m := 29) (by omega)))
      (t₂.comap (bank F (m := 29) (by omega))) n ℓ ps ts caps weight crt ess) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    ∃ s₄, ExecWithin w (phase4Out F) t₂ s₄ 5 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₄ ∧
      s₄.regs (termIdx F) = s₃.regs (termIdx F) ∧
      s₄.regs (numNodes F) = I.n ∧ s₄.regs (numEdges F) = I.m ∧
      s₄.regs (fr F) = f₃ + n + 4 + 5 * I.m ∧
      HoldsInstance s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ I ∧
      InstanceBelow s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ (s₄.regs (fr F)) I ∧
      MemUnchangedOutside s₃.mem s₄.mem f₃ (s₄.regs (fr F)) := by
  refine WP.exists_execWithin ?_
  unfold phase4Out
  wram_exec
  refine ⟨hregs.of_eq fun r hr => ?_,
    by wram_simp [hlow2 (termIdx F) (fin_lt_of_val (by decide))],
    by wram_simp; exact ht2_spec.numNodes_eq, by wram_simp; exact ht2_spec.numEdges_eq,
    by wram_simp; simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_eq,
    by wram_simp; exact ht2_spec.holds, by wram_simp; exact ht2_spec.below,
    by wram_simp; simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using
      ht2_spec.frame⟩
  have h1 : r ≠ demBase F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ edgeBase F := fin_ne_mk_of_lt (by omega)
  have h3 : r ≠ numNodes F := fin_ne_mk_of_lt (by omega)
  have h4 : r ≠ numEdges F := fin_ne_mk_of_lt (by omega)
  have h5 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, h3, h4, h5, hlow2 r (by omega)]

/-- Phase 4 spec: materializes `HoldsInstance` and `InstanceBelow` via `BuildSplitInstance`. -/
private theorem exec_phase4 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ f₃ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s₃ : Data (numRegs F)}
    (inp : Inputs n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ ps ts caps weight crt ess m₀)
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₃)
    (hfr : s₃.regs (fr F) = f₃) (hf0 : f₀ ≤ f₃)
    (hframe : MemUnchangedOutside m₀ s₃.mem f₀ f₃)
    (htidx : HoldsTermIdx s₃.mem (s₃.regs (termIdx F)) n ts)
    (htidx_le : s₃.regs (termIdx F) + n ≤ f₃)
    (hminCap : HoldsCapPtrs s₃.mem (s₃.regs (minCapPtr F)) ℓ f₃
      (caps.map fun c => min c (ps.map weight).sum))
    (hW : HoldsNum s₃.mem (s₃.regs (wAddr F)) ℓ (ps.map weight).sum)
    (hW_le : s₃.regs (wAddr F) + (encodeNum ℓ (ps.map weight).sum).length ≤ f₃)
    (hnegW : HoldsInt s₃.mem (s₃.regs (negWAddr F)) ℓ (-((ps.map weight).sum : ℤ)))
    (hnegW_le : s₃.regs (negWAddr F) +
      (MinCostFlow.encodeInt ℓ (-((ps.map weight).sum : ℤ))).length ≤ f₃)
    (hfit : Fits w (f₃ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m)) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    ∃ s₄, ExecWithin w (phase4 F) s₃ s₄ (5 * n + (21 * k + 32) * ps.length + 18 * k + 49) ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₄ ∧
      s₄.regs (termIdx F) = s₃.regs (termIdx F) ∧
      s₄.regs (numNodes F) = I.n ∧ s₄.regs (numEdges F) = I.m ∧
      s₄.regs (fr F) = f₃ + n + 4 + 5 * I.m ∧
      HoldsInstance s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ I ∧
      InstanceBelow s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ (s₄.regs (fr F)) I ∧
      MemUnchangedOutside s₃.mem s₄.mem f₃ (s₄.regs (fr F)) := by
  let b := bank F (m := 29) (by omega)
  obtain ⟨t₁, ht1, ht1_mem, ht1_n, ht1_k, ht1_pl, ht1_pa, ht1_ta, ht1_eo, ht1_et, ht1_ti,
    ht1_wp, ht1_mc, ht1_cp, ht1_wa, ht1_nwa, ht1_fr, ht1_low⟩ := exec_phase4In F hregs hfr
  have hess3 : HoldsEssCSR s₃.mem pAddr eOff eTgt ps ess :=
    inp.ess_csr.frame_below inp.ps_le inp.eo_le inp.et_le fun a ha => hframe.eq_of_lt ha
  have hts3 : Block.HoldsList tAddr ts s₃.mem :=
    holdsList_of_memUnchangedOutside_left inp.ts_holds hframe (inp.k_eq.symm ▸ inp.ts_le)
  have hwt3 : HoldsWtPtrs s₃.mem wPtr n ℓ f₃ ps weight :=
    inp.wt_ptrs.frame_below hf0 fun a ha => hframe.eq_of_lt ha
  have hcosts3 := holdsMultiCosts_frame_below inp.costs_ptrs hf0 hframe
  have hbi := BuildSplitInstance.exec (w := w) (n := n) (k := k) (ℓ := ℓ) (ps := ps) (ts := ts)
    (caps := caps) (weight := weight) (crt := crt) (ess := ess) (t₁.comap b) inp.valid
    (by rw [Data.comap_regs, ht1_n]) (by rw [Data.comap_regs, ht1_k]) inp.k_eq
    (by rw [Data.comap_regs, ht1_pl])
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_pa,
          ht1_eo, ht1_et]; exact hess3)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_pa, ht1_fr]; have := inp.ps_le; omega)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_eo, ht1_fr]; have := inp.eo_le; omega)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_et, ht1_fr]; have := inp.et_le; omega)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_ta]; exact hts3)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_ta, ht1_fr]; have := inp.ts_le; omega)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_ti]; exact htidx)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_ti, ht1_fr]; exact htidx_le)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_wp, ht1_fr]; exact hwt3)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_mc, ht1_fr]
        exact hminCap)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_cp, ht1_fr]
        exact hcosts3)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_wa]; exact hW)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_wa, ht1_fr]; exact hW_le)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_nwa]; exact hnegW)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_nwa, ht1_fr]; exact hnegW_le)
    (by rw [Data.comap_regs, ht1_fr]; exact hfit)
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hbi
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₃.regs r := fun r hr =>
    (caller_regs_after_rename F _ ht2_frame hr).trans (ht1_low r hr)
  obtain ⟨s₄, ht3, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exec_phase4Out F hregs ht1_mem ht1_fr hlow2 ht2_spec
  exact ⟨s₄, (ht1.seq (ht2.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Helper: copy `EncodeInstance` outputs out of the callee bank in phase 5. -/
private theorem exec_phase5Out (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₄ : ℕ}
    {ps : List ℕ} {I : MinCostFlow.Instance} {s₄ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₄)
    (hzero : ZeroAbove s₄.mem f₄) (ht1_mem : t₁.mem = s₄.mem)
    (ht1_fr : t₁.regs (bank F (m := 32) (by omega) EncodeInstance.fr) = f₄)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₄.regs r)
    (ht2_spec : EncodeInstance.Spec (t₁.comap (bank F (m := 32) (by omega)))
      (t₂.comap (bank F (m := 32) (by omega))) I) :
    ∃ s₅, ExecWithin w (phase5Out F) t₂ s₅ 3 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₅ ∧
      s₅.regs (termIdx F) = s₄.regs (termIdx F) ∧ s₅.regs (encAddr F) = f₄ ∧
      s₅.regs (ellOut F) = I.limbWidth ∧ s₅.regs (fr F) = f₄ + 1 + I.encode.length ∧
      FlowWindow s₅.mem f₄ (MinCostFlow.wordSize F.c I.encode) I.encode ∧
      MemUnchangedOutside s₄.mem s₅.mem f₄ (f₄ + 1 + I.encode.length) ∧
      ZeroAbove s₅.mem (f₄ + 1 + I.encode.length) := by
  have ht2_out : t₂.regs (bank F (m := 32) (by omega) EncodeInstance.outAddr) = f₄ := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.out_eq
  have ht2_lw : t₂.regs (bank F (m := 32) (by omega) EncodeInstance.limbW) = I.limbWidth :=
    ht2_spec.limbW_eq
  have ht2_fr :
      t₂.regs (bank F (m := 32) (by omega) EncodeInstance.fr) = f₄ + 1 + I.encode.length := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_eq
  have hfw : FlowWindow t₂.mem f₄ (MinCostFlow.wordSize F.c I.encode) I.encode := by
    have h := ht2_spec.flowWindow (by
      rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr]; exact hzero)
      (MinCostFlow.wordSize F.c I.encode)
    simpa only [Data.comap_mem, Data.comap_regs, ht1_fr] using h
  have hza : ZeroAbove t₂.mem (f₄ + 1 + I.encode.length) := by
    have h := ht2_spec.zeroAbove (by
      rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr]; exact hzero)
    simpa only [Data.comap_mem, ht2_spec.fr_eq, Data.comap_regs, ht1_fr] using h
  refine WP.exists_execWithin ?_
  unfold phase5Out
  wram_exec [ht2_out, ht2_lw, ht2_fr]
  refine ⟨hregs.of_eq fun r hr => ?_,
    by wram_simp [hlow2 (termIdx F) (fin_lt_of_val (by decide))],
    by wram_simp, by wram_simp, by wram_simp, hfw,
    by simpa only [Data.set_mem, Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using
      ht2_spec.frame, hza⟩
  have h1 : r ≠ encAddr F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ ellOut F := fin_ne_mk_of_lt (by omega)
  have h3 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, h3, hlow2 r (by omega)]

/-- Phase 5 spec: encodes `I` at `b₀ = f₄` via `EncodeInstance`, producing `FlowWindow`. -/
private theorem exec_phase5 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₄ : ℕ}
    {ps : List ℕ} {I : MinCostFlow.Instance} {s₄ : Data (numRegs F)}
    (hI : I.IsValid) (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₄)
    (hnn : s₄.regs (numNodes F) = I.n) (hne : s₄.regs (numEdges F) = I.m)
    (hfr : s₄.regs (fr F) = f₄)
    (hinst : HoldsInstance s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ I)
    (hbelow : InstanceBelow s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ f₄ I)
    (hzero : ZeroAbove s₄.mem f₄)
    (hfit : Fits w (f₄ + 1 + I.encode.length)) :
    ∃ s₅, ExecWithin w (phase5 F) s₄ s₅ (77 * I.bitLength + 145) ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₅ ∧
      s₅.regs (termIdx F) = s₄.regs (termIdx F) ∧
      s₅.regs (encAddr F) = f₄ ∧ s₅.regs (ellOut F) = I.limbWidth ∧
      s₅.regs (fr F) = f₄ + 1 + I.encode.length ∧
      FlowWindow s₅.mem f₄ (MinCostFlow.wordSize F.c I.encode) I.encode ∧
      MemUnchangedOutside s₄.mem s₅.mem f₄ (f₄ + 1 + I.encode.length) ∧
      ZeroAbove s₅.mem (f₄ + 1 + I.encode.length) := by
  let b := bank F (m := 32) (by omega)
  have hp1 : ∃ t₁, ExecWithin w (phase5In F) s₄ t₁ 6 ∧ t₁.mem = s₄.mem ∧
      t₁.regs (b EncodeInstance.nReg) = I.n ∧ t₁.regs (b EncodeInstance.mReg) = I.m ∧
      t₁.regs (b EncodeInstance.edgeBase) = s₄.regs (edgeBase F) ∧
      t₁.regs (b EncodeInstance.demBase) = s₄.regs (demBase F) ∧
      t₁.regs (b EncodeInstance.ellIn) = ℓ ∧ t₁.regs (b EncodeInstance.fr) = f₄ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → t₁.regs r = s₄.regs r) := by
    refine WP.exists_execWithin ?_
    unfold phase5In
    wram_exec [hnn, hne, hregs.ell_eq, hfr]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩
  obtain ⟨t₁, ht1, ht1_mem, ht1_n, ht1_m, ht1_eb, ht1_db, ht1_ell, ht1_fr, ht1_low⟩ := hp1
  have hf_ends := EncodeInstance.fits_ends_of_isValid hI hf_pow'
  have henc := EncodeInstance.exec (w := w) (I := I) (t₁.comap b)
    (by rw [Data.comap_regs, ht1_ell]; exact hℓ) (by rw [Data.comap_regs, ht1_ell]; exact hf_pow)
    hf_pow' hf_ends (by rw [Data.comap_regs, ht1_fr]; exact hfit)
    (by rw [Data.comap_regs, ht1_n]) (by rw [Data.comap_regs, ht1_m])
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_eb,
          ht1_db, ht1_ell]; exact hinst)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs, Data.comap_regs,
          ht1_mem, ht1_eb, ht1_db, ht1_ell, ht1_fr]; exact hbelow)
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) henc
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₄.regs r := fun r hr =>
    (caller_regs_after_rename F _ ht2_frame hr).trans (ht1_low r hr)
  obtain ⟨s₅, ht3, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exec_phase5Out F hregs hzero ht1_mem ht1_fr hlow2 ht2_spec
  have hlen_le := instance_encode_length_le_bitLength I
  have hdig_le := instanceInputDigits_le_bitLength hℓ I
  have ht2_0 : ExecWithin w (EncodeInstance.program.rename b) t₁ t₂
      (26 * I.encode.length + 17 * instanceInputDigits ℓ I + 8 * I.bitLength + 54) := by
    simpa only [Data.comap_regs, ht1_ell] using ht2
  have ht2' : ExecWithin w (EncodeInstance.program.rename b) t₁ t₂ (77 * I.bitLength + 132) :=
    ht2_0.mono (by omega)
  exact ⟨s₅, (ht1.seq (ht2'.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Helper: copy `callFlow` outputs out of the callee bank and advance `fr` in phase 6. -/
private theorem exec_phase6Out (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₄ : ℕ}
    {ps : List ℕ} {I : MinCostFlow.Instance} {s₅ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₅)
    (henc : s₅.regs (encAddr F) = f₄) (hzero : ZeroAbove s₅.mem (f₄ + 1 + I.encode.length))
    (hfit : Fits w (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode)) (ht1_mem : t₁.mem = s₅.mem)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₅.regs r)
    (hpost : FlowCallPost F I f₄ t₁.mem
      (t₂.comap (bank F (m := flowRegs F) (le_max_right 33 (flowRegs F))))) :
    ∃ s₆, ExecWithin w (phase6Out F) t₂ s₆ 4 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₆ ∧
      s₆.regs (termIdx F) = s₅.regs (termIdx F) ∧ s₆.regs (ellOut F) = s₅.regs (ellOut F) ∧
      s₆.regs (fr F) = f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode ∧
      outputList s₆.mem (s₆.regs (flowOut F)) = F.answer I ∧
      I.IsCorrectAnswer (F.answer I) ∧
      s₆.regs (flowOut F) + 1 + (F.answer I).length ≤ f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode ∧
      MemUnchangedOutside s₅.mem s₆.mem f₄ (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode) ∧
      ZeroAbove s₆.mem (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode) := by
  have ht2_w : t₂.regs (bank F (m := flowRegs F) (le_max_right 33 (flowRegs F))
      (FlowReg.width F)) = MinCostFlow.wordSize F.c I.encode := hpost.width_eq
  have hshl : 1 <<< MinCostFlow.wordSize F.c I.encode = 2 ^ MinCostFlow.wordSize F.c I.encode := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hf1 : Fits w 1 :=
    hfit.of_le (by have := Nat.two_pow_pos (MinCostFlow.wordSize F.c I.encode); omega)
  have hf_pow : Fits w (2 ^ MinCostFlow.wordSize F.c I.encode) := hfit.of_le (by omega)
  have hframe2 :
      MemUnchangedOutside s₅.mem t₂.mem f₄ (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode) :=
    fun a ha => (hpost.mem_frame a (by omega)).trans (congrFun ht1_mem a)
  have hlen_lt : 1 + I.encode.length < 2 ^ MinCostFlow.wordSize F.c I.encode := by
    have := FlowOracle.lt_two_pow_wordSize F.c_pos I.encode; omega
  have hza2 : ZeroAbove t₂.mem (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode) :=
    fun a ha => (hframe2.eq_of_ge ha).trans (hzero a (by omega))
  have hpost_end :
      t₂.regs (bank F (m := flowRegs F) (le_max_right 33 (flowRegs F)) (FlowReg.outAddr F)) +
        (F.answer I).length < f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode := hpost.outAddr_end_lt
  have ht2_enc : t₂.regs (encAddr F) = f₄ :=
    (hlow2 (encAddr F) (fin_lt_of_val (by decide))).trans henc
  refine WP.exists_execWithin ?_
  unfold phase6Out
  wram_exec [ht2_w, ht2_enc, hshl, hf1, hf_pow, hfit]
  refine ⟨hregs.of_eq fun r hr => ?_,
    by wram_simp [hlow2 (termIdx F) (fin_lt_of_val (by decide))],
    by wram_simp [hlow2 (ellOut F) (fin_lt_of_val (by decide))], by wram_simp,
    by wram_simp; exact hpost.output_eq, hpost.isCorrect,
    by wram_simp; omega, hframe2, hza2⟩
  have h1 : r ≠ flowOut F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ tmp F := fin_ne_mk_of_lt (by omega)
  have h3 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, h3, hlow2 r (by omega)]

/-- Phase 6 spec: invokes `RAM.callFlow F` at `f₄` and advances `fr` to `f₄ + 2 ^ wordSize`. -/
private theorem exec_phase6 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₄ : ℕ}
    {ps : List ℕ} {I : MinCostFlow.Instance} {s₅ : Data (numRegs F)}
    (hI : I.IsValid) (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₅)
    (henc : s₅.regs (encAddr F) = f₄)
    (hfw : FlowWindow s₅.mem f₄ (MinCostFlow.wordSize F.c I.encode) I.encode)
    (hzero : ZeroAbove s₅.mem (f₄ + 1 + I.encode.length))
    (hfit : Fits w (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode)) :
    ∃ s₆ T, ExecWithin w (phase6 F) s₅ s₆ T ∧
      (T : ℝ) ≤
        (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε I + I.encode.length + 1) + 5 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₆ ∧
      s₆.regs (termIdx F) = s₅.regs (termIdx F) ∧
      s₆.regs (ellOut F) = s₅.regs (ellOut F) ∧
      s₆.regs (fr F) = f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode ∧
      outputList s₆.mem (s₆.regs (flowOut F)) = F.answer I ∧
      I.IsCorrectAnswer (F.answer I) ∧
      s₆.regs (flowOut F) + 1 + (F.answer I).length ≤ f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode ∧
      MemUnchangedOutside s₅.mem s₆.mem f₄ (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode) ∧
      ZeroAbove s₆.mem (f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode) := by
  let b := bank F (m := flowRegs F) (le_max_right 33 (flowRegs F))
  have hp1 : ∃ t₁, ExecWithin w (phase6In F) s₅ t₁ 1 ∧ t₁.mem = s₅.mem ∧
      t₁.regs (b (FlowReg.base F)) = f₄ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → t₁.regs r = s₅.regs r) := by
    refine WP.exists_execWithin ?_
    unfold phase6In
    wram_exec [henc]
    exact ⟨rfl, by wram_simp, fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩
  obtain ⟨t₁, ht1, ht1_mem, ht1_base, ht1_low⟩ := hp1
  have hwin : f₄ + 2 ^ MinCostFlow.wordSize F.c I.encode ≤ 2 ^ w := (fits_iff.mp hfit).le
  obtain ⟨t₂, T₀, ht2, ⟨hpost, ht2_frame⟩, hT₀⟩ := exec_callFlow_rename F b (bank_injective F _)
    hI ht1_base (ht1_mem.symm ▸ hfw) hwin
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₅.regs r := fun r hr =>
    (caller_regs_after_rename F _ ht2_frame hr).trans (ht1_low r hr)
  obtain ⟨s₆, ht3, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exec_phase6Out F hregs henc hzero hfit ht1_mem hlow2 hpost
  refine ⟨s₆, 1 + (T₀ + 4), ht1.seq (ht2.seq ht3), ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  push_cast; linarith

/-- Helper: copy inputs into `ExtractMatrices`'s callee bank in phase 7. -/
private theorem exec_phase7In (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₅ : ℕ} {ps : List ℕ}
    {s₆ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₆)
    (hfr : s₆.regs (fr F) = f₅) :
    let b := bank F (m := 33) (by omega)
    ∃ t₁, ExecWithin w (phase7In F) s₆ t₁ 9 ∧
      t₁.mem = s₆.mem ∧ t₁.regs (b ExtractMatrices.nReg) = n ∧
      t₁.regs (b ExtractMatrices.kReg) = k ∧ t₁.regs (b ExtractMatrices.psLen) = ps.length ∧
      t₁.regs (b ExtractMatrices.psAddr) = pAddr ∧ t₁.regs (b ExtractMatrices.essOff) = eOff ∧
      t₁.regs (b ExtractMatrices.essTgt) = eTgt ∧
      t₁.regs (b ExtractMatrices.termIdx) = s₆.regs (termIdx F) ∧
      t₁.regs (b ExtractMatrices.outAddr) = s₆.regs (flowOut F) ∧
      t₁.regs (b ExtractMatrices.fr) = f₅ ∧
      (∀ r : Fin (numRegs F), r.1 < 27 → t₁.regs r = s₆.regs r) := by
  refine WP.exists_execWithin ?_
  unfold phase7In
  wram_exec [hregs.n_eq, hregs.k_eq, hregs.psLen_eq, hregs.psAddr_eq, hregs.essOff_eq,
    hregs.essTgt_eq, hfr]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩

/-- Helper: copy `ExtractMatrices` outputs out of the callee bank in phase 7. -/
private theorem exec_phase7Out (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₅ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {s₆ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₆)
    (hzero : ZeroAbove s₆.mem f₅) (ht1_mem : t₁.mem = s₆.mem)
    (ht1_fr : t₁.regs (bank F (m := 33) (by omega) ExtractMatrices.fr) = f₅)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₆.regs r)
    (ht2_spec : ExtractMatrices.Spec (t₁.comap (bank F (m := 33) (by omega)))
      (t₂.comap (bank F (m := 33) (by omega))) n k ps ts caps weight crt ess
      (F.answer (splitCostFlowInstance n ps ts caps weight crt ess))) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    ∃ y, ExecWithin w (phase7Out F) t₂ y 4 ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps y ∧
      y.regs (ellOut F) = s₆.regs (ellOut F) ∧ f₅ ≤ y.regs (fr F) ∧
      y.regs (fr F) ≤ f₅ + I.m + 2 * (n * k) ∧
      MemUnchangedOutside s₆.mem y.mem f₅ (y.regs (fr F)) ∧ ZeroAbove y.mem (y.regs (fr F)) ∧
      ((y.regs (feasible F) = 0 ∧ decodeFlowAnswer I (F.answer I) = none) ∨
        (y.regs (feasible F) = 1 ∧ ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
          HoldsPosMatrix y.mem (y.regs (posAddr F)) n k ts
            (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
          HoldsFlowPtrMatrix y.mem (y.regs (ptrAddr F)) n k I.limbWidth (y.regs (fr F)) ts
            I.edges vals ∧
          y.regs (posAddr F) + n * k ≤ y.regs (fr F) ∧
          y.regs (ptrAddr F) + n * k ≤ y.regs (fr F))) := by
  have ht2_fr_ge : f₅ ≤ t₂.regs (bank F (m := 33) (by omega) ExtractMatrices.fr) := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_ge
  have ht2_fr_le :
      t₂.regs (bank F (m := 33) (by omega) ExtractMatrices.fr) ≤
        f₅ + (splitCostFlowInstance n ps ts caps weight crt ess).m + 2 * (n * k) := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_le
  have ht2_frame_mem : MemUnchangedOutside s₆.mem t₂.mem f₅
      (t₂.regs (bank F (m := 33) (by omega) ExtractMatrices.fr)) := by
    simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using ht2_spec.frame
  refine WP.exists_execWithin ?_
  unfold phase7Out
  wram_exec
  refine ⟨hregs.of_eq fun r hr => ?_, by wram_simp [hlow2 (ellOut F) (fin_lt_of_val (by decide))],
    by wram_simp [ht2_fr_ge], by wram_simp [ht2_fr_le], by wram_simp [ht2_frame_mem],
    by wram_simp; exact hzero.of_frontier_step ht2_frame_mem ht2_fr_ge, ?_⟩
  · have h1 : r ≠ feasible F := fin_ne_mk_of_lt (by omega)
    have h2 : r ≠ posAddr F := fin_ne_mk_of_lt (by omega)
    have h3 : r ≠ ptrAddr F := fin_ne_mk_of_lt (by omega)
    have h4 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
    wram_simp [h1, h2, h3, h4, hlow2 r (by omega)]
  · wram_simp; exact ht2_spec.outcome

/-- Phase 7 spec: runs `ExtractMatrices` on `flowOut` at `f₅` and finishes `SplitCostFromEss`. -/
private theorem exec_phase7 (F : FlowOracle)
    {w n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ f₅ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s₆ : Data (numRegs F)}
    (inp : Inputs n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr f₀ ps ts caps weight crt ess m₀)
    (hregs : InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps s₆)
    (hfr : s₆.regs (fr F) = f₅) (hf0 : f₀ ≤ f₅)
    (hframe : MemUnchangedOutside m₀ s₆.mem f₀ f₅)
    (htidx : HoldsTermIdx s₆.mem (s₆.regs (termIdx F)) n ts)
    (htidx_le : s₆.regs (termIdx F) + n ≤ f₅)
    (hout_mem : outputList s₆.mem (s₆.regs (flowOut F)) =
      F.answer (splitCostFlowInstance n ps ts caps weight crt ess))
    (hout_ok : (splitCostFlowInstance n ps ts caps weight crt ess).IsCorrectAnswer
      (F.answer (splitCostFlowInstance n ps ts caps weight crt ess)))
    (hout_le : s₆.regs (flowOut F) + 1 +
      (F.answer (splitCostFlowInstance n ps ts caps weight crt ess)).length ≤ f₅)
    (hzero : ZeroAbove s₆.mem f₅)
    (hfit : Fits w (f₅ + (splitCostFlowInstance n ps ts caps weight crt ess).m + 2 * (n * k))) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    ∃ y, ExecWithin w (phase7 F) s₆ y (9 * I.m + (20 * k + 12) * ps.length + 43) ∧
      InputRegs F n k ℓ pAddr tAddr eOff eTgt cPtr wPtr csPtr ps y ∧
      y.regs (ellOut F) = s₆.regs (ellOut F) ∧
      f₅ ≤ y.regs (fr F) ∧ y.regs (fr F) ≤ f₅ + I.m + 2 * (n * k) ∧
      MemUnchangedOutside s₆.mem y.mem f₅ (y.regs (fr F)) ∧
      ZeroAbove y.mem (y.regs (fr F)) ∧
      ((y.regs (feasible F) = 0 ∧ decodeFlowAnswer I (F.answer I) = none) ∨
        (y.regs (feasible F) = 1 ∧ ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
          HoldsPosMatrix y.mem (y.regs (posAddr F)) n k ts
            (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
          HoldsFlowPtrMatrix y.mem (y.regs (ptrAddr F)) n k I.limbWidth (y.regs (fr F)) ts
            I.edges vals ∧
          y.regs (posAddr F) + n * k ≤ y.regs (fr F) ∧
          y.regs (ptrAddr F) + n * k ≤ y.regs (fr F))) := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  let b := bank F (m := 33) (by omega)
  obtain ⟨t₁, ht1, ht1_mem, ht1_n, ht1_k, ht1_pl, ht1_pa, ht1_eo, ht1_et, ht1_ti, ht1_fo, ht1_fr,
    ht1_low⟩ := exec_phase7In F hregs hfr
  have hess6 : HoldsEssCSR s₆.mem pAddr eOff eTgt ps ess :=
    inp.ess_csr.frame_below inp.ps_le inp.eo_le inp.et_le fun a ha => hframe.eq_of_lt ha
  have hem := ExtractMatrices.exec (w := w) (n := n) (k := k) (ps := ps) (ts := ts) (caps := caps)
    (weight := weight) (crt := crt) (ess := ess) (out := F.answer I) (t₁.comap b) inp.valid
    (by rw [Data.comap_regs, ht1_n]) (by rw [Data.comap_regs, ht1_k]) inp.k_eq
    (by rw [Data.comap_regs, ht1_pl])
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_pa,
          ht1_eo, ht1_et]; exact hess6)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_pa, ht1_fr]; have := inp.ps_le; omega)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_eo, ht1_fr]; have := inp.eo_le; omega)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_et, ht1_fr]; have := inp.et_le; omega)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_ti]; exact htidx)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_ti, ht1_fr]; exact htidx_le)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fo]; exact hout_mem) hout_ok
    (by rw [Data.comap_regs, Data.comap_regs, ht1_fo, ht1_fr]; exact hout_le)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr]; exact hzero)
    (by rw [Data.comap_regs, ht1_fr]; exact hfit)
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hem
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 27 → t₂.regs r = s₆.regs r := fun r hr =>
    (caller_regs_after_rename F _ ht2_frame hr).trans (ht1_low r hr)
  obtain ⟨y, ht3, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exec_phase7Out F hregs hzero ht1_mem ht1_fr hlow2 ht2_spec
  exact ⟨y, (ht1.seq (ht2.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6, h7⟩

/-- Sum of the seven phase instruction counts is bounded by `overheadTime`. -/
private theorem overheadTime_ge (n k ℓ : ℕ) (ps : List ℕ) (I : MinCostFlow.Instance) (W : ℕ) :
    (7 * k + 13) +
      ((21 * numDigits ℓ W + 42) * ps.length + 7 * numDigits ℓ W + 42) +
      ((13 * numDigits ℓ W + 30) * k + 12) +
      (5 * n + (21 * k + 32) * ps.length + 18 * k + 49) +
      (77 * I.bitLength + 145) + 5 +
      (9 * I.m + (20 * k + 12) * ps.length + 43) ≤ overheadTime n k ℓ ps I W := by
  unfold overheadTime
  have hmul1 : (21 * numDigits ℓ W + 42) * ps.length + (21 * k + 32) * ps.length +
      (20 * k + 12) * ps.length = (21 * numDigits ℓ W + 41 * k + 86) * ps.length := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  have hmul2 : 7 * k + (13 * numDigits ℓ W + 30) * k + 18 * k =
      (13 * numDigits ℓ W + 55) * k := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  omega

/-- Helper: compose phases 1 through 4 of `SplitCostFromEss.program F`, producing the
materialized flow instance `I` and terminal-index table below `s₄.regs (fr F)`. -/
private theorem exec_phases1_to_4 (F : FlowOracle)
    {w n k ℓ : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {x : Data (numRegs F)}
    (inp : Inputs n k ℓ (x.regs (psAddr F)) (x.regs (tsAddr F)) (x.regs (essOff F))
      (x.regs (essTgt F)) (x.regs (capPtr F)) (x.regs (wtPtr F)) (x.regs (costPtr F))
      (x.regs (fr F)) ps ts caps weight crt ess x.mem)
    (hregs0 : InputRegs F n k ℓ (x.regs (psAddr F)) (x.regs (tsAddr F)) (x.regs (essOff F))
      (x.regs (essTgt F)) (x.regs (capPtr F)) (x.regs (wtPtr F)) (x.regs (costPtr F)) ps x)
    (hf_pow : Fits w (2 ^ ℓ))
    (hfit : Fits w (x.regs (fr F) + memBound F n k ℓ ps
      (splitCostFlowInstance n ps ts caps weight crt ess) (ps.map weight).sum)) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let W := (ps.map weight).sum
    ∃ s₄, (∀ {z T'}, ExecWithin w (ram[ ⟪phase5 F⟫; ⟪phase6 F⟫; ⟪phase7 F⟫ ]) s₄ z T' →
        ExecWithin w (program F) x z
          ((7 * k + 13) +
            (((21 * numDigits ℓ W + 42) * ps.length + 7 * numDigits ℓ W + 42) +
              (((13 * numDigits ℓ W + 30) * k + 12) +
                ((5 * n + (21 * k + 32) * ps.length + 18 * k + 49) + T'))))) ∧
      InputRegs F n k ℓ (x.regs (psAddr F)) (x.regs (tsAddr F)) (x.regs (essOff F))
        (x.regs (essTgt F)) (x.regs (capPtr F)) (x.regs (wtPtr F)) (x.regs (costPtr F)) ps s₄ ∧
      s₄.regs (termIdx F) = x.regs (fr F) ∧ s₄.regs (numNodes F) = I.n ∧
      s₄.regs (numEdges F) = I.m ∧ x.regs (fr F) + n ≤ s₄.regs (fr F) ∧
      s₄.regs (fr F) ≤ x.regs (fr F) + 2 * n + k + 6 +
        (ps.length + 1) * (2 + numDigits ℓ W) + 5 * I.m ∧
      HoldsTermIdx s₄.mem (x.regs (fr F)) n ts ∧
      HoldsInstance s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ I ∧
      InstanceBelow s₄.mem (s₄.regs (edgeBase F)) (s₄.regs (demBase F)) ℓ (s₄.regs (fr F)) I ∧
      MemUnchangedOutside x.mem s₄.mem (x.regs (fr F)) (s₄.regs (fr F)) ∧
      ZeroAbove s₄.mem (s₄.regs (fr F)) := by
  have hfit1 : Fits w 1 := hf_pow.of_le Nat.one_le_two_pow
  have hws_pos := Nat.two_pow_pos
    (MinCostFlow.wordSize F.c (splitCostFlowInstance n ps ts caps weight crt ess).encode)
  obtain ⟨s₁, hs1, hr1, hti1, hfr1, htidx1, hfrm1⟩ :=
    exec_phase1 F inp hregs0 rfl (hfit.of_le (by unfold memBound; omega)) hfit1
  obtain ⟨s₂, hs2, hr2, hti2, hW2, hW2_le, hNW2, hNW2_le, hfr2_ge, hfr2_le, hfrm2⟩ :=
    exec_phase2 F inp hr1 hfr1 (by omega) hfrm1 hf_pow (hfit.of_le (by unfold memBound; omega))
  have hfrm02 : MemUnchangedOutside x.mem s₂.mem (x.regs (fr F)) (s₂.regs (fr F)) :=
    hfrm1.trans_adj hfrm2 (by omega) hfr2_ge
  obtain ⟨s₃, hs3, hr3, hti3, hwa3, hnwa3, hmc3, hfr3, hminCap3, hfrm3⟩ :=
    exec_phase3 F inp hr2 rfl (by omega) hfrm02 hW2 hW2_le
      (hfit.of_le (by unfold memBound; omega)) hfit1
  have hfrm03 : MemUnchangedOutside x.mem s₃.mem (x.regs (fr F)) (s₂.regs (fr F) + k) :=
    hfrm02.trans_adj hfrm3 (by omega) (by omega)
  have htidx3 : HoldsTermIdx s₃.mem (s₃.regs (termIdx F)) n ts := by
    rw [hti3, hti2, hti1]
    exact htidx1.frame_below le_rfl fun a ha =>
      (hfrm2.trans_adj hfrm3 hfr2_ge (by omega)).eq_of_lt ha
  have hW3 : HoldsNum s₃.mem (s₃.regs (wAddr F)) ℓ (ps.map weight).sum :=
    hwa3 ▸ hW2.of_memUnchangedOutside_left hfrm3 (by rw [encodeNum_length] at hW2_le; omega)
  have hNW3 : HoldsInt s₃.mem (s₃.regs (negWAddr F)) ℓ (-((ps.map weight).sum : ℤ)) :=
    hnwa3 ▸ hNW2.of_memUnchangedOutside_left hfrm3 (by rw [encodeInt_length] at hNW2_le; omega)
  obtain ⟨s₄, hs4, hr4, hti4, hnn4, hne4, hfr4, hinst4, hbelow4, hfrm4⟩ :=
    exec_phase4 F inp hr3 hfr3 (by omega) hfrm03 htidx3 (by rw [hti3, hti2, hti1]; omega)
      (hmc3 ▸ hminCap3) hW3 (by rw [hwa3]; omega) hNW3 (by rw [hnwa3]; omega)
      (hfit.of_le (by unfold memBound; omega))
  have hfrm04 : MemUnchangedOutside x.mem s₄.mem (x.regs (fr F)) (s₄.regs (fr F)) :=
    hfrm03.trans_adj hfrm4 (by omega) (by omega)
  have htidx4 : HoldsTermIdx s₄.mem (x.regs (fr F)) n ts := by
    rw [← hti1, ← hti2, ← hti3]
    exact htidx3.frame_below (by rw [hti3, hti2, hti1]; omega) fun a ha => hfrm4.eq_of_lt ha
  exact ⟨s₄, fun h => hs1.seq (hs2.seq (hs3.seq (hs4.seq h))), hr4, by omega, hnn4, hne4, by omega,
    by omega, htidx4, hinst4, hbelow4, hfrm04, inp.zero_above.of_frontier_step hfrm04 (by omega)⟩

/-- Helper: assemble `SplitCostFromEss.Spec` from the postconditions of phases 5–7. -/
private theorem exec_mkSpec (F : FlowOracle)
    {n k ℓ : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {x y : Data (numRegs F)}
    (hn : x.regs (nReg F) = n) (hk : x.regs (kReg F) = k) (hk_eq : ts.length = k)
    (hℓ_reg : x.regs (ell F) = ℓ)
    (hry : InputRegs F n k ℓ (x.regs (psAddr F)) (x.regs (tsAddr F)) (x.regs (essOff F))
      (x.regs (essTgt F)) (x.regs (capPtr F)) (x.regs (wtPtr F)) (x.regs (costPtr F)) ps y)
    (hfr_ge : x.regs (fr F) ≤ y.regs (fr F))
    (hfr_le : y.regs (fr F) ≤ x.regs (fr F) + memBound F n k ℓ ps
      (splitCostFlowInstance n ps ts caps weight crt ess) (ps.map weight).sum)
    (hfrm0y : MemUnchangedOutside x.mem y.mem (x.regs (fr F)) (y.regs (fr F)))
    (hza7 : ZeroAbove y.mem (y.regs (fr F)))
    (heo : y.regs (ellOut F) = (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth)
    (hout7 : let I := splitCostFlowInstance n ps ts caps weight crt ess
      (y.regs (feasible F) = 0 ∧ decodeFlowAnswer I (F.answer I) = none) ∨
        (y.regs (feasible F) = 1 ∧ ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
          HoldsPosMatrix y.mem (y.regs (posAddr F)) n k ts
            (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
          HoldsFlowPtrMatrix y.mem (y.regs (ptrAddr F)) n k I.limbWidth (y.regs (fr F)) ts
            I.edges vals ∧
          y.regs (posAddr F) + n * k ≤ y.regs (fr F) ∧
          y.regs (ptrAddr F) + n * k ≤ y.regs (fr F))) :
    Spec F x y n k ℓ ps ts caps weight crt ess := by
  have hres : (y.regs (feasible F) = 0 ∧
      decodeFlowAnswer (splitCostFlowInstance n ps ts caps weight crt ess)
        (F.answer (splitCostFlowInstance n ps ts caps weight crt ess)) = none) ∨
      (y.regs (feasible F) = 1 ∧
        y.regs (ellOut F) = (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth ∧
        ∃ vals, decodeFlowAnswer (splitCostFlowInstance n ps ts caps weight crt ess)
          (F.answer (splitCostFlowInstance n ps ts caps weight crt ess)) = some vals ∧
          HoldsPosMatrix y.mem (y.regs (posAddr F)) n ts.length ts
            (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
          HoldsFlowPtrMatrix y.mem (y.regs (ptrAddr F)) n ts.length
            (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth (y.regs (fr F)) ts
            (splitCostFlowInstance n ps ts caps weight crt ess).edges vals) := by
    rcases hout7 with h0 | ⟨h1, vals, hdec, hpos, hptr, _, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, heo, vals, hdec, hk_eq ▸ hpos, hk_eq ▸ hptr⟩
  have hpos_le : 0 < y.regs (feasible F) → y.regs (posAddr F) + n * k ≤ y.regs (fr F) :=
    fun hpos => hout7.elim (fun ⟨h0, _⟩ => by omega) (fun ⟨_, _, _, _, _, hpl, _⟩ => hpl)
  have hptr_le : 0 < y.regs (feasible F) → y.regs (ptrAddr F) + n * k ≤ y.regs (fr F) :=
    fun hpos => hout7.elim (fun ⟨h0, _⟩ => by omega) (fun ⟨_, _, _, _, _, _, hpl⟩ => hpl)
  exact ⟨⟨hfr_ge, fun a ha => hfrm0y.eq_of_lt ha, hza7, hres⟩, hfr_le, hza7, hfrm0y, heo,
    hpos_le, hptr_le, hry.n_eq.trans hn.symm, hry.k_eq.trans hk.symm, hry.ell_eq.trans hℓ_reg.symm⟩

/-- Main execution specification of `SplitCostFromEss.program F`: computes a minimum-cost
split-assignment from precomputed essential lists via `RAM.callFlow F`, satisfying
`SplitCostFromEssPost` within `overheadTime + flowCallConst F * (timeBound + |I.encode| + 1)`
instructions. -/
theorem exec (F : FlowOracle) {w n k ℓ : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} (x : Data (numRegs F))
    (hvalid : SplitCostNetValid n ps ts caps ess)
    (hn : x.regs (nReg F) = n) (hk : x.regs (kReg F) = k) (hk_eq : ts.length = k)
    (hℓ_reg : x.regs (ell F) = ℓ) (hℓ : 1 ≤ ℓ) (hpsLen : x.regs (psLen F) = ps.length)
    (hess : HoldsEssCSR x.mem (x.regs (psAddr F)) (x.regs (essOff F)) (x.regs (essTgt F)) ps ess)
    (hps_le : x.regs (psAddr F) + ps.length ≤ x.regs (fr F))
    (heo_le : x.regs (essOff F) + (ps.length + 1) ≤ x.regs (fr F))
    (het_le : x.regs (essTgt F) + essTotal ps ess ≤ x.regs (fr F))
    (hts : Block.HoldsList (x.regs (tsAddr F)) ts x.mem)
    (hts_le : x.regs (tsAddr F) + k ≤ x.regs (fr F))
    (hcaps : HoldsCapPtrs x.mem (x.regs (capPtr F)) ℓ (x.regs (fr F)) caps)
    (hwt : HoldsWtPtrs x.mem (x.regs (wtPtr F)) n ℓ (x.regs (fr F)) ps weight)
    (hcosts : HoldsMultiCosts x.mem (x.regs (costPtr F)) n k ℓ (x.regs (fr F)) ps ts ess crt)
    (hzero : ZeroAbove x.mem (x.regs (fr F)))
    (hf_pow : Fits w (2 ^ ℓ))
    (hf_pow' : Fits w (2 ^ (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth))
    (hfit : Fits w (x.regs (fr F) + memBound F n k ℓ ps
      (splitCostFlowInstance n ps ts caps weight crt ess) (ps.map weight).sum)) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let W := (ps.map weight).sum
    ∃ y T, ExecWithin w (program F) x y T ∧
      Spec F x y n k ℓ ps ts caps weight crt ess ∧
      (T : ℝ) ≤ (overheadTime n k ℓ ps I W : ℝ) +
        (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε I + I.encode.length + 1) := by
  dsimp only
  have hI : (splitCostFlowInstance n ps ts caps weight crt ess).IsValid :=
    splitCostFlowInstance_isValid hvalid
  have hws_lt := FlowOracle.lt_two_pow_wordSize F.c_pos
    (splitCostFlowInstance n ps ts caps weight crt ess).encode
  have inp : Inputs n k ℓ (x.regs (psAddr F)) (x.regs (tsAddr F)) (x.regs (essOff F))
      (x.regs (essTgt F)) (x.regs (capPtr F)) (x.regs (wtPtr F)) (x.regs (costPtr F))
      (x.regs (fr F)) ps ts caps weight crt ess x.mem :=
    ⟨hvalid, hk_eq, hℓ, hess, hps_le, heo_le, het_le, hts, hts_le, hcaps, hwt, hcosts, hzero⟩
  have hregs0 : InputRegs F n k ℓ (x.regs (psAddr F)) (x.regs (tsAddr F)) (x.regs (essOff F))
      (x.regs (essTgt F)) (x.regs (capPtr F)) (x.regs (wtPtr F)) (x.regs (costPtr F)) ps x :=
    ⟨hn, hk, hℓ_reg, hpsLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s₄, hs14, hr4, hti4, hnn4, hne4, hfr4_ge, hfr4_le, htidx4, hinst4, hbelow4, hfrm04,
    hza4⟩ := exec_phases1_to_4 F inp hregs0 hf_pow hfit
  obtain ⟨s₅, hs5, hr5, hti5, henc5, heo5, hfr5, hfw5, hfrm5, hza5⟩ :=
    exec_phase5 F hI hℓ hf_pow hf_pow' hr4 hnn4 hne4 rfl hinst4 hbelow4 hza4
      (hfit.of_le (by unfold memBound; omega))
  obtain ⟨s₆, T₆, hs6, hT₆, hr6, hti6, heo6, hfr6, hout6, hok6, hout6_le, hfrm6, hza6⟩ :=
    exec_phase6 F hI hr5 henc5 hfw5 hza5 (hfit.of_le (by unfold memBound; omega))
  have hfrm46 : MemUnchangedOutside s₄.mem s₆.mem (s₄.regs (fr F)) (s₆.regs (fr F)) :=
    fun a ha => (hfrm6 a (by omega)).trans (hfrm5 a (by omega))
  have hfrm06 : MemUnchangedOutside x.mem s₆.mem (x.regs (fr F)) (s₆.regs (fr F)) :=
    hfrm04.trans_adj hfrm46 (by omega) (by omega)
  have htidx6 : HoldsTermIdx s₆.mem (s₆.regs (termIdx F)) n ts := by
    rw [hti6, hti5, hti4]
    exact htidx4.frame_below (by omega) fun a ha => hfrm46.eq_of_lt ha
  obtain ⟨y, hs7, hry, heo7, hfry_ge, hfry_le, hfrm7, hza7, hout7⟩ :=
    exec_phase7 F inp hr6 hfr6 (by omega) (hfr6 ▸ hfrm06) htidx6
      (by rw [hti6, hti5, hti4]; omega) hout6 hok6 hout6_le hza6
      (hfit.of_le (by unfold memBound; omega))
  have hfrm0y : MemUnchangedOutside x.mem y.mem (x.regs (fr F)) (y.regs (fr F)) :=
    hfrm06.trans_adj (hfr6 ▸ hfrm7) (by omega) (hfr6 ▸ hfry_ge)
  have hSpec := exec_mkSpec F hn hk hk_eq hℓ_reg hry (by omega) (by unfold memBound; omega)
    hfrm0y hza7 (heo7.trans (heo6.trans heo5)) hout7
  refine ⟨y, _, hs14 (hs5.seq (hs6.seq hs7)), hSpec, ?_⟩
  have hsum_r : ((7 * k + 13 +
      ((21 * numDigits ℓ (ps.map weight).sum + 42) * ps.length +
        7 * numDigits ℓ (ps.map weight).sum + 42) +
      ((13 * numDigits ℓ (ps.map weight).sum + 30) * k + 12) +
      (5 * n + (21 * k + 32) * ps.length + 18 * k + 49) +
      (77 * (splitCostFlowInstance n ps ts caps weight crt ess).bitLength + 145) + 5 +
      (9 * (splitCostFlowInstance n ps ts caps weight crt ess).m +
        (20 * k + 12) * ps.length + 43) : ℕ) : ℝ) ≤
      (overheadTime n k ℓ ps (splitCostFlowInstance n ps ts caps weight crt ess)
        (ps.map weight).sum : ℝ) :=
    Nat.cast_le.mpr (overheadTime_ge n k ℓ ps _ _)
  push_cast at hsum_r ⊢; linarith

end SplitCostFromEss

end Papers.arxiv_2608_30945.RAM.SplitCost
