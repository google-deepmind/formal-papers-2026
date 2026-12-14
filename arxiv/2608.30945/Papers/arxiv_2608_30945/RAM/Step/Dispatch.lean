/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Call
public import Papers.arxiv_2608_30945.RAM.Lib.NumSub
public import Papers.arxiv_2608_30945.RAM.Matching.Routine
public import Papers.arxiv_2608_30945.RAM.Ops.Contract
public import Papers.arxiv_2608_30945.RAM.Ops.RemoveTerminal
public import Papers.arxiv_2608_30945.RAM.Ops.RoundAndRemove
public import Papers.arxiv_2608_30945.RAM.Ops.Tests
public import Papers.arxiv_2608_30945.RAM.SafeEdge.Compact
public import Papers.arxiv_2608_30945.RAM.Weighted.MainLoop

import CslibFrontier.Computability.WordRAM.Notation

/-!
# Step dispatcher and callee interfaces for Algorithm 4 on the word RAM

Defines the callee interfaces for the two flow-calling subroutines of a step (`SafeEdgeCallee`,
met in `RAM/SafeEdge/Routine.lean`, and `HallSetCallee`, met in
`RAM/Matching/HallSet.lean`), the flow-free helper routines `contractStepCode` (leaf contraction via
`Lib.SubNum.program`, requiring only `Fits w (2 ^ ℓ)`), `buildPtsCode` (pre-terminal neighborhood
`PT(G, D)`), and `unpackMatchCode` (splitting an interleaved `HoldsMatching` into separate
`M.map Prod.fst` and `M.map Prod.snd` arrays for `Ops.roundAndRemoveUpdateCode`), and the full
one-step word-RAM routine `stepCode F C` following `Algorithm.GLWState.stepWith` exactly:

1. Zero-capacity test (`Ops.findZeroCapCode`): if `some i`, run `Ops.removeTerminalCode`
   (Operation (i)).
2. Leaf pre-terminal test (`Ops.findLeafCode`): if `some (p, t)`, run `contractStepCode`
   (Operation (ii)).
3. Top-level matching test (`topMatchCode`): if `numEdges S.adj < S.terminals.length`, no matching
   can saturate `S.terminals` (no flow call); otherwise build `S.nonterminals` via
   `SafeEdge.BuildIndexArrays.program` and call `Matching.matchingRoutineCSR F`.
   * If `some M`, invoke `C.safeEdge.code` (Operation (iii)).
   * If `none`, invoke `roundRemoveCode` (Operation (iv)): `C.hallSet.code`, `buildPtsCode`,
     conditional `Matching.matchingRoutineCSR F` on `(pts, D.tail)` when `|D| ≥ 2`,
     `unpackMatchCode`, and `Ops.roundAndRemoveUpdateCode`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM MinCostFlow
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Callee data structures and specifications -/

/-- Data bundle for the safe-edge word-RAM routine (Operation (iii), `RAM/SafeEdge/Routine.lean`).
-/
structure SafeEdgeCallee where
  /-- Number of registers used by the safe-edge routine. -/
  regs : ℕ
  /-- State header pointer register (preserved). -/
  rSt : Fin regs
  /-- Frontier address register (input `fr`, updated to `fr'`). -/
  rFr : Fin regs
  /-- Input register: base address of the matching `M` (`HoldsPairs` / `HoldsMatching`). -/
  rMatchPtr : Fin regs
  /-- Structured word-RAM code implementing `Algorithm.GLWState.removeSafeEdgeWith`. -/
  code : Code .standard regs
  /-- Constant factor in the real instruction bound. -/
  cTime : ℕ
  /-- Multiplier in the essential-terminal call count bound `cEss * (n + 1) * (k + 1)`. -/
  cEss : ℕ
  /-- Constant factor in the frontier growth bound `cFr * (L + 1) ^ dFr`. -/
  cFr : ℕ
  /-- Polynomial degree in the frontier growth bound `cFr * (L + 1) ^ dFr`. -/
  dFr : ℕ

/-- Postcondition of one call to `SafeEdgeCallee.code`. -/
structure SafeEdgePost (F : FlowOracle) (SE : SafeEdgeCallee) (I : WeightedInstance)
    (st ℓ fr L : ℕ) (S S' : Algorithm.GLWState) (M : List (ℕ × ℕ))
    (y : Data SE.regs) (fr' T : ℕ) (ess split : List MinCostFlow.Instance) : Prop where
  /-- The safe-edge routine refines `removeSafeEdgeWith` with the flow split-assignment oracle. -/
  refines : S.removeSafeEdgeWith
      (flowSplitAssignmentOracle F (flowEssentialOracle F)) M = some S'
  /-- The updated state is held at `st` with frontier `fr'`. -/
  holdsState : HoldsState y.mem st ℓ I.m fr' S'
  /-- `rSt` is preserved. -/
  regs_rSt_eq : y.regs SE.rSt = st
  /-- `rFr` holds the updated frontier `fr'`. -/
  regs_rFr_eq : y.regs SE.rFr = fr'
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ fr'
  /-- Frontier advances by at most `SE.cFr * (L + 1) ^ SE.dFr`. -/
  fr_le : fr' ≤ fr + SE.cFr * (L + 1) ^ SE.dFr
  /-- Number of compact essential-terminal flow calls is bounded by `SE.cEss (n + 1)(k + 1)`. -/
  ess_len : ess.length ≤ SE.cEss * (I.n + 1) * (I.terminals.length + 1)
  /-- Every essential-terminal flow call meets `CompactEssentialFlowSize`. -/
  ess_size : ∀ inst ∈ ess, CompactEssentialFlowSize inst I.m
  /-- At most one split-cost flow call is made. -/
  split_len : split.length ≤ 1
  /-- Every split-cost flow call meets `SplitCostFlowSize`. -/
  split_size : ∀ inst ∈ split,
    SplitCostFlowSize inst I.n I.terminals.length (maxWeight I.terminalSet I.weight)
  /-- Real instruction bound matching `StepAccountSafeEdge`. -/
  time_le : (T : ℝ) ≤ (SE.cTime : ℝ) *
    ((ess.map (timeBound F.K F.ε)).sum + (split.map (timeBound F.K F.ε)).sum +
      ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
      ((I.n : ℝ) * I.terminals.length + 2) *
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
          Real.log ((I.n : ℝ) + 2)))

/-- Correctness, randomness-freedom, and resource specification of a `SafeEdgeCallee`. -/
structure SafeEdgeCalleeSpec (F : FlowOracle) (SE : SafeEdgeCallee) : Prop where
  /-- Input registers `rSt`, `rFr`, and `rMatchPtr` are pairwise distinct. -/
  inputs_nodup : [SE.rSt, SE.rFr, SE.rMatchPtr].Nodup
  /-- The routine uses no `rand` instruction. -/
  isRandFree : SE.code.IsRandFree
  /-- Execution specification on a non-empty held valid state with a saturating matching `M`. -/
  exec : ∀ {I : WeightedInstance} {w st ℓ fr L mPtr : ℕ} {S : Algorithm.GLWState}
      {M : List (ℕ × ℕ)} {x : Data SE.regs},
    I.IsValid → HasPositiveWeights I →
    SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight →
    GLWInv I S → S.alive ≠ [] →
    Algorithm.numEdges S.adj ≤ I.m →
    (∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1) →
    3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L →
    numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2 →
    Algorithm.findLeaf S.adj S.terminals S.nonterminals = none →
    flowMatchingOracle F S.adj S.nonterminals S.terminals = some M →
    HoldsState x.mem st ℓ I.m fr S →
    SafeEdge.HoldsPairs x.mem mPtr M →
    mPtr + 2 * M.length ≤ fr →
    x.regs SE.rSt = st → x.regs SE.rFr = fr → x.regs SE.rMatchPtr = mPtr →
    Fits w (2 ^ ℓ) →
    fr + SE.cFr * (L + 1) ^ SE.dFr < 2 ^ w →
    ∃ y S' fr' T ess split,
      ExecWithin w SE.code x y T ∧
      SafeEdgePost F SE I st ℓ fr L S S' M y fr' T ess split

/-- Data bundle for the Hall-deficient set routine (`RAM/Matching/HallSet.lean`). -/
structure HallSetCallee where
  /-- Number of registers used by the Hall-set routine. -/
  regs : ℕ
  /-- State header pointer register (preserved). -/
  rSt : Fin regs
  /-- Frontier address register (input `fr`, updated to `fr'`). -/
  rFr : Fin regs
  /-- Output register: base address of `D = S.hallDeficientSetWith (ramMatchingOracle F)`. -/
  rOutPtr : Fin regs
  /-- Output register: length `D.length`. -/
  rOutLen : Fin regs
  /-- Structured word-RAM code computing `hallDeficientSetWith`. -/
  code : Code .standard regs
  /-- Constant factor in the real instruction bound. -/
  cTime : ℕ
  /-- Matching-call count multiplier (`≤ cCalls * (min k m) ^ 2`). -/
  cCalls : ℕ
  /-- Constant factor in the frontier growth bound `cFr * (L + 1) ^ dFr`. -/
  cFr : ℕ
  /-- Polynomial degree in the frontier growth bound `cFr * (L + 1) ^ dFr`. -/
  dFr : ℕ

/-- Postcondition of one call to `HallSetCallee.code`. -/
structure HallSetPost (F : FlowOracle) (HS : HallSetCallee) (I : WeightedInstance)
    (st fr L : ℕ) (S : Algorithm.GLWState) (mem0 : ℕ → ℕ)
    (y : Data HS.regs) (fr' T : ℕ) (calls : List MinCostFlow.Instance) : Prop where
  /-- `rSt` is preserved. -/
  regs_rSt_eq : y.regs HS.rSt = st
  /-- `rFr` holds the updated frontier `fr'`. -/
  regs_rFr_eq : y.regs HS.rFr = fr'
  /-- `rOutLen` holds the length of `D = S.hallDeficientSetWith (ramMatchingOracle F)`. -/
  regs_rOutLen_eq :
    y.regs HS.rOutLen = (S.hallDeficientSetWith (Matching.ramMatchingOracle F)).length
  /-- Output list `D` lies inside `[fr, fr')`. -/
  outPtr_ge : fr ≤ y.regs HS.rOutPtr
  /-- Output list `D` ends at or before `fr'`. -/
  outPtr_end : y.regs HS.rOutPtr +
    (S.hallDeficientSetWith (Matching.ramMatchingOracle F)).length ≤ fr'
  /-- Memory at `rOutPtr` holds `D = S.hallDeficientSetWith (ramMatchingOracle F)`. -/
  holds_D : Block.HoldsList (y.regs HS.rOutPtr)
    (S.hallDeficientSetWith (Matching.ramMatchingOracle F)) y.mem
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ fr'
  /-- Frontier advances by at most `HS.cFr * (L + 1) ^ HS.dFr`. -/
  fr_le : fr' ≤ fr + HS.cFr * (L + 1) ^ HS.dFr
  /-- Memory strictly below `fr` is untouched. -/
  frame_below : ∀ a < fr, y.mem a = mem0 a
  /-- Frontier zero invariant is preserved above `fr'`. -/
  zero_above : ∀ a, fr' ≤ a → y.mem a = 0
  /-- Number of matching flow calls is bounded by `HS.cCalls * (min k m) ^ 2`. -/
  calls_len : calls.length ≤ HS.cCalls * (min I.terminals.length I.m) ^ 2
  /-- Every matching flow call satisfies `MatchingFlowSize`. -/
  calls_size : ∀ inst ∈ calls, MatchingFlowSize inst I.n I.m I.terminals.length
  /-- Real instruction bound matching `StepAccountRoundRemove`. -/
  time_le : (T : ℝ) ≤ (HS.cTime : ℝ) *
    ((calls.map (timeBound F.K F.ε)).sum +
      ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
      ((I.n : ℝ) + I.m + 1))

/-- Correctness, randomness-freedom, and resource specification of a `HallSetCallee`. -/
structure HallSetCalleeSpec (F : FlowOracle) (HS : HallSetCallee) : Prop where
  /-- Input registers `rSt` and `rFr` are distinct. -/
  rSt_ne_rFr : HS.rSt ≠ HS.rFr
  /-- The routine uses no `rand` instruction. -/
  isRandFree : HS.code.IsRandFree
  /-- Execution specification on a non-empty held valid state. -/
  exec : ∀ {I : WeightedInstance} {w st ℓ fr L : ℕ} {S : Algorithm.GLWState} {x : Data HS.regs},
    I.IsValid → HasPositiveWeights I →
    GLWInv I S → S.alive ≠ [] →
    Algorithm.numEdges S.adj ≤ I.m →
    3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L →
    HoldsState x.mem st ℓ I.m fr S →
    x.regs HS.rSt = st → x.regs HS.rFr = fr →
    fr + HS.cFr * (L + 1) ^ HS.dFr < 2 ^ w →
    ∃ y fr' T calls,
      ExecWithin w HS.code x y T ∧
      HallSetPost F HS I st fr L S x.mem y fr' T calls

/-- Bundled callee data for Operations (iii) and (iv) of `stepCode`. -/
structure StepCallees where
  /-- Operation (iii): safe-edge removal (`RAM/SafeEdge/Routine.lean`). -/
  safeEdge : SafeEdgeCallee
  /-- Operation (iv), part 1: Hall-deficient set (`RAM/Matching/HallSet.lean`). -/
  hallSet : HallSetCallee

/-- Combined specification of `StepCallees` relative to a flow oracle `F`, including oracle
alignment between `Matching.ramMatchingOracle F` and `RAM.flowMatchingOracle F`. -/
structure StepCalleesSpec (F : FlowOracle) (C : StepCallees) : Prop where
  /-- Safe-edge callee meets its specification. -/
  safeEdge_spec : SafeEdgeCalleeSpec F C.safeEdge
  /-- Hall-set callee meets its specification. -/
  hallSet_spec : HallSetCalleeSpec F C.hallSet
  /-- `Matching.ramMatchingOracle F` agrees with `RAM.flowMatchingOracle F` (identical bodies;
  discharged once `RAM/Bridge/Matching.lean` exports `flowMatchingOracle_def`). -/
  matchingOracle_eq : ∀ adj ps ts,
    Matching.ramMatchingOracle F adj ps ts = flowMatchingOracle F adj ps ts

/-! ## Helper 1: `contractStepCode` (leaf contraction using `Lib.SubNum.program`) -/

/-- Leaf contraction routine (`Algorithm.GLWState.contract`) using `Lib.SubNum.program` so that
only `Fits w (2 ^ ℓ)` is required (matching `WeightedSubroutines.IsValid.step_spec`). -/
@[expose] def contractStepCode : Code .standard 21 :=
  ram[
    ⟪Ops.contractPrepSubCode⟫;
    ⟪Lib.SubNum.program.rename Ops.ContractReg.fNumSub⟫;
    ⟪Ops.contractStoreCapPartCode⟫;
    ⟪Ops.eraseFromAliveCode.rename Ops.ContractReg.fEraseAlive⟫;
    ⟪Ops.contractCSRCode.rename Ops.ContractReg.fContractCSR⟫
  ]

/-- `contractStepCode` contains no `rand` instruction. -/
theorem isRandFree_contractStepCode : contractStepCode.IsRandFree := by decide +kernel

/-! ## Helper 2: `buildPtsCode` (pre-terminal neighborhood `PT(G, D)`) -/

namespace BuildPtsReg
/-- State header address `st` (preserved). -/
abbrev rSt : Fin 21 := ⟨0, by decide⟩
/-- Frontier address (input `fr`, updated to `fr + n + pts.length`). -/
abbrev rFr : Fin 21 := ⟨1, by decide⟩
/-- Input: base address of `D` (preserved). -/
abbrev rDPtr : Fin 21 := ⟨2, by decide⟩
/-- Input: length `D.length` (preserved). -/
abbrev rDLen : Fin 21 := ⟨3, by decide⟩
/-- Output: base address of `pts` (`fr + n`). -/
abbrev rPtsPtr : Fin 21 := ⟨4, by decide⟩
/-- Output: length `pts.length`. -/
abbrev rPtsLen : Fin 21 := ⟨5, by decide⟩
/-- Base address of scratch `inD[0 .. n - 1]` flag array (`fr`). -/
abbrev rInD : Fin 21 := ⟨6, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 21 := ⟨7, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 21 := ⟨8, by decide⟩
/-- Vertex count `n = S.adj.length`. -/
abbrev rN : Fin 21 := ⟨9, by decide⟩
/-- Live vertex count `S.alive.length`. -/
abbrev rAlLen : Fin 21 := ⟨10, by decide⟩
/-- Base address `aliveBase st`. -/
abbrev rAlPtr : Fin 21 := ⟨11, by decide⟩
/-- Base address `isTermBase st n`. -/
abbrev rIsTPtr : Fin 21 := ⟨12, by decide⟩
/-- Base address `offBase st n`. -/
abbrev rOffPtr : Fin 21 := ⟨13, by decide⟩
/-- Base address `edgeBase st n`. -/
abbrev rEdgePtr : Fin 21 := ⟨14, by decide⟩
/-- Outer loop index over `S.alive`. -/
abbrev rI : Fin 21 := ⟨15, by decide⟩
/-- Current vertex `v = S.alive[i]`. -/
abbrev rV : Fin 21 := ⟨16, by decide⟩
/-- Inner loop edge cursor `e` (also `setFlags` scratch). -/
abbrev rE : Fin 21 := ⟨17, by decide⟩
/-- Inner loop edge end `off[v + 1]` (also `setFlags` scratch). -/
abbrev rEnd : Fin 21 := ⟨18, by decide⟩
/-- Inner loop flag `rHit ∈ {0, 1}` (also `setFlags` scratch). -/
abbrev rHit : Fin 21 := ⟨19, by decide⟩
/-- Scratch address / value register. -/
abbrev rTmp : Fin 21 := ⟨20, by decide⟩

/-- Bank embedding for `Ops.setFlagsCode` (`Fin 7 → Fin 21`): maps `rFlag ↦ rInD`, `rPtr ↦ rDPtr`,
`rLen ↦ rDLen`, `rVal ↦ rOne`, and scratch `4..6 ↦ 17..19`. -/
@[expose] def fSetFlags (j : Fin 7) : Fin 21 :=
  match j.1 with
  | 0 => rInD
  | 1 => rDPtr
  | 2 => rDLen
  | 3 => rOne
  | 4 => rE
  | 5 => rEnd
  | _ => rHit

/-- `fSetFlags` is injective. -/
theorem fSetFlags_inj : Function.Injective fSetFlags := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp only [fSetFlags, Fin.mk.injEq] at h <;> first | rfl | omega

end BuildPtsReg

section BuildPts
open BuildPtsReg

/-- Inner loop body of `buildPtsCode`: sets `rHit := 1` if out-neighbour `edge[rE]` lies in `D`. -/
@[expose] def buildPtsInnerBody : Code .standard 21 :=
  ram[
    rTmp ← rEdgePtr + rE;
    rTmp ← *rTmp;
    rTmp ← rInD + rTmp;
    rTmp ← *rTmp;
    if rZero < rTmp then [
      rHit ← #1
    ] else [
      rHit ← rHit
    ];
    rE ← rE + rOne
  ]

/-- Appends `rV` to `pts` when `rZero < rHit`. -/
@[expose] def buildPtsMaybePush : Code .standard 21 :=
  ram[
    if rZero < rHit then [
      rTmp ← rPtsPtr + rPtsLen;
      *rTmp ← rV;
      rPtsLen ← rPtsLen + rOne
    ] else [
      rPtsLen ← rPtsLen
    ]
  ]

/-- Scans the out-neighbours of non-terminal `rV` and pushes `rV` to `pts` if any hits `D`. -/
@[expose] def buildPtsScanNonterm : Code .standard 21 :=
  ram[
    rTmp ← rOffPtr + rV;
    rE ← *rTmp;
    rTmp ← rTmp + rOne;
    rEnd ← *rTmp;
    rHit ← #0;
    while rE < rEnd do [ ⟪buildPtsInnerBody⟫ ];
    ⟪buildPtsMaybePush⟫
  ]

/-- Outer loop body of `buildPtsCode`: processes `v = S.alive[rI]`. -/
@[expose] def buildPtsOuterBody : Code .standard 21 :=
  ram[
    rTmp ← rAlPtr + rI;
    rV ← *rTmp;
    rTmp ← rIsTPtr + rV;
    rTmp ← *rTmp;
    if rTmp = rZero then [
      ⟪buildPtsScanNonterm⟫
    ] else [
      rPtsLen ← rPtsLen
    ];
    rI ← rI + rOne
  ]

/-- Builds `pts = S.nonterminals.filter (fun p => (S.adj.getD p []).any (· ∈ D))` at `fr + n`,
using `[fr, fr + n)` for `inD`, advancing `rFr` to `fr + n + pts.length`. -/
@[expose] def buildPtsCode : Code .standard 21 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rInD ← rFr;
    ⟪Ops.setFlagsCode.rename fSetFlags⟫;
    rN ← *rSt;
    rPtsPtr ← rInD + rN;
    rPtsLen ← #0;
    rTmp ← #2; rTmp ← rSt + rTmp; rAlLen ← *rTmp;
    rTmp ← #3; rTmp ← rSt + rTmp; rAlPtr ← *rTmp;
    rTmp ← #7; rTmp ← rSt + rTmp; rIsTPtr ← *rTmp;
    rTmp ← #11; rTmp ← rSt + rTmp; rOffPtr ← *rTmp;
    rTmp ← #12; rTmp ← rSt + rTmp; rEdgePtr ← *rTmp;
    rI ← #0;
    while rI < rAlLen do [ ⟪buildPtsOuterBody⟫ ];
    rFr ← rPtsPtr + rPtsLen
  ]

/-- `buildPtsCode` contains no `rand` instruction. -/
theorem isRandFree_buildPtsCode : buildPtsCode.IsRandFree := by decide +kernel

end BuildPts

/-! ## Helper 3: `unpackMatchCode` (split `HoldsMatching` into `M.map Prod.fst` and `Prod.snd`) -/

namespace UnpackMatchReg
/-- Input: base address of interleaved matching `M` (`HoldsMatching`, preserved). -/
abbrev rMPtr : Fin 10 := ⟨0, by decide⟩
/-- Input: length `M.length` (preserved). -/
abbrev rMLen : Fin 10 := ⟨1, by decide⟩
/-- Input/output frontier address (`fr` → `fr + 2 * M.length`). -/
abbrev rFr : Fin 10 := ⟨2, by decide⟩
/-- Output: base address `fr` holding `M.map Prod.fst`. -/
abbrev rMFst : Fin 10 := ⟨3, by decide⟩
/-- Output: base address `fr + M.length` holding `M.map Prod.snd`. -/
abbrev rMSnd : Fin 10 := ⟨4, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 10 := ⟨5, by decide⟩
/-- Loop index `i`. -/
abbrev rI : Fin 10 := ⟨6, by decide⟩
/-- Source read cursor `rMPtr + 2 * i`. -/
abbrev rSrc : Fin 10 := ⟨7, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 10 := ⟨8, by decide⟩
/-- Scratch value register. -/
abbrev rVal : Fin 10 := ⟨9, by decide⟩
end UnpackMatchReg

section UnpackMatch
open UnpackMatchReg

/-- Loop body of `unpackMatchCode`: copies `M[i].1` to `mFst + i` and `M[i].2` to `mSnd + i`. -/
@[expose] def unpackMatchBody : Code .standard 10 :=
  ram[
    rVal ← *rSrc;
    rAddr ← rMFst + rI;
    *rAddr ← rVal;
    rSrc ← rSrc + rOne;
    rVal ← *rSrc;
    rAddr ← rMSnd + rI;
    *rAddr ← rVal;
    rSrc ← rSrc + rOne;
    rI ← rI + rOne
  ]

/-- Unpacks an interleaved `HoldsMatching` at `(rMPtr, rMLen)` into two contiguous arrays
`M.map Prod.fst` at `rMFst = fr` and `M.map Prod.snd` at `rMSnd = fr + M.length`, advancing `rFr`
to `fr + 2 * M.length`. -/
@[expose] def unpackMatchCode : Code .standard 10 :=
  ram[
    rOne ← #1;
    rMFst ← rFr;
    rMSnd ← rFr + rMLen;
    rSrc ← rMPtr;
    rI ← #0;
    while rI < rMLen do [ ⟪unpackMatchBody⟫ ];
    rFr ← rMSnd + rMLen
  ]

/-- `unpackMatchCode` contains no `rand` instruction. -/
theorem isRandFree_unpackMatchCode : unpackMatchCode.IsRandFree := by decide +kernel

end UnpackMatch

/-! ## Step register file and disjoint callee banks -/

/-- Total register count of `stepCode F C`: `18` caller registers, a shared `23`-register bank for
flow-free ops (up to `Ops.roundAndRemoveUpdateCode`), the matching routine bank, and disjoint banks
for `C.safeEdge` and `C.hallSet`. -/
@[expose] def stepRegs (F : FlowOracle) (C : StepCallees) : ℕ :=
  18 + 23 + Matching.matchRoutineRegs F + C.safeEdge.regs + C.hallSet.regs

namespace StepReg

variable (F : FlowOracle) (C : StepCallees)

/-- Caller state header pointer `st` (preserved). -/
abbrev rSt : Fin (stepRegs F C) := ⟨0, by unfold stepRegs; omega⟩
/-- Caller frontier address `fr` (updated to `fr'`). -/
abbrev rFr : Fin (stepRegs F C) := ⟨1, by unfold stepRegs; omega⟩
/-- Caller constant `0`. -/
abbrev rZero : Fin (stepRegs F C) := ⟨2, by unfold stepRegs; omega⟩
/-- Caller constant `1`. -/
abbrev rOne : Fin (stepRegs F C) := ⟨3, by unfold stepRegs; omega⟩
/-- Caller boolean flag (`0` / `1`) for branch tests. -/
abbrev rFound : Fin (stepRegs F C) := ⟨4, by unfold stepRegs; omega⟩
/-- Caller argument 1 (`i` for `removeTerminal`, `p` for `contract`, `ntBase` for matching). -/
abbrev rArg1 : Fin (stepRegs F C) := ⟨5, by unfold stepRegs; omega⟩
/-- Caller argument 2 (`t` for `contract`, `ntLen` for matching). -/
abbrev rArg2 : Fin (stepRegs F C) := ⟨6, by unfold stepRegs; omega⟩
/-- Caller base pointer of `D` in Operation (iv). -/
abbrev rDPtr : Fin (stepRegs F C) := ⟨7, by unfold stepRegs; omega⟩
/-- Caller length `D.length` in Operation (iv). -/
abbrev rDLen : Fin (stepRegs F C) := ⟨8, by unfold stepRegs; omega⟩
/-- Caller first terminal `t_D = D.headD 0` in Operation (iv). -/
abbrev rTD : Fin (stepRegs F C) := ⟨9, by unfold stepRegs; omega⟩
/-- Caller base pointer of `pts` in Operation (iv). -/
abbrev rPtsPtr : Fin (stepRegs F C) := ⟨10, by unfold stepRegs; omega⟩
/-- Caller length `pts.length` in Operation (iv). -/
abbrev rPtsLen : Fin (stepRegs F C) := ⟨11, by unfold stepRegs; omega⟩
/-- Caller base pointer of matching `M` (Operations (iii) and (iv)). -/
abbrev rMPtr : Fin (stepRegs F C) := ⟨12, by unfold stepRegs; omega⟩
/-- Caller length `M.length` in Operation (iv). -/
abbrev rMLen : Fin (stepRegs F C) := ⟨13, by unfold stepRegs; omega⟩
/-- Caller base pointer of `M.map Prod.fst` in Operation (iv). -/
abbrev rMFst : Fin (stepRegs F C) := ⟨14, by unfold stepRegs; omega⟩
/-- Caller base pointer of `M.map Prod.snd` in Operation (iv). -/
abbrev rMSnd : Fin (stepRegs F C) := ⟨15, by unfold stepRegs; omega⟩
/-- Caller scratch register 1. -/
abbrev rTmp1 : Fin (stepRegs F C) := ⟨16, by unfold stepRegs; omega⟩
/-- Caller scratch register 2. -/
abbrev rTmp2 : Fin (stepRegs F C) := ⟨17, by unfold stepRegs; omega⟩

/-- Shared small-op bank (`18 .. 40`) for any routine on `k ≤ 23` registers. -/
@[expose] def smallBank {k : ℕ} (hk : k ≤ 23) (i : Fin k) : Fin (stepRegs F C) :=
  ⟨18 + i.1, by unfold stepRegs; omega⟩

/-- Bank for `Matching.matchingRoutineCSR F` (`41 ..`). -/
@[expose] def matchBank (i : Fin (Matching.matchRoutineRegs F)) : Fin (stepRegs F C) :=
  ⟨41 + i.1, by unfold stepRegs; omega⟩

/-- Bank for `C.safeEdge.code`. -/
@[expose] def safeBank (i : Fin C.safeEdge.regs) : Fin (stepRegs F C) :=
  ⟨41 + Matching.matchRoutineRegs F + i.1, by unfold stepRegs; omega⟩

/-- Bank for `C.hallSet.code`. -/
@[expose] def hallBank (i : Fin C.hallSet.regs) : Fin (stepRegs F C) :=
  ⟨41 + Matching.matchRoutineRegs F + C.safeEdge.regs + i.1, by unfold stepRegs; omega⟩

/-- `smallBank` is injective. -/
theorem smallBank_inj {k : ℕ} (hk : k ≤ 23) : (smallBank F C hk).Injective := fun _ _ h =>
  Fin.ext (by simp only [smallBank, Fin.mk.injEq] at h; omega)

/-- `matchBank` is injective. -/
theorem matchBank_inj : (matchBank F C).Injective := fun _ _ h =>
  Fin.ext (by simp only [matchBank, Fin.mk.injEq] at h; omega)

/-- `safeBank` is injective. -/
theorem safeBank_inj : (safeBank F C).Injective := fun _ _ h =>
  Fin.ext (by simp only [safeBank, Fin.mk.injEq] at h; omega)

/-- `hallBank` is injective. -/
theorem hallBank_inj : (hallBank F C).Injective := fun _ _ h =>
  Fin.ext (by simp only [hallBank, Fin.mk.injEq] at h; omega)

/-- Every register in `smallBank` is disjoint from every caller register (`r.1 < 18`). -/
theorem smallBank_ne_caller {k : ℕ} (hk : k ≤ 23) (i : Fin k) {r : Fin (stepRegs F C)}
    (hr : r.1 < 18) : smallBank F C hk i ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [smallBank] at this; omega

/-- Every register in `matchBank` is disjoint from every caller register (`r.1 < 18`). -/
theorem matchBank_ne_caller (i : Fin (Matching.matchRoutineRegs F)) {r : Fin (stepRegs F C)}
    (hr : r.1 < 18) : matchBank F C i ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [matchBank] at this; omega

/-- Every register in `safeBank` is disjoint from every caller register (`r.1 < 18`). -/
theorem safeBank_ne_caller (i : Fin C.safeEdge.regs) {r : Fin (stepRegs F C)}
    (hr : r.1 < 18) : safeBank F C i ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [safeBank] at this; omega

/-- Every register in `hallBank` is disjoint from every caller register (`r.1 < 18`). -/
theorem hallBank_ne_caller (i : Fin C.hallSet.regs) {r : Fin (stepRegs F C)}
    (hr : r.1 < 18) : hallBank F C i ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [hallBank] at this; omega

/-- `rSt` and `rFr` are distinct registers. -/
theorem rSt_ne_rFr : rSt F C ≠ rFr F C := fun h => by
  have : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

end StepReg

/-! ## Structured step subprograms and top-level `stepCode` -/

section StepProgram

open StepReg Matching.MatchRoutineReg

/-- Operation (i) branch: runs `Ops.removeTerminalCode` on `(rSt, rArg1)`. -/
@[expose] def removeTermBranchCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let sb := smallBank F C (by decide : 15 ≤ 23)
  Code.seq (.op (.copy (sb Ops.RemoveTermReg.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (sb Ops.RemoveTermReg.rIdx) (rArg1 F C))) <|
  Ops.removeTerminalCode.rename sb

/-- Operation (ii) branch: runs `contractStepCode` on `(rSt, rArg1, rArg2, rFr)`. -/
@[expose] def contractBranchCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let sb := smallBank F C (by decide : 21 ≤ 23)
  Code.seq (.op (.copy (sb Ops.ContractReg.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (sb Ops.ContractReg.rP) (rArg1 F C))) <|
  Code.seq (.op (.copy (sb Ops.ContractReg.rT) (rArg2 F C))) <|
  Code.seq (.op (.copy (sb Ops.ContractReg.rFr) (rFr F C))) <|
  Code.seq (contractStepCode.rename sb) <|
  .op (.copy (rFr F C) (sb Ops.ContractReg.rFr))

/-- Runs `BuildIndexArrays.program` and `matchingRoutineCSR F` on `(S.adj, S.nonterminals,
S.terminals)` when `S.terminals.length ≤ numEdges S.adj`. -/
@[expose] def runTopMatchingCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let sb := smallBank F C (by decide : 16 ≤ 23)
  let mb := matchBank F C
  Code.seq (.op (.copy (sb SafeEdge.BuildIndexArrays.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (sb SafeEdge.BuildIndexArrays.rFr) (rFr F C))) <|
  Code.seq (SafeEdge.BuildIndexArrays.program.rename sb) <|
  Code.seq (.op (.copy (rArg1 F C) (sb SafeEdge.BuildIndexArrays.rNtBase))) <|
  Code.seq (.op (.copy (rArg2 F C) (sb SafeEdge.BuildIndexArrays.rNtLen))) <|
  Code.seq (.op (.copy (rFr F C) (sb SafeEdge.BuildIndexArrays.rFr))) <|
  Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
  Code.seq (.op (.const (rTmp1 F C) 11)) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (mb (mrOff F)) (rTmp1 F C))) <|
  Code.seq (.op (.const (rTmp1 F C) 12)) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <|
  Code.seq (.op (.copy (mb (mrPsPtr F)) (rArg1 F C))) <|
  Code.seq (.op (.copy (mb (mrPsLen F)) (rArg2 F C))) <|
  Code.seq (.op (.const (rTmp1 F C) 6)) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (mb (mrTsPtr F)) (rTmp1 F C))) <|
  Code.seq (.op (.const (rTmp1 F C) 5)) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (mb (mrTsLen F)) (rTmp1 F C))) <|
  Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <|
  Code.seq ((Matching.matchingRoutineCSR F).rename mb) <|
  Code.seq (.op (.copy (rFr F C) (mb (mrFr F)))) <|
  Code.seq (.op (.copy (rFound F C) (mb (mrFound F)))) <|
  .op (.copy (rMPtr F C) (mb (mrOutPtr F)))

/-- Top-level matching test: first checks `numEdges S.adj < S.terminals.length` in `O(1)` (setting
`rFound := 0` with no flow call if so); otherwise runs `runTopMatchingCode`. -/
@[expose] def topMatchCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  Code.seq (.op (.load (rTmp1 F C) (rSt F C))) <|
  Code.seq (.op (.const (rTmp2 F C) 11)) <|
  Code.seq (.op (.bin .add (rTmp2 F C) (rSt F C) (rTmp2 F C))) <|
  Code.seq (.op (.load (rTmp2 F C) (rTmp2 F C))) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rTmp2 F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (rTmp1 F C) (rTmp1 F C))) <|
  Code.seq (.op (.const (rTmp2 F C) 5)) <|
  Code.seq (.op (.bin .add (rTmp2 F C) (rSt F C) (rTmp2 F C))) <|
  Code.seq (.op (.load (rTmp2 F C) (rTmp2 F C))) <|
  Code.branch (.lt (rTmp1 F C) (rTmp2 F C))
    (.op (.const (rFound F C) 0))
    (runTopMatchingCode F C)

/-- Operation (iii) branch: invokes `C.safeEdge.code` on `(rSt, rFr, rMPtr)`. -/
@[expose] def safeEdgeBranchCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let seb := safeBank F C
  Code.seq (.op (.copy (seb C.safeEdge.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (seb C.safeEdge.rFr) (rFr F C))) <|
  Code.seq (.op (.copy (seb C.safeEdge.rMatchPtr) (rMPtr F C))) <|
  Code.seq (C.safeEdge.code.rename seb) <|
  .op (.copy (rFr F C) (seb C.safeEdge.rFr))

/-- Runs `matchingRoutineCSR F` on `(S.adj, pts, D.tail)` when `D.length ≥ 2`. -/
@[expose] def roundTailMatchCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let mb := matchBank F C
  Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
  Code.seq (.op (.const (rTmp1 F C) 11)) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (mb (mrOff F)) (rTmp1 F C))) <|
  Code.seq (.op (.const (rTmp1 F C) 12)) <|
  Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
  Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <|
  Code.seq (.op (.copy (mb (mrPsPtr F)) (rPtsPtr F C))) <|
  Code.seq (.op (.copy (mb (mrPsLen F)) (rPtsLen F C))) <|
  Code.seq (.op (.bin .add (mb (mrTsPtr F)) (rDPtr F C) (rOne F C))) <|
  Code.seq (.op (.copy (mb (mrTsLen F)) (rMLen F C))) <|
  Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <|
  Code.seq ((Matching.matchingRoutineCSR F).rename mb) <|
  Code.seq (.op (.copy (rFr F C) (mb (mrFr F)))) <|
  .op (.copy (rMPtr F C) (mb (mrOutPtr F)))

/-- Operation (iv) branch (`RoundAndRemove`): computes `D` via `C.hallSet.code`, builds `pts` via
`buildPtsCode`, matches `(pts, D.tail)` via `matchingRoutineCSR F` when `D.length ≥ 2` (or sets
`M = []` when `D.length = 1`), unpacks `M` via `unpackMatchCode`, and updates the held state via
`Ops.roundAndRemoveUpdateCode`. -/
@[expose] def roundRemoveCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let hb := hallBank F C
  let sbPts := smallBank F C (by decide : 21 ≤ 23)
  let sbUnp := smallBank F C (by decide : 10 ≤ 23)
  let sbRR := smallBank F C (by decide : 23 ≤ 23)
  Code.seq (.op (.copy (hb C.hallSet.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (hb C.hallSet.rFr) (rFr F C))) <|
  Code.seq (C.hallSet.code.rename hb) <|
  Code.seq (.op (.copy (rDPtr F C) (hb C.hallSet.rOutPtr))) <|
  Code.seq (.op (.copy (rDLen F C) (hb C.hallSet.rOutLen))) <|
  Code.seq (.op (.copy (rFr F C) (hb C.hallSet.rFr))) <|
  Code.seq (.op (.load (rTD F C) (rDPtr F C))) <|
  Code.seq (.op (.copy (sbPts BuildPtsReg.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (sbPts BuildPtsReg.rFr) (rFr F C))) <|
  Code.seq (.op (.copy (sbPts BuildPtsReg.rDPtr) (rDPtr F C))) <|
  Code.seq (.op (.copy (sbPts BuildPtsReg.rDLen) (rDLen F C))) <|
  Code.seq (buildPtsCode.rename sbPts) <|
  Code.seq (.op (.copy (rPtsPtr F C) (sbPts BuildPtsReg.rPtsPtr))) <|
  Code.seq (.op (.copy (rPtsLen F C) (sbPts BuildPtsReg.rPtsLen))) <|
  Code.seq (.op (.copy (rFr F C) (sbPts BuildPtsReg.rFr))) <|
  Code.seq (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) <|
  Code.seq (Code.branch (.lt (rZero F C) (rMLen F C))
    (roundTailMatchCode F C)
    (.op (.copy (rMPtr F C) (rFr F C)))) <|
  Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMPtr) (rMPtr F C))) <|
  Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMLen) (rMLen F C))) <|
  Code.seq (.op (.copy (sbUnp UnpackMatchReg.rFr) (rFr F C))) <|
  Code.seq (unpackMatchCode.rename sbUnp) <|
  Code.seq (.op (.copy (rMFst F C) (sbUnp UnpackMatchReg.rMFst))) <|
  Code.seq (.op (.copy (rMSnd F C) (sbUnp UnpackMatchReg.rMSnd))) <|
  Code.seq (.op (.copy (rFr F C) (sbUnp UnpackMatchReg.rFr))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rFr) (rFr F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rDPtr) (rDPtr F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rDLen) (rDLen F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rTD) (rTD F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsPtr) (rPtsPtr F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsLen) (rPtsLen F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMFst) (rMFst F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMSnd) (rMSnd F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMLen) (rMLen F C))) <|
  Code.seq (Ops.roundAndRemoveUpdateCode.rename sbRR) <|
  .op (.copy (rFr F C) (sbRR Ops.RoundAndRemoveReg.rFr))

/-- Runs `topMatchCode` and dispatches to Operation (iii) (`safeEdgeBranchCode`) or Operation (iv)
(`roundRemoveCode`). -/
@[expose] def matchAndOperateCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  Code.seq (topMatchCode F C) <|
  Code.branch (.lt (rZero F C) (rFound F C))
    (safeEdgeBranchCode F C)
    (roundRemoveCode F C)

/-- Runs `Ops.findLeafCode` and dispatches to Operation (ii) (`contractBranchCode`) or
`matchAndOperateCode`. -/
@[expose] def leafOrMatchCode (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let sb := smallBank F C (by decide : 14 ≤ 23)
  Code.seq (.op (.copy (sb Ops.FindLeafReg.rSt) (rSt F C))) <|
  Code.seq (Ops.findLeafCode.rename sb) <|
  Code.seq (.op (.copy (rFound F C) (sb Ops.FindLeafReg.rFound))) <|
  Code.seq (.op (.copy (rArg1 F C) (sb Ops.FindLeafReg.rLeaf))) <|
  Code.seq (.op (.copy (rArg2 F C) (sb Ops.FindLeafReg.rTarget))) <|
  Code.branch (.lt (rZero F C) (rFound F C))
    (contractBranchCode F C)
    (matchAndOperateCode F C)

/-- Full one-step word-RAM routine for Algorithm 4 (`Algorithm.GLWState.stepWith`). -/
@[expose] def stepCode (F : FlowOracle) (C : StepCallees) : Code .standard (stepRegs F C) :=
  let sb := smallBank F C (by decide : 11 ≤ 23)
  Code.seq (.op (.const (rZero F C) 0)) <|
  Code.seq (.op (.const (rOne F C) 1)) <|
  Code.seq (.op (.copy (sb Ops.FindZeroCapReg.rSt) (rSt F C))) <|
  Code.seq (Ops.findZeroCapCode.rename sb) <|
  Code.seq (.op (.copy (rFound F C) (sb Ops.FindZeroCapReg.rFound))) <|
  Code.seq (.op (.copy (rArg1 F C) (sb Ops.FindZeroCapReg.rIdx))) <|
  Code.branch (.lt (rZero F C) (rFound F C))
    (removeTermBranchCode F C)
    (leafOrMatchCode F C)

/-! ## Randomness-freedom of `stepCode` -/

/-- `stepCode F C` contains no `rand` instruction whenever the two callees are `rand`-free. -/
theorem isRandFree_stepCode {F : FlowOracle} {C : StepCallees}
    (hSafe : C.safeEdge.code.IsRandFree)
    (hHall : C.hallSet.code.IsRandFree) :
    (stepCode F C).IsRandFree := by
  have hTop : (topMatchCode F C).IsRandFree := by
    unfold topMatchCode runTopMatchingCode
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, isRandFree_rename _ SafeEdge.BuildIndexArrays.isRandFree,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename _ (Matching.isRandFree_matchingRoutineCSR F),
      trivial, trivial, trivial⟩
  have hTail : (roundTailMatchCode F C).IsRandFree := by
    unfold roundTailMatchCode
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, isRandFree_rename _ (Matching.isRandFree_matchingRoutineCSR F),
      trivial, trivial⟩
  have hRoundC : (roundRemoveCode F C).IsRandFree := by
    unfold roundRemoveCode
    refine ⟨trivial, trivial, isRandFree_rename _ hHall, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, isRandFree_rename _ isRandFree_buildPtsCode,
      trivial, trivial, trivial, trivial, ⟨hTail, trivial⟩,
      trivial, trivial, trivial, isRandFree_rename _ isRandFree_unpackMatchCode,
      trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      isRandFree_rename _ Ops.isRandFree_roundAndRemoveUpdateCode, trivial⟩
  have hSafeC : (safeEdgeBranchCode F C).IsRandFree := by
    unfold safeEdgeBranchCode
    exact ⟨trivial, trivial, trivial, isRandFree_rename _ hSafe, trivial⟩
  have hRem : (removeTermBranchCode F C).IsRandFree := by
    unfold removeTermBranchCode
    exact ⟨trivial, trivial, isRandFree_rename _ Ops.isRandFree_removeTerminalCode⟩
  have hCon : (contractBranchCode F C).IsRandFree := by
    unfold contractBranchCode
    exact ⟨trivial, trivial, trivial, trivial,
      isRandFree_rename _ isRandFree_contractStepCode, trivial⟩
  unfold stepCode leafOrMatchCode matchAndOperateCode
  exact ⟨trivial, trivial, trivial, isRandFree_rename _ Ops.isRandFree_findZeroCapCode,
    trivial, trivial, hRem, trivial, isRandFree_rename _ Ops.isRandFree_findLeafCode,
    trivial, trivial, trivial, hCon, hTop, hSafeC, hRoundC⟩

end StepProgram

end Papers.arxiv_2608_30945.RAM.Step

end
