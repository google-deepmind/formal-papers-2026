/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.Matching
public import Papers.arxiv_2608_30945.RAM.Weighted.CapInit
public import Papers.arxiv_2608_30945.RAM.Weighted.Init
public import Papers.arxiv_2608_30945.RAM.Weighted.InstanceMath

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_30945.GLW.Correct
import Papers.arxiv_2608_30945.RAM.Bridge.Asymptotics

/-!
# Algorithm 4 subroutine interface and main loop verification

Defines the subroutine interface (`WeightedSubroutines`, `WeightedSubroutines.IsValid`) for the
word-RAM implementation of Algorithm 4 (`GLWeightedPartition`, Proposition 5.9), assembles the
combined register file (`mainRegs`), the main loop body (`mainLoopBody`), and the full structured
program (`glWeightedCode`, `glWeightedProgram`).

The main theorem `mainLoop_spec` proves by strong induction on `glwMeasure S` that iterating
`mainLoopBody` while `alive.length > 0` terminates at an empty state `S_end` refining
`Algorithm.GLWState.stepWith` with the flow oracles `flowMatchingOracle F` and
`flowSplitAssignmentOracle F (flowEssentialOracle F)`, while maintaining exact cumulative flow-call
and instruction accounting in `LoopTrace`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM MinCostFlow

/-! ## Interface for the step and output subroutines -/

/-- Classification of the four operations performed by a non-trivial step of Algorithm 4. -/
inductive StepKind where
  /-- Operation (i): removing a zero-capacity terminal (`removeTerminal`). -/
  | removeTerm
  /-- Operation (ii): contracting a degree-1 pre-terminal (`contract`). -/
  | contract
  /-- Operation (iii): finding and deleting a safe secondary edge (`removeSafeEdgeWith`). -/
  | safeEdge
  /-- Operation (iv): `RoundAndRemove` (`roundAndRemoveWith`). -/
  | roundRemove

/-- Per-step accounting for Operations (i) (`removeTerm`) and (ii) (`contract`): live vertex count
strictly decreases and no extra flow calls beyond the top-level matching test are made. -/
structure StepAccountAlive (F : FlowOracle) (cStep : ℕ) (I : WeightedInstance)
    (S S' : Algorithm.GLWState) (T : ℕ) (topM roundM ess split : List MinCostFlow.Instance) :
    Prop where
  /-- Number of live vertices strictly decreases. -/
  alive_lt : S'.alive.length < S.alive.length
  /-- No `RoundAndRemove` matching calls are made. -/
  roundM_eq : roundM = []
  /-- No essential-terminal calls are made. -/
  ess_eq : ess = []
  /-- No split-cost calls are made. -/
  split_eq : split = []
  /-- Real instruction bound for this step. -/
  time_le : (T : ℝ) ≤ (cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
    ((I.n : ℝ) + I.m + 1) +
    (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1))

/-- Per-step accounting for Operation (iii) (`safeEdge`): edge count strictly decreases, at most
`cEss (n + 1)(k + 1)` compact essential-terminal calls and at most one split-cost call are made. -/
structure StepAccountSafeEdge (F : FlowOracle) (cStep cEss : ℕ) (I : WeightedInstance)
    (S S' : Algorithm.GLWState) (T : ℕ) (topM roundM ess split : List MinCostFlow.Instance) :
    Prop where
  /-- Number of directed edges strictly decreases. -/
  edges_lt : Algorithm.numEdges S'.adj < Algorithm.numEdges S.adj
  /-- No `RoundAndRemove` matching calls are made. -/
  roundM_eq : roundM = []
  /-- Number of essential-terminal calls is bounded by `cEss (n + 1)(k + 1)`. -/
  ess_len : ess.length ≤ cEss * (I.n + 1) * (I.terminals.length + 1)
  /-- Every essential-terminal call satisfies `CompactEssentialFlowSize`. -/
  ess_size : ∀ inst ∈ ess, CompactEssentialFlowSize inst I.m
  /-- At most one split-cost call is made. -/
  split_len : split.length ≤ 1
  /-- Every split-cost call satisfies `SplitCostFlowSize`. -/
  split_size : ∀ inst ∈ split,
    SplitCostFlowSize inst I.n I.terminals.length (maxWeight I.terminalSet I.weight)
  /-- Real instruction bound for this step. -/
  time_le : (T : ℝ) ≤ (cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
    (ess.map (timeBound F.K F.ε)).sum + (split.map (timeBound F.K F.ε)).sum +
    ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
    ((I.n : ℝ) * I.terminals.length + 2) *
      (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
        Real.log ((I.n : ℝ) + 2)))

/-- Per-step accounting for Operation (iv) (`roundRemove`): terminal count strictly decreases and
at most `cRound · (min k m)²` matching calls are made. -/
structure StepAccountRoundRemove (F : FlowOracle) (cStep cRound : ℕ) (I : WeightedInstance)
    (S S' : Algorithm.GLWState) (T : ℕ) (topM roundM ess split : List MinCostFlow.Instance) :
    Prop where
  /-- Number of live terminals strictly decreases. -/
  terms_lt : S'.terminals.length < S.terminals.length
  /-- No essential-terminal calls are made. -/
  ess_eq : ess = []
  /-- No split-cost calls are made. -/
  split_eq : split = []
  /-- Number of `RoundAndRemove` matching calls is bounded by `cRound · (min k m)²`. -/
  roundM_len : roundM.length ≤ cRound * (min I.terminals.length I.m) ^ 2
  /-- Every `RoundAndRemove` matching call satisfies `MatchingFlowSize`. -/
  roundM_size : ∀ inst ∈ roundM, MatchingFlowSize inst I.n I.m I.terminals.length
  /-- Real instruction bound for this step. -/
  time_le : (T : ℝ) ≤ (cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
    (roundM.map (timeBound F.K F.ε)).sum +
    ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
    ((I.n : ℝ) + I.m + 1))

/-- Per-step postcondition and accounting for one non-empty call of `Algorithm.GLWState.stepWith`
on the word RAM. -/
structure StepAccount (F : FlowOracle) (cStep cRound cEss : ℕ)
    (I : WeightedInstance) (S S' : Algorithm.GLWState)
    (T : ℕ) (topM roundM ess split : List MinCostFlow.Instance) : Prop where
  /-- The step refines `stepWith` with the flow oracles. -/
  refines : S.stepWith (flowMatchingOracle F)
      (flowSplitAssignmentOracle F (flowEssentialOracle F)) = some S'
  /-- `numEdges` never increases. -/
  edges_le : Algorithm.numEdges S'.adj ≤ Algorithm.numEdges S.adj
  /-- `alive.length` never increases. -/
  alive_le : S'.alive.length ≤ S.alive.length
  /-- `terminals.length` never increases. -/
  terms_le : S'.terminals.length ≤ S.terminals.length
  /-- At most one top-level matching test, satisfying `MatchingFlowSize`. -/
  topM_len : topM.length ≤ 1
  /-- Every top-level matching call satisfies `MatchingFlowSize`. -/
  topM_size : ∀ inst ∈ topM, MatchingFlowSize inst I.n I.m I.terminals.length
  /-- Operation-specific progress, call bounds, and real instruction bound. -/
  kind_spec : ∃ kind : StepKind, match kind with
    | .removeTerm | .contract => StepAccountAlive F cStep I S S' T topM roundM ess split
    | .safeEdge => StepAccountSafeEdge F cStep cEss I S S' T topM roundM ess split
    | .roundRemove => StepAccountRoundRemove F cStep cRound I S S' T topM roundM ess split

/-- Pure data bundle for the word-RAM subroutines called by the Algorithm 4 main loop: one-step
routine (`stepCode`), output-writing routine (`outCode`), and their register and resource
parameters. Validity and specifications are separated in `WeightedSubroutines.IsValid`. -/
structure WeightedSubroutines where
  /-- Register count of the one-step routine. -/
  stepRegs : ℕ
  /-- State pointer register of `stepCode` (preserved). -/
  stepSt : Fin stepRegs
  /-- Frontier register of `stepCode` (updated). -/
  stepFr : Fin stepRegs
  /-- Structured code implementing one non-empty step of `Algorithm.GLWState.stepWith`. -/
  stepCode : Code .standard stepRegs
  /-- Step constant factor. -/
  cStep : ℕ
  /-- `RoundAndRemove` matching-call multiplier. -/
  cRound : ℕ
  /-- Safe-edge essential-call multiplier. -/
  cEss : ℕ
  /-- Per-step frontier growth constant `cFr` (`Δfr = cFr * (L + 1) ^ dFr`). -/
  cFr : ℕ
  /-- Per-step frontier growth exponent `dFr`. -/
  dFr : ℕ
  /-- Register count of the output-writing routine. -/
  outRegs : ℕ
  /-- State pointer register of `outCode`. -/
  outSt : Fin outRegs
  /-- Frontier register of `outCode`. -/
  outFr : Fin outRegs
  /-- Output list address register of `outCode`. -/
  outAddr : Fin outRegs
  /-- Structured code writing `S.part` as a length-prefixed list (`outputList`) at the frontier. -/
  outCode : Code .standard outRegs
  /-- Linear time constant of `outCode`. -/
  cOut : ℕ

/-- Postcondition of a single `stepCode` invocation in `WeightedSubroutines`: records the held next
state `S'`, preserved state pointer, updated frontier within budget, and step cost accounting. -/
structure WeightedSubroutines.StepPost (F : FlowOracle) (sub : WeightedSubroutines)
    (I : WeightedInstance) (st ℓ fr L : ℕ) (S S' : Algorithm.GLWState) (fr' T : ℕ)
    (topM roundM ess split : List MinCostFlow.Instance) (y : Data sub.stepRegs) : Prop where
  /-- Memory holds the updated state `S'` at `st` with frontier `fr'`. -/
  holdsState : HoldsState y.mem st ℓ I.m fr' S'
  /-- Register `stepSt` still holds `st`. -/
  regs_rSt_eq : y.regs sub.stepSt = st
  /-- Register `stepFr` holds the updated frontier `fr'`. -/
  regs_rFr_eq : y.regs sub.stepFr = fr'
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ fr'
  /-- Frontier increase stays within the per-step polynomial budget. -/
  fr_le : fr' ≤ fr + sub.cFr * (L + 1) ^ sub.dFr
  /-- Per-step flow-call and instruction accounting holds. -/
  account : StepAccount F sub.cStep sub.cRound sub.cEss I S S' T topM roundM ess split

/-- Correctness, randomness-freedom, and time specifications for `WeightedSubroutines` relative
to a flow oracle `F`. -/
structure WeightedSubroutines.IsValid (F : FlowOracle) (sub : WeightedSubroutines) : Prop where
  /-- `stepSt` and `stepFr` are distinct registers. -/
  stepSt_ne_fr : sub.stepSt ≠ sub.stepFr
  /-- `stepCode` uses no `rand` instruction. -/
  step_isRandFree : sub.stepCode.IsRandFree
  /-- Specification of `stepCode` on any held non-empty valid state with capped capacities, at any
  fitting limb width `ℓ ≥ 1` and input-size bound `L`. -/
  step_spec : ∀ {I : WeightedInstance} {w st ℓ fr L : ℕ} {S : Algorithm.GLWState}
      {x : Data sub.stepRegs},
    I.IsValid → HasPositiveWeights I →
    SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight →
    GLWInv I S → S.alive ≠ [] →
    Algorithm.numEdges S.adj ≤ I.m →
    (∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1) →
    3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L →
    numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2 →
    HoldsState x.mem st ℓ I.m fr S →
    x.regs sub.stepSt = st → x.regs sub.stepFr = fr →
    Fits w (2 ^ ℓ) →
    fr + sub.cFr * (L + 1) ^ sub.dFr < 2 ^ w →
    ∃ y S' fr' T topM roundM ess split,
      ExecWithin w sub.stepCode x y T ∧
      WeightedSubroutines.StepPost F sub I st ℓ fr L S S' fr' T topM roundM ess split y
  /-- `outSt` and `outFr` are distinct. -/
  outSt_ne_fr : sub.outSt ≠ sub.outFr
  /-- `outCode` uses no `rand` instruction. -/
  out_isRandFree : sub.outCode.IsRandFree
  /-- Specification of `outCode`: writes `S.part` as `outputList y.mem (y.regs outAddr)`. -/
  out_spec : ∀ {I : WeightedInstance} {w st ℓ fr : ℕ} {S : Algorithm.GLWState}
      {x : Data sub.outRegs},
    GLWInv I S →
    HoldsState x.mem st ℓ I.m fr S →
    x.regs sub.outSt = st → x.regs sub.outFr = fr →
    Fits w (fr + I.n + 1) →
    ∃ y, ExecWithin w sub.outCode x y (sub.cOut * (I.n + 1)) ∧
      outputList y.mem (y.regs sub.outAddr) = S.part ∧
      Fits w (y.regs sub.outAddr + S.part.length)

/-! ## Combined register file and main program -/

/-- Total register count of `glWeightedCode sub`: caller registers (`0..5`), plus disjoint banks
for `initStateCode` (`24`), `capInitCode` (`28`), `sub.stepCode`, and `sub.outCode`. -/
@[expose] def mainRegs (sub : WeightedSubroutines) : ℕ :=
  6 + 24 + 28 + sub.stepRegs + sub.outRegs

namespace MainReg

variable (sub : WeightedSubroutines)

/-- Caller state pointer `st`. -/
abbrev rSt : Fin (mainRegs sub) := ⟨0, by unfold mainRegs; omega⟩
/-- Caller frontier `fr`. -/
abbrev rFr : Fin (mainRegs sub) := ⟨1, by unfold mainRegs; omega⟩
/-- Caller cached `alive.length`. -/
abbrev rAlLen : Fin (mainRegs sub) := ⟨2, by unfold mainRegs; omega⟩
/-- Caller constant `0`. -/
abbrev rZero : Fin (mainRegs sub) := ⟨3, by unfold mainRegs; omega⟩
/-- Caller scratch register. -/
abbrev rTmp : Fin (mainRegs sub) := ⟨4, by unfold mainRegs; omega⟩
/-- Caller final output address register. -/
abbrev rOut : Fin (mainRegs sub) := ⟨5, by unfold mainRegs; omega⟩

/-- Register embedding for `initStateCode` (`6 .. 29`). -/
@[expose] def initBank (i : Fin 24) : Fin (mainRegs sub) :=
  ⟨6 + i.1, by unfold mainRegs; omega⟩

/-- Register embedding for `capInitCode` (`30 .. 57`). -/
@[expose] def capBank (i : Fin 28) : Fin (mainRegs sub) :=
  ⟨30 + i.1, by unfold mainRegs; omega⟩

/-- Register embedding for `sub.stepCode` (`58 .. 58 + stepRegs - 1`). -/
@[expose] def stepBank (i : Fin sub.stepRegs) : Fin (mainRegs sub) :=
  ⟨58 + i.1, by unfold mainRegs; omega⟩

/-- Register embedding for `sub.outCode` (`58 + stepRegs ..`). -/
@[expose] def outBank (i : Fin sub.outRegs) : Fin (mainRegs sub) :=
  ⟨58 + sub.stepRegs + i.1, by unfold mainRegs; omega⟩

/-- `initBank sub` is injective. -/
theorem initBank_inj : (initBank sub).Injective := fun _ _ h =>
  Fin.ext (by simp only [initBank, Fin.mk.injEq] at h; omega)

/-- `capBank sub` is injective. -/
theorem capBank_inj : (capBank sub).Injective := fun _ _ h =>
  Fin.ext (by simp only [capBank, Fin.mk.injEq] at h; omega)

/-- `stepBank sub` is injective. -/
theorem stepBank_inj : (stepBank sub).Injective := fun _ _ h =>
  Fin.ext (by simp only [stepBank, Fin.mk.injEq] at h; omega)

/-- `outBank sub` is injective. -/
theorem outBank_inj : (outBank sub).Injective := fun _ _ h =>
  Fin.ext (by simp only [outBank, Fin.mk.injEq] at h; omega)

end MainReg

open MainReg

/-- Body of the main loop of Algorithm 4: pass `(rSt, rFr)` into `stepBank`, run `sub.stepCode`,
copy back `rFr`, and reload `rAlLen = *(rSt + 2)`. -/
@[expose] def mainLoopBody (sub : WeightedSubroutines) : Code .standard (mainRegs sub) :=
  Code.seq (.op (.copy (stepBank sub sub.stepSt) (rSt sub))) <|
  Code.seq (.op (.copy (stepBank sub sub.stepFr) (rFr sub))) <|
  Code.seq (sub.stepCode.rename (stepBank sub)) <|
  Code.seq (.op (.copy (rFr sub) (stepBank sub sub.stepFr))) <|
  Code.seq (.op (.const (rTmp sub) 2)) <|
  Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
  .op (.load (rAlLen sub) (rTmp sub))

/-- Complete structured word-RAM code for Algorithm 4 (`GLWeightedPartition`). -/
@[expose] def glWeightedCode (sub : WeightedSubroutines) : Code .standard (mainRegs sub) :=
  Code.seq (initStateCode.rename (initBank sub)) <|
  Code.seq (.op (.copy (rSt sub) (initBank sub InitReg.rSt))) <|
  Code.seq (.op (.copy (rFr sub) (initBank sub InitReg.rFr))) <|
  Code.seq (.op (.copy (capBank sub CapReg.rSt) (rSt sub))) <|
  Code.seq (.op (.copy (capBank sub CapReg.rFr) (rFr sub))) <|
  Code.seq (capInitCode.rename (capBank sub)) <|
  Code.seq (.op (.copy (rFr sub) (capBank sub CapReg.rFr))) <|
  Code.seq (.op (.const (rZero sub) 0)) <|
  Code.seq (.op (.const (rTmp sub) 2)) <|
  Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
  Code.seq (.op (.load (rAlLen sub) (rTmp sub))) <|
  Code.seq (.loop (.lt (rZero sub) (rAlLen sub)) (mainLoopBody sub)) <|
  Code.seq (.op (.copy (outBank sub sub.outSt) (rSt sub))) <|
  Code.seq (.op (.copy (outBank sub sub.outFr) (rFr sub))) <|
  Code.seq (sub.outCode.rename (outBank sub)) <|
  .op (.copy (rOut sub) (outBank sub sub.outAddr))

/-- Flat word-RAM program for Algorithm 4 (Proposition 5.9). -/
@[expose] def glWeightedProgram (sub : WeightedSubroutines) : Program .standard (mainRegs sub) :=
  (glWeightedCode sub).program (rOut sub)

/-- `glWeightedProgram sub` uses no `rand` instruction whenever `sub` is valid. -/
theorem glWeightedProgram_isRandFree {F : FlowOracle} {sub : WeightedSubroutines}
    (hsub : sub.IsValid F) : (glWeightedProgram sub).IsRandFree := by
  unfold glWeightedProgram
  rw [Code.isRandFree_program]
  unfold glWeightedCode mainLoopBody
  refine ⟨RAM.isRandFree_rename _ isRandFree_initStateCode, trivial, trivial, trivial, trivial,
    RAM.isRandFree_rename _ isRandFree_capInitCode, trivial, trivial, trivial, trivial, trivial,
    ⟨trivial, trivial, RAM.isRandFree_rename _ hsub.step_isRandFree, trivial, trivial, trivial,
      trivial⟩,
    trivial, trivial, RAM.isRandFree_rename _ hsub.out_isRandFree, trivial⟩

/-! ## Inductive verification and accounting of the main loop -/

/-- Cumulative trace and instruction accounting for a run of the main loop from state `S` to an
empty state `S_end`. -/
structure LoopTrace (F : FlowOracle) (sub : WeightedSubroutines)
    (I : WeightedInstance) (S S_end : Algorithm.GLWState)
    (T : ℕ) (topM roundM ess split : List MinCostFlow.Instance) : Prop where
  /-- `S_end` satisfies `GLWInv I`. -/
  inv_end : GLWInv I S_end
  /-- `S_end` has no live vertices left. -/
  empty_end : S_end.alive = []
  /-- `S_end` is reached from `S` in at most `glwMeasure S` steps of `stepWith`. -/
  reached : ∃ steps ≤ glwMeasure S,
    (fun s : Option Algorithm.GLWState => s.bind fun st =>
      st.stepWith (flowMatchingOracle F)
        (flowSplitAssignmentOracle F (flowEssentialOracle F)))^[steps] (some S) = some S_end
  /-- Top-level matching call count bound. -/
  topM_len : topM.length ≤ glwMeasure S
  /-- Every top-level matching call satisfies `MatchingFlowSize`. -/
  topM_size : ∀ inst ∈ topM, MatchingFlowSize inst I.n I.m I.terminals.length
  /-- `RoundAndRemove` matching call count bound. -/
  roundM_len : roundM.length ≤ sub.cRound * S.terminals.length * (min I.terminals.length I.m) ^ 2
  /-- Every `RoundAndRemove` matching call satisfies `MatchingFlowSize`. -/
  roundM_size : ∀ inst ∈ roundM, MatchingFlowSize inst I.n I.m I.terminals.length
  /-- Essential-terminal call count bound. -/
  ess_len : ess.length ≤ sub.cEss * Algorithm.numEdges S.adj * (I.n + 1) * (I.terminals.length + 1)
  /-- Every essential-terminal call satisfies `CompactEssentialFlowSize`. -/
  ess_size : ∀ inst ∈ ess, CompactEssentialFlowSize inst I.m
  /-- Split-cost call count bound. -/
  split_len : split.length ≤ Algorithm.numEdges S.adj
  /-- Every split-cost call satisfies `SplitCostFlowSize`. -/
  split_size : ∀ inst ∈ split, SplitCostFlowSize inst I.n I.terminals.length
    (maxWeight I.terminalSet I.weight)
  /-- Cumulative real instruction bound. -/
  time_le : (T : ℝ) ≤
    (sub.cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
      (roundM.map (timeBound F.K F.ε)).sum + (ess.map (timeBound F.K F.ε)).sum +
      (split.map (timeBound F.K F.ε)).sum) +
    ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) +
    (sub.cStep : ℝ) * (S.alive.length : ℝ) * (((I.n : ℝ) + I.m + 1) +
      (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
    (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) *
      (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) +
    (sub.cStep : ℝ) * (S.terminals.length : ℝ) *
      (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1))

/-- Helper: `Real.log (a + 2) ≥ 0` for any `a ≥ 0`. -/
private theorem log_add_two_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ Real.log (a + 2) :=
  Real.log_nonneg (by linarith)

/-- Helper: `LoopTrace` for the base case `S.alive = []` (2 loop-exit instructions). -/
private theorem loopTrace_nil {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S : Algorithm.GLWState}
    (hinv : GLWInv I S) (hempty : S.alive = []) :
    LoopTrace F sub I S S 2 [] [] [] [] := by
  refine ⟨hinv, hempty, ⟨0, Nat.zero_le _, rfl⟩,
    by simp only [List.length_nil]; exact Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
    by simp only [List.length_nil]; exact Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
    by simp only [List.length_nil]; exact Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
    by simp only [List.length_nil]; exact Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, ?_⟩
  simp only [List.map_nil, List.sum_nil, add_zero, mul_zero, zero_add, Nat.cast_ofNat]
  have hlog1 : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) :=
    log_add_two_nonneg (by positivity)
  have hlog2 : 0 ≤ Real.log ((I.n : ℝ) + 2) := log_add_two_nonneg (Nat.cast_nonneg _)
  have hC : (0 : ℝ) ≤ (sub.cStep : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (glwMeasure S : ℝ) := Nat.cast_nonneg _
  have h1 : (2 : ℝ) ≤ ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) := by nlinarith
  have h2 : (0 : ℝ) ≤ (sub.cStep : ℝ) * (S.alive.length : ℝ) *
      (((I.n : ℝ) + I.m + 1) +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) := by positivity
  have h3 : (0 : ℝ) ≤ (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) *
      (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) := by positivity
  have h4 : (0 : ℝ) ≤ (sub.cStep : ℝ) * (S.terminals.length : ℝ) *
      (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1)) := by positivity
  linarith

/-- Time inequality for `loopTrace_cons_alive`. -/
private theorem loopTrace_cons_alive_time {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S S' : Algorithm.GLWState} {T₁ T₂ : ℕ}
    {topM₁ topM₂ roundM₂ ess₂ split₂ : List MinCostFlow.Instance}
    (hμ_lt : glwMeasure S' < glwMeasure S) (hal_lt : S'.alive.length < S.alive.length)
    (hed_le : Algorithm.numEdges S'.adj ≤ Algorithm.numEdges S.adj)
    (ht_le : S'.terminals.length ≤ S.terminals.length)
    (hT1 : (T₁ : ℝ) ≤ (sub.cStep : ℝ) * ((topM₁.map (timeBound F.K F.ε)).sum +
      ((I.n : ℝ) + I.m + 1) +
      (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)))
    (hT2 : (T₂ : ℝ) ≤
      (sub.cStep : ℝ) * ((topM₂.map (timeBound F.K F.ε)).sum +
        (roundM₂.map (timeBound F.K F.ε)).sum + (ess₂.map (timeBound F.K F.ε)).sum +
        (split₂.map (timeBound F.K F.ε)).sum) +
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S' : ℝ) + 1) +
      (sub.cStep : ℝ) * (S'.alive.length : ℝ) * (((I.n : ℝ) + I.m + 1) +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
      (sub.cStep : ℝ) * (Algorithm.numEdges S'.adj : ℝ) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) +
      (sub.cStep : ℝ) * (S'.terminals.length : ℝ) *
        (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1))) :
    (((T₁ + 6) + 2 + T₂ : ℕ) : ℝ) ≤
      (sub.cStep : ℝ) * (((topM₁ ++ topM₂).map (timeBound F.K F.ε)).sum +
        (([] ++ roundM₂).map (timeBound F.K F.ε)).sum +
        (([] ++ ess₂).map (timeBound F.K F.ε)).sum +
        (([] ++ split₂).map (timeBound F.K F.ε)).sum) +
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) +
      (sub.cStep : ℝ) * (S.alive.length : ℝ) * (((I.n : ℝ) + I.m + 1) +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
      (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) +
      (sub.cStep : ℝ) * (S.terminals.length : ℝ) *
        (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) := by
  simp only [List.nil_append, List.map_append, List.sum_append, Nat.cast_add, Nat.cast_ofNat]
  have hC_nn : (0 : ℝ) ≤ (sub.cStep : ℝ) := Nat.cast_nonneg _
  have hlog1 : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) :=
    log_add_two_nonneg (by positivity)
  have hlog2 : 0 ≤ Real.log ((I.n : ℝ) + 2) := log_add_two_nonneg (Nat.cast_nonneg _)
  have hμ_r : (glwMeasure S' : ℝ) + 1 ≤ (glwMeasure S : ℝ) := by
    exact_mod_cast (by omega : glwMeasure S' + 1 ≤ glwMeasure S)
  have hal_r : (S'.alive.length : ℝ) + 1 ≤ (S.alive.length : ℝ) := by
    exact_mod_cast (by omega : S'.alive.length + 1 ≤ S.alive.length)
  have hed_le_r : (Algorithm.numEdges S'.adj : ℝ) ≤ (Algorithm.numEdges S.adj : ℝ) :=
    Nat.cast_le.mpr hed_le
  have ht_le_r : (S'.terminals.length : ℝ) ≤ (S.terminals.length : ℝ) :=
    Nat.cast_le.mpr ht_le
  let A : ℝ := ((I.n : ℝ) + I.m + 1) +
    (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)
  have h1 : (sub.cStep : ℝ) * (S'.alive.length : ℝ) * A + (sub.cStep : ℝ) * A ≤
      (sub.cStep : ℝ) * (S.alive.length : ℝ) * A := by
    nlinarith [mul_nonneg hC_nn (by positivity : (0 : ℝ) ≤ A)]
  dsimp only [A] at h1
  have h2 : (sub.cStep : ℝ) * (Algorithm.numEdges S'.adj : ℝ) *
      (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) ≤
      (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) * _ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hed_le_r hC_nn) (by positivity)
  have h3 : (sub.cStep : ℝ) * (S'.terminals.length : ℝ) *
      (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1)) ≤
      (sub.cStep : ℝ) * (S.terminals.length : ℝ) * _ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_r hC_nn) (by positivity)
  have hμ_mul : ((sub.cStep : ℝ) + 10) * ((glwMeasure S' : ℝ) + 1) + 8 ≤
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) := by nlinarith
  linarith

/-- Helper: prepend a `removeTerm` or `contract` step onto a tail `LoopTrace`. -/
private theorem loopTrace_cons_alive {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S S' S_end : Algorithm.GLWState} {T₁ T₂ : ℕ}
    {topM₁ roundM₁ ess₁ split₁ topM₂ roundM₂ ess₂ split₂ : List MinCostFlow.Instance}
    (hμ_lt : glwMeasure S' < glwMeasure S)
    (hacc : StepAccount F sub.cStep sub.cRound sub.cEss I S S' T₁ topM₁ roundM₁ ess₁ split₁)
    (htr : LoopTrace F sub I S' S_end T₂ topM₂ roundM₂ ess₂ split₂)
    (hk : StepAccountAlive F sub.cStep I S S' T₁ topM₁ roundM₁ ess₁ split₁) :
    LoopTrace F sub I S S_end ((T₁ + 6) + 2 + T₂)
      (topM₁ ++ topM₂) (roundM₁ ++ roundM₂) (ess₁ ++ ess₂) (split₁ ++ split₂) := by
  obtain ⟨hal_lt, rfl, rfl, rfl, hT1⟩ := hk
  obtain ⟨steps, hsteps_le, hsteps_eq⟩ := htr.reached
  exact ⟨htr.inv_end, htr.empty_end,
    ⟨steps + 1, by omega, by
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, hacc.refines]
      exact hsteps_eq⟩,
    by rw [List.length_append]; have := hacc.topM_len; have := htr.topM_len; omega,
    fun inst hi => (List.mem_append.mp hi).elim (hacc.topM_size inst) (htr.topM_size inst),
    by simpa only [List.nil_append] using htr.roundM_len.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hacc.terms_le)),
    by simpa only [List.nil_append] using htr.roundM_size,
    by simpa only [List.nil_append] using htr.ess_len.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hacc.edges_le))),
    by simpa only [List.nil_append] using htr.ess_size,
    by simpa only [List.nil_append] using htr.split_len.trans hacc.edges_le,
    by simpa only [List.nil_append] using htr.split_size,
    loopTrace_cons_alive_time hμ_lt hal_lt hacc.edges_le hacc.terms_le hT1 htr.time_le⟩

/-- Time inequality for `loopTrace_cons_safeEdge`. -/
private theorem loopTrace_cons_safeEdge_time {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S S' S_end : Algorithm.GLWState} {T₁ T₂ : ℕ}
    {topM₁ ess₁ split₁ topM₂ roundM₂ ess₂ split₂ : List MinCostFlow.Instance}
    (hμ_lt : glwMeasure S' < glwMeasure S)
    (hed_lt : Algorithm.numEdges S'.adj < Algorithm.numEdges S.adj)
    (hal_le : S'.alive.length ≤ S.alive.length) (ht_le : S'.terminals.length ≤ S.terminals.length)
    (htr : LoopTrace F sub I S' S_end T₂ topM₂ roundM₂ ess₂ split₂)
    (hT1 : (T₁ : ℝ) ≤ (sub.cStep : ℝ) *
      ((topM₁.map (timeBound F.K F.ε)).sum + (ess₁.map (timeBound F.K F.ε)).sum +
        (split₁.map (timeBound F.K F.ε)).sum +
        ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2)))) :
    (((T₁ + 6) + 2 + T₂ : ℕ) : ℝ) ≤
      (sub.cStep : ℝ) * (((topM₁ ++ topM₂).map (timeBound F.K F.ε)).sum +
        (([] ++ roundM₂).map (timeBound F.K F.ε)).sum +
        ((ess₁ ++ ess₂).map (timeBound F.K F.ε)).sum +
        ((split₁ ++ split₂).map (timeBound F.K F.ε)).sum) +
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) +
      (sub.cStep : ℝ) * (S.alive.length : ℝ) * (((I.n : ℝ) + I.m + 1) +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
      (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) +
      (sub.cStep : ℝ) * (S.terminals.length : ℝ) *
        (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) := by
  simp only [List.nil_append, List.map_append, List.sum_append, Nat.cast_add, Nat.cast_ofNat]
  have hC_nn : (0 : ℝ) ≤ (sub.cStep : ℝ) := Nat.cast_nonneg _
  have hlog1 : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) :=
    log_add_two_nonneg (by positivity)
  have hlog2 : 0 ≤ Real.log ((I.n : ℝ) + 2) := log_add_two_nonneg (Nat.cast_nonneg _)
  have hμ_r : (glwMeasure S' : ℝ) + 1 ≤ (glwMeasure S : ℝ) := by
    exact_mod_cast (by omega : glwMeasure S' + 1 ≤ glwMeasure S)
  have hed_r : (Algorithm.numEdges S'.adj : ℝ) + 1 ≤ (Algorithm.numEdges S.adj : ℝ) := by
    exact_mod_cast (by omega : Algorithm.numEdges S'.adj + 1 ≤ Algorithm.numEdges S.adj)
  have hal_le_r : (S'.alive.length : ℝ) ≤ (S.alive.length : ℝ) := Nat.cast_le.mpr hal_le
  have ht_le_r : (S'.terminals.length : ℝ) ≤ (S.terminals.length : ℝ) := Nat.cast_le.mpr ht_le
  have h1 : (sub.cStep : ℝ) * (S'.alive.length : ℝ) *
      (((I.n : ℝ) + I.m + 1) + (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) ≤
      (sub.cStep : ℝ) * (S.alive.length : ℝ) * _ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hal_le_r hC_nn) (by positivity)
  let B : ℝ := ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
    ((I.n : ℝ) * I.terminals.length + 2) *
      (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + Real.log ((I.n : ℝ) + 2))
  have h2 : (sub.cStep : ℝ) * (Algorithm.numEdges S'.adj : ℝ) * B + (sub.cStep : ℝ) * B ≤
      (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) * B := by
    nlinarith [mul_nonneg hC_nn (by positivity : (0 : ℝ) ≤ B)]
  dsimp only [B] at h2
  have h3 : (sub.cStep : ℝ) * (S'.terminals.length : ℝ) *
      (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1)) ≤
      (sub.cStep : ℝ) * (S.terminals.length : ℝ) * _ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_r hC_nn) (by positivity)
  have hμ_mul : ((sub.cStep : ℝ) + 10) * ((glwMeasure S' : ℝ) + 1) + 8 ≤
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) := by nlinarith
  have hT2 := htr.time_le
  linarith

/-- Helper: prepend a `safeEdge` step onto a tail `LoopTrace`. -/
private theorem loopTrace_cons_safeEdge {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S S' S_end : Algorithm.GLWState} {T₁ T₂ : ℕ}
    {topM₁ roundM₁ ess₁ split₁ topM₂ roundM₂ ess₂ split₂ : List MinCostFlow.Instance}
    (hμ_lt : glwMeasure S' < glwMeasure S)
    (hacc : StepAccount F sub.cStep sub.cRound sub.cEss I S S' T₁ topM₁ roundM₁ ess₁ split₁)
    (htr : LoopTrace F sub I S' S_end T₂ topM₂ roundM₂ ess₂ split₂)
    (hk : StepAccountSafeEdge F sub.cStep sub.cEss I S S' T₁ topM₁ roundM₁ ess₁ split₁) :
    LoopTrace F sub I S S_end ((T₁ + 6) + 2 + T₂)
      (topM₁ ++ topM₂) (roundM₁ ++ roundM₂) (ess₁ ++ ess₂) (split₁ ++ split₂) := by
  obtain ⟨hed_lt, rfl, hess_len, hess_sz, hsp_len, hsp_sz, hT1⟩ := hk
  obtain ⟨steps, hsteps_le, hsteps_eq⟩ := htr.reached
  refine ⟨htr.inv_end, htr.empty_end,
    ⟨steps + 1, by omega, by
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, hacc.refines]
      exact hsteps_eq⟩,
    by rw [List.length_append]; have := hacc.topM_len; have := htr.topM_len; omega,
    fun inst hi => (List.mem_append.mp hi).elim (hacc.topM_size inst) (htr.topM_size inst),
    by simpa only [List.nil_append] using htr.roundM_len.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hacc.terms_le)),
    by simpa only [List.nil_append] using htr.roundM_size, ?_,
    fun inst hi => (List.mem_append.mp hi).elim (hess_sz inst) (htr.ess_size inst),
    by rw [List.length_append]; have := htr.split_len; omega,
    fun inst hi => (List.mem_append.mp hi).elim (hsp_sz inst) (htr.split_size inst),
    loopTrace_cons_safeEdge_time hμ_lt hed_lt hacc.alive_le hacc.terms_le htr hT1⟩
  rw [List.length_append]
  have h1 := htr.ess_len
  have hstep : sub.cEss * (Algorithm.numEdges S'.adj + 1) * (I.n + 1) *
      (I.terminals.length + 1) ≤
      sub.cEss * Algorithm.numEdges S.adj * (I.n + 1) * (I.terminals.length + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hring : sub.cEss * (Algorithm.numEdges S'.adj + 1) * (I.n + 1) *
      (I.terminals.length + 1) =
      sub.cEss * Algorithm.numEdges S'.adj * (I.n + 1) * (I.terminals.length + 1) +
      sub.cEss * (I.n + 1) * (I.terminals.length + 1) := by ring
  omega

/-- Time inequality for `loopTrace_cons_roundRemove`. -/
private theorem loopTrace_cons_roundRemove_time {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S S' S_end : Algorithm.GLWState} {T₁ T₂ : ℕ}
    {topM₁ roundM₁ topM₂ roundM₂ ess₂ split₂ : List MinCostFlow.Instance}
    (hμ_lt : glwMeasure S' < glwMeasure S) (ht_lt : S'.terminals.length < S.terminals.length)
    (hal_le : S'.alive.length ≤ S.alive.length)
    (hed_le : Algorithm.numEdges S'.adj ≤ Algorithm.numEdges S.adj)
    (htr : LoopTrace F sub I S' S_end T₂ topM₂ roundM₂ ess₂ split₂)
    (hT1 : (T₁ : ℝ) ≤ (sub.cStep : ℝ) *
      ((topM₁.map (timeBound F.K F.ε)).sum + (roundM₁.map (timeBound F.K F.ε)).sum +
        ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1))) :
    (((T₁ + 6) + 2 + T₂ : ℕ) : ℝ) ≤
      (sub.cStep : ℝ) * (((topM₁ ++ topM₂).map (timeBound F.K F.ε)).sum +
        ((roundM₁ ++ roundM₂).map (timeBound F.K F.ε)).sum +
        (([] ++ ess₂).map (timeBound F.K F.ε)).sum +
        (([] ++ split₂).map (timeBound F.K F.ε)).sum) +
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) +
      (sub.cStep : ℝ) * (S.alive.length : ℝ) * (((I.n : ℝ) + I.m + 1) +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
      (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) +
      (sub.cStep : ℝ) * (S.terminals.length : ℝ) *
        (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) := by
  simp only [List.nil_append, List.map_append, List.sum_append, Nat.cast_add, Nat.cast_ofNat]
  have hC_nn : (0 : ℝ) ≤ (sub.cStep : ℝ) := Nat.cast_nonneg _
  have hlog1 : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) :=
    log_add_two_nonneg (by positivity)
  have hlog2 : 0 ≤ Real.log ((I.n : ℝ) + 2) := log_add_two_nonneg (Nat.cast_nonneg _)
  have hμ_r : (glwMeasure S' : ℝ) + 1 ≤ (glwMeasure S : ℝ) := by
    exact_mod_cast (by omega : glwMeasure S' + 1 ≤ glwMeasure S)
  have ht_r : (S'.terminals.length : ℝ) + 1 ≤ (S.terminals.length : ℝ) := by
    exact_mod_cast (by omega : S'.terminals.length + 1 ≤ S.terminals.length)
  have hal_le_r : (S'.alive.length : ℝ) ≤ (S.alive.length : ℝ) := Nat.cast_le.mpr hal_le
  have hed_le_r : (Algorithm.numEdges S'.adj : ℝ) ≤ (Algorithm.numEdges S.adj : ℝ) :=
    Nat.cast_le.mpr hed_le
  have h1 : (sub.cStep : ℝ) * (S'.alive.length : ℝ) *
      (((I.n : ℝ) + I.m + 1) + (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) ≤
      (sub.cStep : ℝ) * (S.alive.length : ℝ) * _ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hal_le_r hC_nn) (by positivity)
  have h2 : (sub.cStep : ℝ) * (Algorithm.numEdges S'.adj : ℝ) *
      (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) ≤
      (sub.cStep : ℝ) * (Algorithm.numEdges S.adj : ℝ) * _ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hed_le_r hC_nn) (by positivity)
  let C : ℝ := ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
    ((I.n : ℝ) + I.m + 1)
  have h3 : (sub.cStep : ℝ) * (S'.terminals.length : ℝ) * C + (sub.cStep : ℝ) * C ≤
      (sub.cStep : ℝ) * (S.terminals.length : ℝ) * C := by
    nlinarith [mul_nonneg hC_nn (by positivity : (0 : ℝ) ≤ C)]
  dsimp only [C] at h3
  have hμ_mul : ((sub.cStep : ℝ) + 10) * ((glwMeasure S' : ℝ) + 1) + 8 ≤
      ((sub.cStep : ℝ) + 10) * ((glwMeasure S : ℝ) + 1) := by nlinarith
  have hT2 := htr.time_le
  linarith

/-- Helper: prepend a `roundRemove` step onto a tail `LoopTrace`. -/
private theorem loopTrace_cons_roundRemove {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S S' S_end : Algorithm.GLWState} {T₁ T₂ : ℕ}
    {topM₁ roundM₁ ess₁ split₁ topM₂ roundM₂ ess₂ split₂ : List MinCostFlow.Instance}
    (hμ_lt : glwMeasure S' < glwMeasure S)
    (hacc : StepAccount F sub.cStep sub.cRound sub.cEss I S S' T₁ topM₁ roundM₁ ess₁ split₁)
    (htr : LoopTrace F sub I S' S_end T₂ topM₂ roundM₂ ess₂ split₂)
    (hk : StepAccountRoundRemove F sub.cStep sub.cRound I S S' T₁ topM₁ roundM₁ ess₁ split₁) :
    LoopTrace F sub I S S_end ((T₁ + 6) + 2 + T₂)
      (topM₁ ++ topM₂) (roundM₁ ++ roundM₂) (ess₁ ++ ess₂) (split₁ ++ split₂) := by
  obtain ⟨ht_lt, rfl, rfl, hrm_len, hrm_sz, hT1⟩ := hk
  obtain ⟨steps, hsteps_le, hsteps_eq⟩ := htr.reached
  refine ⟨htr.inv_end, htr.empty_end,
    ⟨steps + 1, by omega, by
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, hacc.refines]
      exact hsteps_eq⟩,
    by rw [List.length_append]; have := hacc.topM_len; have := htr.topM_len; omega,
    fun inst hi => (List.mem_append.mp hi).elim (hacc.topM_size inst) (htr.topM_size inst), ?_,
    fun inst hi => (List.mem_append.mp hi).elim (hrm_sz inst) (htr.roundM_size inst),
    by simpa only [List.nil_append] using htr.ess_len.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hacc.edges_le))),
    by simpa only [List.nil_append] using htr.ess_size,
    by simpa only [List.nil_append] using htr.split_len.trans hacc.edges_le,
    by simpa only [List.nil_append] using htr.split_size,
    loopTrace_cons_roundRemove_time hμ_lt ht_lt hacc.alive_le hacc.edges_le htr hT1⟩
  rw [List.length_append]
  have h1 := htr.roundM_len
  have hstep : sub.cRound * (S'.terminals.length + 1) * (min I.terminals.length I.m) ^ 2 ≤
      sub.cRound * S.terminals.length * (min I.terminals.length I.m) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hring : sub.cRound * (S'.terminals.length + 1) * (min I.terminals.length I.m) ^ 2 =
      sub.cRound * S'.terminals.length * (min I.terminals.length I.m) ^ 2 +
      sub.cRound * (min I.terminals.length I.m) ^ 2 := by ring
  omega

/-- Prefix of `mainLoopBody`: copy `(rSt, rFr)` into `stepBank`. -/
private theorem mainLoopBody_pre {F : FlowOracle} {sub : WeightedSubroutines}
    (hsub : sub.IsValid F) {w st fr : ℕ} {x : Data (mainRegs sub)}
    (hrSt : x.regs (rSt sub) = st) (hrFr : x.regs (rFr sub) = fr)
    (hrZero : x.regs (rZero sub) = 0) :
    ∃ z1, ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (stepBank sub sub.stepSt) (rSt sub)))
          (.op (.copy (stepBank sub sub.stepFr) (rFr sub)))) x z1 2 ∧
      z1.mem = x.mem ∧ z1.regs (rSt sub) = st ∧ z1.regs (rZero sub) = 0 ∧
      z1.regs (stepBank sub sub.stepSt) = st ∧ z1.regs (stepBank sub sub.stepFr) = fr := by
  refine WP.exists_execWithin ?_
  wram_exec [hrSt, hrFr, hrZero]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have h1 : stepBank sub sub.stepSt ≠ rSt sub := fun h => by
      have := congrArg Fin.val h; simp only [stepBank] at this; omega
    have h2 : stepBank sub sub.stepFr ≠ rSt sub := fun h => by
      have := congrArg Fin.val h; simp only [stepBank] at this; omega
    wram_simp [h1, h2, hrSt]
  · have h1 : stepBank sub sub.stepSt ≠ rZero sub := fun h => by
      have := congrArg Fin.val h; simp only [stepBank] at this; omega
    have h2 : stepBank sub sub.stepFr ≠ rZero sub := fun h => by
      have := congrArg Fin.val h; simp only [stepBank] at this; omega
    wram_simp [h1, h2, hrZero]
  · have h1 : stepBank sub sub.stepFr ≠ stepBank sub sub.stepSt := fun h =>
      hsub.stepSt_ne_fr (stepBank_inj sub h).symm
    wram_simp [h1, hrSt]
  · wram_simp [hrFr]

/-- Helper: one step of the main loop body advances `S` to `S'` with strictly smaller
`glwMeasure`. -/
private theorem mainLoopBody_step {F : FlowOracle} {sub : WeightedSubroutines}
    (hsub : sub.IsValid F)
    {I : WeightedInstance} {w st ℓ fr L : ℕ} {S : Algorithm.GLWState} {x : Data (mainRegs sub)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight)
    (hinv : GLWInv I S) (hne : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcaps : ∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt sub) = st) (hrFr : x.regs (rFr sub) = fr)
    (hrZero : x.regs (rZero sub) = 0)
    (hpow : Fits w (2 ^ ℓ))
    (hwin : fr + sub.cFr * (L + 1) ^ sub.dFr < 2 ^ w) :
    ∃ y S' fr' T topM roundM ess split,
      ExecWithin w (mainLoopBody sub) x y (T + 6) ∧
      HoldsState y.mem st ℓ I.m fr' S' ∧
      y.regs (rSt sub) = st ∧ y.regs (rFr sub) = fr' ∧ y.regs (rZero sub) = 0 ∧
      y.regs (rAlLen sub) = S'.alive.length ∧
      fr ≤ fr' ∧ fr' ≤ fr + sub.cFr * (L + 1) ^ sub.dFr ∧
      StepAccount F sub.cStep sub.cRound sub.cEss I S S' T topM roundM ess split := by
  obtain ⟨z1, h1Exec, h1Mem, h1St, h1Zero, h1SSt, h1SFr⟩ :=
    mainLoopBody_pre hsub hrSt hrFr hrZero
  obtain ⟨z2₀, S', fr', T, topM, roundM, ess, split,
      h2Exec₀, ⟨h2S₀, h2St₀, h2Fr₀, hfr_le, hfr_hi, hacc⟩⟩ :=
    hsub.step_spec (x := z1.comap (stepBank sub)) hval hpos hsplit hinv hne hedges hcaps
      hL_ge hW_bits
      (by rw [Data.comap_mem, h1Mem]; exact hS)
      (by rw [Data.comap_regs]; exact h1SSt) (by rw [Data.comap_regs]; exact h1SFr) hpow hwin
  obtain ⟨z2, h2Exec, h2Post, h2Frame⟩ := ExecWithin.rename_post (stepBank_inj sub)
    (Q := fun d => HoldsState d.mem st ℓ I.m fr' S' ∧
      d.regs sub.stepSt = st ∧ d.regs sub.stepFr = fr')
    ⟨z2₀, h2Exec₀, ⟨h2S₀, h2St₀, h2Fr₀⟩⟩
  obtain ⟨h2S, _, h2SFr⟩ := h2Post
  rw [Data.comap_mem] at h2S; rw [Data.comap_regs] at h2SFr
  have h2St : z2.regs (rSt sub) = st :=
    (h2Frame (rSt sub) fun j h => by
      have := congrArg Fin.val h; simp only [stepBank] at this; omega).trans h1St
  have h2Zero : z2.regs (rZero sub) = 0 :=
    (h2Frame (rZero sub) fun j h => by
      have := congrArg Fin.val h; simp only [stepBank] at this; omega).trans h1Zero
  have h2_al : z2.mem (st + 2) = S'.alive.length := by
    simpa only [hdrAliveLen] using h2S.header.alive_len_eq
  have hf_st2 : Fits w (st + 2) := by
    have hfr_se : stateEnd st S'.adj.length I.m ≤ fr' := h2S.state_end_le
    rw [fits_iff]; dsimp only [stateEnd] at hfr_se; omega
  obtain ⟨y, h3Exec, h3Mem, h3St, h3Fr, h3Zero, h3Al⟩ : ∃ y, ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (rFr sub) (stepBank sub sub.stepFr))) <|
       Code.seq (.op (.const (rTmp sub) 2)) <|
       Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
       .op (.load (rAlLen sub) (rTmp sub))) z2 y 4 ∧
      y.mem = z2.mem ∧ y.regs (rSt sub) = st ∧ y.regs (rFr sub) = fr' ∧
      y.regs (rZero sub) = 0 ∧ y.regs (rAlLen sub) = S'.alive.length := by
    refine WP.exists_execWithin ?_
    wram_exec [h2St, h2SFr, h2Zero, h2_al, hf_st2]
    exact ⟨rfl, by wram_simp [h2St], by wram_simp [h2SFr], by wram_simp [h2Zero], by wram_simp⟩
  have hfull : ExecWithin w (mainLoopBody sub) x y (T + 6) := by
    obtain ⟨_, ht₁, h1a⟩ := h1Exec; obtain ⟨_, ht₂, h2a⟩ := h2Exec; obtain ⟨_, ht₃, h3a⟩ := h3Exec
    cases h1a with
    | seq ha hb =>
      exact (ha.within.seq (hb.within.seq (h2a.within.seq h3a.within))).mono (by omega)
  exact ⟨y, S', fr', T, topM, roundM, ess, split, hfull,
    by rw [h3Mem]; exact h2S, h3St, h3Fr, h3Zero, h3Al, hfr_le, hfr_hi, hacc⟩

/-- Postcondition of `mainLoop_spec`: records the final held state `S_end`, preserved state pointer,
final frontier bound, and accumulated loop trace. -/
structure MainLoopPost (F : FlowOracle) (sub : WeightedSubroutines) (I : WeightedInstance)
    (st ℓ fr L μ : ℕ) (S S_end : Algorithm.GLWState) (fr_end T : ℕ)
    (topM roundM ess split : List MinCostFlow.Instance) (y : Data (mainRegs sub)) : Prop where
  /-- Memory holds the terminating state `S_end` at `st` with frontier `fr_end`. -/
  holdsState : HoldsState y.mem st ℓ I.m fr_end S_end
  /-- Register `rSt` still holds `st`. -/
  regs_rSt_eq : y.regs (rSt sub) = st
  /-- Register `rFr` holds the final frontier `fr_end`. -/
  regs_rFr_eq : y.regs (rFr sub) = fr_end
  /-- Final frontier stays within `μ` per-step frontier budgets of `fr`. -/
  fr_end_le : fr_end ≤ fr + μ * (sub.cFr * (L + 1) ^ sub.dFr)
  /-- Full call and instruction trace from `S` to `S_end`. -/
  trace : LoopTrace F sub I S S_end T topM roundM ess split

/-- Main loop inductive specification: from any held state `S` satisfying `GLWInv I S`, the
`while rZero < rAlLen` loop terminates at an empty state `S_end` with full call and time
accounting in `LoopTrace`. -/
theorem mainLoop_spec {F : FlowOracle} {sub : WeightedSubroutines} (hsub : sub.IsValid F)
    {I : WeightedInstance} {w st ℓ L : ℕ}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hpow : Fits w (2 ^ ℓ)) :
    ∀ (μ : ℕ) (S : Algorithm.GLWState) (fr : ℕ) (x : Data (mainRegs sub)),
      glwMeasure S = μ →
      GLWInv I S →
      Algorithm.numEdges S.adj ≤ I.m →
      (∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1) →
      HoldsState x.mem st ℓ I.m fr S →
      x.regs (rSt sub) = st → x.regs (rFr sub) = fr →
      x.regs (rZero sub) = 0 → x.regs (rAlLen sub) = S.alive.length →
      fr + (μ + 1) * (sub.cFr * (L + 1) ^ sub.dFr) < 2 ^ w →
      ∃ y S_end fr_end T topM roundM ess split,
        ExecWithin w (.loop (.lt (rZero sub) (rAlLen sub)) (mainLoopBody sub)) x y T ∧
        MainLoopPost F sub I st ℓ fr L μ S S_end fr_end T topM roundM ess split y := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    intro S fr x hμ hinv hedges hcaps hS hrSt hrFr hrZero hrAl hwin
    by_cases hempty : S.alive = []
    · have hnot : ¬ (Cond.lt (rZero sub) (rAlLen sub)).Holds x := by
        simp only [Cond.Holds, hrZero, hrAl, hempty, List.length_nil, lt_self_iff_false,
          not_false_eq_true]
      exact ⟨x, S, fr, 2, [], [], [], [], ExecWithin.loop_exit hnot,
        ⟨hS, hrSt, hrFr, Nat.le_add_right _ _, loopTrace_nil hinv hempty⟩⟩
    · have hcond : (Cond.lt (rZero sub) (rAlLen sub)).Holds x := by
        simp only [Cond.Holds, hrZero, hrAl]
        exact List.length_pos_of_ne_nil hempty
      have hwin1 : fr + sub.cFr * (L + 1) ^ sub.dFr < 2 ^ w := by
        have h1 : 1 * (sub.cFr * (L + 1) ^ sub.dFr) ≤
            (μ + 1) * (sub.cFr * (L + 1) ^ sub.dFr) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨z, S', fr', T₁, topM₁, roundM₁, ess₁, split₁,
          hstepExec, hS', hzSt, hzFr, hzZero, hzAl, _, hfr'_hi, hacc⟩ :=
        mainLoopBody_step hsub hval hpos hsplit hinv hempty hedges hcaps hL_ge hW_bits
          hS hrSt hrFr hrZero hpow hwin1
      obtain ⟨S_spec, hspec⟩ := stepWith_spec (flowMatchingOracle_isMatchingOracle F)
        (flowSplitAssignmentOracle_isSplitAssignmentOracle F
          (flowEssentialOracle_isEssentialListOracle F)) hpos hinv
      have hS'_eq : S' = S_spec := Option.some.inj (hacc.refines.symm.trans hspec.eq_some)
      subst hS'_eq
      have hμ_lt : glwMeasure S' < μ := hμ ▸ hspec.measure_lt hempty
      have hmul_step : (glwMeasure S' + 1) * (sub.cFr * (L + 1) ^ sub.dFr) ≤
          μ * (sub.cFr * (L + 1) ^ sub.dFr) := Nat.mul_le_mul_right _ (by omega)
      have hadd_step : (μ + 1) * (sub.cFr * (L + 1) ^ sub.dFr) =
          μ * (sub.cFr * (L + 1) ^ sub.dFr) + sub.cFr * (L + 1) ^ sub.dFr := by ring
      have hadd_s' : (glwMeasure S' + 1) * (sub.cFr * (L + 1) ^ sub.dFr) =
          glwMeasure S' * (sub.cFr * (L + 1) ^ sub.dFr) +
            sub.cFr * (L + 1) ^ sub.dFr := by ring
      obtain ⟨y, S_end, fr_end, T₂, topM₂, roundM₂, ess₂, split₂,
          hloopExec, ⟨hS_end, hySt, hyFr, hfr_end, htr⟩⟩ :=
        ih (glwMeasure S') hμ_lt S' fr' z rfl hspec.inv (hacc.edges_le.trans hedges)
          (capacities_le_of_stepWith hcaps hacc.refines) hS' hzSt hzFr hzZero hzAl (by omega)
      refine ⟨y, S_end, fr_end, (T₁ + 6) + 2 + T₂,
        topM₁ ++ topM₂, roundM₁ ++ roundM₂, ess₁ ++ ess₂, split₁ ++ split₂,
        (ExecWithin.loop_iter hcond hstepExec hloopExec).mono (by omega),
        ⟨hS_end, hySt, hyFr, by omega, ?_⟩⟩
      obtain ⟨kind, hk⟩ := hacc.kind_spec
      cases kind with
      | removeTerm | contract => exact loopTrace_cons_alive (hμ.symm ▸ hμ_lt) hacc htr hk
      | safeEdge => exact loopTrace_cons_safeEdge (hμ.symm ▸ hμ_lt) hacc htr hk
      | roundRemove => exact loopTrace_cons_roundRemove (hμ.symm ▸ hμ_lt) hacc htr hk

end Papers.arxiv_2608_30945.RAM.Weighted

end
