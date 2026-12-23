/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.SplitCost.EssLoop
public import Papers.arxiv_2608_30945.RAM.SplitCost.FromEss
public import Papers.arxiv_2608_30945.RAM.SplitCost.WriteOutput

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
import Papers.arxiv_2608_30945.RAM.IO.Graph
import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath

/-!
# Held-graph Proposition 3.6 word-RAM routine

This file assembles `SplitCostRoutine F` for an unpacked flow oracle `F : RAM.FlowOracle`.
Given a held valid `SplitCostInput` in memory (`HoldsGraph`, `Block.HoldsList` for terminals,
`HoldsCapPtrs`, `HoldsWtPtrs`, and `HoldsMultiCosts` below a zero-initialized frontier `fr`), it:

1. Collects all non-terminals `ps = splitCostInputNonterminals x` via `CollectNonterms`;
2. Computes essential terminals for every `v ∈ ps` via `ComputeEssCSR F` (calling Proposition 3.2's
   `essentialRoutineCode F` on each non-terminal) and packs them into `HoldsEssCSR`;
3. Builds `splitCostInputInstance x ess`, encodes it, runs `RAM.callFlow F`, and extracts the
   positivity and flow-pointer matrices via `SplitCostFromEss F`;
4. Writes the Proposition 3.6 answer `[0]` or `1 :: α(v, t)` in base `2 ^ x.limbWidth` via
   `WriteSplitCostOutput`, establishing `SplitCostOutputPost`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure flow-value and validity helpers -/

/-- Any valid `SplitCostInput` with `Nodup` and `⊆ x.terminals` essential lists satisfies
`SplitCostNetValid`. -/
theorem splitCostInput_netValid {x : SplitCostInput} (hx : x.IsValid) {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) :
    SplitCostNetValid x.n (splitCostInputNonterminals x) x.terminals x.capacities ess where
  ps_nodup := List.nodup_range.filter _
  ts_nodup := hx.isValid.data.terminals_nodup
  disj _ hvp htt := (decide_eq_true_iff.mp (List.mem_filter.mp hvp).right) htt
  ps_lt _ hvp := List.mem_range.mp (List.mem_filter.mp hvp).left
  ts_lt := hx.isValid.data.terminals_lt
  caps_length := hx.isValid.data.capacities_length
  ess_nodup := hess_nd
  ess_subset := hess_sub

/-- Every edge flow decoded from a correct answer of `splitCostFlowInstance` is bounded by the
total non-terminal weight `W = (ps.map weight).sum`. -/
theorem edgeFlowOn_splitCost_le_sum_weights {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} (hv : SplitCostNetValid n ps ts caps ess)
    {out : List ℕ} (hout : (splitCostFlowInstance n ps ts caps weight crt ess).IsCorrectAnswer out)
    {vals : List ℤ} (hdec : decodeFlowAnswer (splitCostFlowInstance n ps ts caps weight crt ess) out
      = some vals) {v t : ℕ} (hvlt : v < n) (ht : t ∈ ts) :
    edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v t ≤
      (ps.map weight).sum := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  rcases decodeFlowAnswer_of_isCorrectAnswer hout with hinf | ⟨f, hopt⟩
  · rw [hinf.decoded_eq_none] at hdec; cases hdec
  · have hmin := hopt.isMinCost
    rw [hopt.decoded_eq_some] at hdec
    have hvals : vals = (List.finRange I.m).map f := Option.some.inj hdec.symm
    have hlen : vals.length = I.m := by rw [hvals, List.length_map, List.length_finRange]
    by_cases hmem : v ∈ ps ∧ t ∈ ess v
    · obtain ⟨hvp, hte⟩ := hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hte
      have hmid := splitCost_middle_edge_at (n := n) (ts := ts) (caps := caps) (weight := weight)
        (crt := crt) hi hj
      have hflow := edgeFlowOn_splitCost_eq_getElem hv hlen hi hj
      dsimp only at hflow
      rw [hflow]
      set eIdx := ps.length + essOffset ps ess i + j
      have he_lt : eIdx < I.m := hmid.left
      have hval_e : vals[eIdx]'(hlen.symm ▸ he_lt) = f ⟨eIdx, he_lt⟩ := by
        simp only [hvals, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [hval_e]
      have hup_r : (f ⟨eIdx, he_lt⟩ : ℝ) ≤ ((I.edges[eIdx]'he_lt).upper : ℝ) := by
        obtain ⟨⟨_, hcaps⟩, _⟩ := hmin
        exact (hcaps ⟨eIdx, he_lt⟩).right
      have hup_z : f ⟨eIdx, he_lt⟩ ≤ (I.edges[eIdx]'he_lt).upper := by exact_mod_cast hup_r
      have hup_eq : (I.edges[eIdx]'he_lt).upper = (weight ps[i] : ℤ) := by
        rw [hmid.right he_lt]; rfl
      have hle_w : (f ⟨eIdx, he_lt⟩).toNat ≤ weight ps[i] := by omega
      exact hle_w.trans (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi)))
    · have hzero := edgeFlowOn_splitCost_eq_zero (n := n) (ps := ps) (ts := ts) (caps := caps)
        (weight := weight) (crt := crt) (ess := ess) (vals := vals) hvlt (hv.ts_lt t ht) hmem
      rw [hzero]; exact Nat.zero_le _

/-! ## `SplitCostRoutine`: full held-graph Proposition 3.6 routine -/

namespace SplitCostRoutine

/-- Total register count of `SplitCostRoutine F`: 19 caller registers plus shared callee bank. -/
@[expose] def numRegs (F : FlowOracle) : ℕ :=
  19 + max 32 (max (ComputeEssCSR.numRegs F) (SplitCostFromEss.numRegs F))

/-- Input: vertex count `n` (preserved). -/
abbrev nReg (F : FlowOracle) : Fin (numRegs F) := ⟨0, by unfold numRegs; omega⟩
/-- Input: terminal count `k` (preserved). -/
abbrev kReg (F : FlowOracle) : Fin (numRegs F) := ⟨1, by unfold numRegs; omega⟩
/-- Input: input limb width `ℓ` (preserved). -/
abbrev ell (F : FlowOracle) : Fin (numRegs F) := ⟨2, by unfold numRegs; omega⟩
/-- Input: `HoldsGraph` base address `g` (preserved). -/
abbrev gAddr (F : FlowOracle) : Fin (numRegs F) := ⟨3, by unfold numRegs; omega⟩
/-- Input: terminal list base address `tsAddr` (preserved). -/
abbrev tsAddr (F : FlowOracle) : Fin (numRegs F) := ⟨4, by unfold numRegs; omega⟩
/-- Input: capacity pointer array base `capPtr` (preserved). -/
abbrev capPtr (F : FlowOracle) : Fin (numRegs F) := ⟨5, by unfold numRegs; omega⟩
/-- Input: weight pointer array base `wtPtr` (preserved). -/
abbrev wtPtr (F : FlowOracle) : Fin (numRegs F) := ⟨6, by unfold numRegs; omega⟩
/-- Input: multiword cost pointer table base `costPtr` (preserved). -/
abbrev costPtr (F : FlowOracle) : Fin (numRegs F) := ⟨7, by unfold numRegs; omega⟩
/-- Input/output: memory frontier `fr`. -/
abbrev fr (F : FlowOracle) : Fin (numRegs F) := ⟨8, by unfold numRegs; omega⟩
/-- Output: base address of length-prefixed `decodedSplitCostOutput`. -/
abbrev outAddr (F : FlowOracle) : Fin (numRegs F) := ⟨9, by unfold numRegs; omega⟩
/-- Intermediate: non-terminal list base `psAddr`. -/
abbrev psAddr (F : FlowOracle) : Fin (numRegs F) := ⟨10, by unfold numRegs; omega⟩
/-- Intermediate: non-terminal count `psLen`. -/
abbrev psLen (F : FlowOracle) : Fin (numRegs F) := ⟨11, by unfold numRegs; omega⟩
/-- Intermediate: CSR offset array base `essOff`. -/
abbrev essOff (F : FlowOracle) : Fin (numRegs F) := ⟨12, by unfold numRegs; omega⟩
/-- Intermediate: CSR target array base `essTgt`. -/
abbrev essTgt (F : FlowOracle) : Fin (numRegs F) := ⟨13, by unfold numRegs; omega⟩
/-- Intermediate: feasibility flag (`0` or `1`). -/
abbrev feasible (F : FlowOracle) : Fin (numRegs F) := ⟨14, by unfold numRegs; omega⟩
/-- Intermediate: flow instance limb width `I.limbWidth`. -/
abbrev ellOut (F : FlowOracle) : Fin (numRegs F) := ⟨15, by unfold numRegs; omega⟩
/-- Intermediate: positivity matrix base `posAddr`. -/
abbrev posAddr (F : FlowOracle) : Fin (numRegs F) := ⟨16, by unfold numRegs; omega⟩
/-- Intermediate: flow-pointer matrix base `ptrAddr`. -/
abbrev ptrAddr (F : FlowOracle) : Fin (numRegs F) := ⟨17, by unfold numRegs; omega⟩
/-- Scratch register for computing `isTermAddr g k = g + 3 + k`. -/
abbrev tmp (F : FlowOracle) : Fin (numRegs F) := ⟨18, by unfold numRegs; omega⟩

/-- Shared callee bank embedding into registers `19 .. numRegs F - 1`. -/
@[expose] def bank (F : FlowOracle) {m : ℕ}
    (hm : m ≤ max 32 (max (ComputeEssCSR.numRegs F) (SplitCostFromEss.numRegs F))) :
    Fin m → Fin (numRegs F) := fun r => ⟨19 + r.1, by unfold numRegs; omega⟩

private theorem bank_injective (F : FlowOracle) {m : ℕ}
    (hm : m ≤ max 32 (max (ComputeEssCSR.numRegs F) (SplitCostFromEss.numRegs F))) :
    Function.Injective (bank F hm) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [bank] at this; omega)

private theorem bank_ne_caller (F : FlowOracle) {m : ℕ}
    (hm : m ≤ max 32 (max (ComputeEssCSR.numRegs F) (SplitCostFromEss.numRegs F)))
    {r : Fin (numRegs F)} (hr : r.1 < 19) (q : Fin m) : bank F hm q ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [bank] at this; omega

private theorem set_regs_ne_bank {F : FlowOracle} {m : ℕ}
    {hm : m ≤ max 32 (max (ComputeEssCSR.numRegs F) (SplitCostFromEss.numRegs F))}
    {s : Data (numRegs F)} {i j : ℕ} {hi : i < m} {hj : j < m} {v : ℕ} (hne : i ≠ j) :
    (s.set (bank F hm ⟨i, hi⟩) v).regs (bank F hm ⟨j, hj⟩) = s.regs (bank F hm ⟨j, hj⟩) := by
  rw [Data.set_regs, Function.update_of_ne]
  intro h
  exact hne (congrArg Fin.val (bank_injective F hm h)).symm

/-! ### Phase definitions -/

/-- Compute `isTermAddr g k = g + 3 + k` and load `CollectNonterms`'s inputs. -/
@[expose] def phase1In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 9) (by omega)
  let rN := nReg F; let rK := kReg F; let rG := gAddr F; let rFr := fr F; let rT := tmp F
  let bN := b CollectNonterms.nReg; let bIt := b CollectNonterms.isTermPtr
  let bFr := b CollectNonterms.fr
  ram[ rT ← #3; rT ← rG + rT; rT ← rT + rK; bN ← rN; bIt ← rT; bFr ← rFr ]

/-- Copy `psAddr`, `psLen`, and `fr` out of `CollectNonterms`'s callee bank. -/
@[expose] def phase1Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 9) (by omega)
  let rPa := psAddr F; let rPl := psLen F; let rFr := fr F
  let bPa := b CollectNonterms.psAddr; let bPl := b CollectNonterms.psLen
  let bFr := b CollectNonterms.fr
  ram[ rPa ← bPa; rPl ← bPl; rFr ← bFr ]

/-- Phase 1: collect non-terminals `ps = splitCostInputNonterminals x`. -/
@[expose] def phase1 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase1In F⟫;
  ⟪CollectNonterms.program.rename (bank F (m := 9) (by omega))⟫;
  ⟪phase1Out F⟫ ]

/-- Copy inputs into `ComputeEssCSR F`'s callee bank. -/
@[expose] def phase2In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := ComputeEssCSR.numRegs F)
    (le_trans (le_max_left _ _) (le_max_right 32 _))
  let rG := gAddr F; let rPl := psLen F; let rPa := psAddr F; let rFr := fr F
  let bG := b (ComputeEssCSR.gAddr F); let bPl := b (ComputeEssCSR.psLen F)
  let bPa := b (ComputeEssCSR.psAddr F); let bFr := b (ComputeEssCSR.fr F)
  ram[ bG ← rG; bPl ← rPl; bPa ← rPa; bFr ← rFr ]

/-- Copy `essOff`, `essTgt`, and `fr` out of `ComputeEssCSR F`'s callee bank. -/
@[expose] def phase2Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := ComputeEssCSR.numRegs F)
    (le_trans (le_max_left _ _) (le_max_right 32 _))
  let rEo := essOff F; let rEt := essTgt F; let rFr := fr F
  let bEo := b (ComputeEssCSR.essOff F); let bEt := b (ComputeEssCSR.essTgt F)
  let bFr := b (ComputeEssCSR.fr F)
  ram[ rEo ← bEo; rEt ← bEt; rFr ← bFr ]

/-- Phase 2: compute essential terminals for every `v ∈ ps` in CSR form. -/
@[expose] def phase2 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase2In F⟫;
  ⟪(ComputeEssCSR.program F).rename
    (bank F (m := ComputeEssCSR.numRegs F) (le_trans (le_max_left _ _) (le_max_right 32 _)))⟫;
  ⟪phase2Out F⟫ ]

/-- Copy inputs into `SplitCostFromEss F`'s callee bank. -/
@[expose] def phase3In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := SplitCostFromEss.numRegs F)
    (le_trans (le_max_right _ _) (le_max_right 32 _))
  let rN := nReg F; let rK := kReg F; let rEll := ell F; let rPl := psLen F
  let rPa := psAddr F; let rTs := tsAddr F; let rEo := essOff F; let rEt := essTgt F
  let rCp := capPtr F; let rWp := wtPtr F; let rCsp := costPtr F; let rFr := fr F
  let bN := b (SplitCostFromEss.nReg F); let bK := b (SplitCostFromEss.kReg F)
  let bEll := b (SplitCostFromEss.ell F); let bPl := b (SplitCostFromEss.psLen F)
  let bPa := b (SplitCostFromEss.psAddr F); let bTs := b (SplitCostFromEss.tsAddr F)
  let bEo := b (SplitCostFromEss.essOff F); let bEt := b (SplitCostFromEss.essTgt F)
  let bCp := b (SplitCostFromEss.capPtr F); let bWp := b (SplitCostFromEss.wtPtr F)
  let bCsp := b (SplitCostFromEss.costPtr F); let bFr := b (SplitCostFromEss.fr F)
  ram[ bN ← rN; bK ← rK; bEll ← rEll; bPl ← rPl; bPa ← rPa; bTs ← rTs;
       bEo ← rEo; bEt ← rEt; bCp ← rCp; bWp ← rWp; bCsp ← rCsp; bFr ← rFr ]

/-- Copy `feasible`, `ellOut`, `posAddr`, `ptrAddr`, and `fr` out of `SplitCostFromEss F`. -/
@[expose] def phase3Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := SplitCostFromEss.numRegs F)
    (le_trans (le_max_right _ _) (le_max_right 32 _))
  let rFeas := feasible F; let rEo := ellOut F; let rPos := posAddr F
  let rPtr := ptrAddr F; let rFr := fr F
  let bFeas := b (SplitCostFromEss.feasible F); let bEo := b (SplitCostFromEss.ellOut F)
  let bPos := b (SplitCostFromEss.posAddr F); let bPtr := b (SplitCostFromEss.ptrAddr F)
  let bFr := b (SplitCostFromEss.fr F)
  ram[ rFeas ← bFeas; rEo ← bEo; rPos ← bPos; rPtr ← bPtr; rFr ← bFr ]

/-- Phase 3: solve the bipartite minimum-cost split-assignment flow instance. -/
@[expose] def phase3 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase3In F⟫;
  ⟪(SplitCostFromEss.program F).rename
    (bank F (m := SplitCostFromEss.numRegs F) (le_trans (le_max_right _ _) (le_max_right 32 _)))⟫;
  ⟪phase3Out F⟫ ]

/-- Copy inputs into `WriteSplitCostOutput`'s callee bank. -/
@[expose] def phase4In (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 32) (le_max_left 32 _)
  let rN := nReg F; let rK := kReg F; let rEo := ellOut F; let rEll := ell F
  let rFeas := feasible F; let rPtr := ptrAddr F; let rFr := fr F
  let bN := b WriteSplitCostOutput.nReg; let bK := b WriteSplitCostOutput.kReg
  let bIn := b WriteSplitCostOutput.ellIn; let bOut := b WriteSplitCostOutput.ellOut
  let bFeas := b WriteSplitCostOutput.feasible; let bPtr := b WriteSplitCostOutput.ptrAddr
  let bFr := b WriteSplitCostOutput.fr
  ram[ bN ← rN; bK ← rK; bIn ← rEo; bOut ← rEll; bFeas ← rFeas; bPtr ← rPtr; bFr ← rFr ]

/-- Copy `outAddr` and `fr` out of `WriteSplitCostOutput`'s callee bank. -/
@[expose] def phase4Out (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 32) (le_max_left 32 _)
  let rOut := outAddr F; let rFr := fr F
  let bOut := b WriteSplitCostOutput.outAddr; let bFr := b WriteSplitCostOutput.fr
  ram[ rOut ← bOut; rFr ← bFr ]

/-- Phase 4: format the final Proposition 3.6 answer `[0]` or `1 :: α` in base `2 ^ x.limbWidth`. -/
@[expose] def phase4 (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase4In F⟫;
  ⟪WriteSplitCostOutput.program.rename (bank F (m := 32) (le_max_left 32 _))⟫;
  ⟪phase4Out F⟫ ]

/-- Complete held-graph Proposition 3.6 routine. -/
@[expose] def program (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪phase1 F⟫;
  ⟪phase2 F⟫;
  ⟪phase3 F⟫;
  ⟪phase4 F⟫ ]

/-- `SplitCostRoutine.program F` contains no `rand` instruction. -/
theorem isRandFree (F : FlowOracle) : (program F).IsRandFree := by
  unfold program phase1 phase1In phase1Out phase2 phase2In phase2Out
    phase3 phase3In phase3Out phase4 phase4In phase4Out
  simp only [Code.IsRandFree, true_and, and_true]
  exact ⟨RAM.isRandFree_rename _ CollectNonterms.isRandFree,
    RAM.isRandFree_rename _ (ComputeEssCSR.isRandFree F),
    RAM.isRandFree_rename _ (SplitCostFromEss.isRandFree F),
    RAM.isRandFree_rename _ WriteSplitCostOutput.isRandFree⟩

/-- Total non-terminal weight `W` of a `SplitCostInput`. -/
@[expose] def totalWeight (x : SplitCostInput) : ℕ :=
  ((splitCostInputNonterminals x).map fun v => x.weights.getD v 0).sum

/-- Total frontier growth bound of `SplitCostRoutine F` on `x` for essential lists `ess`. -/
@[expose] def memBound (F : FlowOracle) (x : SplitCostInput) (ess : ℕ → List ℕ) : ℕ :=
  x.n + ComputeEssCSR.memBound F x.adj x.terminals (splitCostInputNonterminals x) +
    SplitCostFromEss.memBound F x.n x.terminals.length x.limbWidth (splitCostInputNonterminals x)
      (splitCostInputInstance x ess) (totalWeight x) +
    (2 + (x.n * x.terminals.length) * (2 + numDigits x.limbWidth (totalWeight x)))

/-- Non-flow-call instruction overhead of `SplitCostRoutine F` on `x` for essential lists `ess`. -/
@[expose] def overheadTime (x : SplitCostInput) (ess : ℕ → List ℕ) : ℕ :=
  let ps := splitCostInputNonterminals x
  let I := splitCostInputInstance x ess
  let W := totalWeight x
  (10 * x.n + 17) +
    ((essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length + 22) * ps.length +
      9 * (ps.length * x.terminals.length) + 30) +
    (SplitCostFromEss.overheadTime x.n x.terminals.length x.limbWidth ps I W + 17) +
    ((17 * numDigits I.limbWidth W + 8 * numDigits x.limbWidth W + 28) *
      (x.n * x.terminals.length) + 27)

/-- Postcondition of `SplitCostRoutine.program F` on a held valid `SplitCostInput`. -/
structure Spec (F : FlowOracle) (x : SplitCostInput) (s₀ y : Data (numRegs F))
    (ess : ℕ → List ℕ) : Prop where
  /-- Every non-terminal's computed essential list has no duplicates. -/
  ess_nodup : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup
  /-- Every computed essential terminal belongs to `x.terminals`. -/
  ess_subset : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals
  /-- Computed essential lists characterize `IsEssential` on `x.weighted.graph`. -/
  ess_mem_iff : ∀ v t : Fin x.n, (v : ℕ) ∉ x.terminals →
    ((t : ℕ) ∈ ess v.1 ↔ IsEssential x.weighted.graph x.weighted.terminalSet t v)
  /-- Output list equals `decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))`
  with frontier and frame guarantees. -/
  output : SplitCostOutputPost F x ess s₀.mem y.mem (s₀.regs (fr F)) (y.regs (fr F))
    (y.regs (outAddr F))
  /-- Frontier growth stays within `memBound F x ess`. -/
  fr_le : y.regs (fr F) ≤ s₀.regs (fr F) + memBound F x ess

/-! ### Phase verification helpers -/

/-- Bundled static inputs of `SplitCostRoutine` held in memory below `f₀`. -/
private structure Inputs (x : SplitCostInput) (g tAddr cPtr wPtr csPtr f₀ : ℕ)
    (m₀ : ℕ → ℕ) : Prop where
  valid : x.IsValid
  graph : HoldsGraph m₀ g x.adj x.terminals
  graph_le : g + graphSize x.n x.terminals.length (edgeCount x.adj) ≤ f₀
  ts_holds : Block.HoldsList tAddr x.terminals m₀
  ts_le : tAddr + x.terminals.length ≤ f₀
  caps_ptrs : HoldsCapPtrs m₀ cPtr x.limbWidth f₀ x.capacities
  wt_ptrs : HoldsWtPtrs m₀ wPtr x.n x.limbWidth f₀ (splitCostInputNonterminals x)
    (fun v => x.weights.getD v 0)
  costs_ptrs : ∀ ess : ℕ → List ℕ,
    HoldsMultiCosts m₀ csPtr x.n x.terminals.length x.limbWidth f₀
      (splitCostInputNonterminals x) x.terminals ess
      (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0)
  zero_above : ZeroAbove m₀ f₀

/-- Predicate stating caller input registers `0..7` hold the static inputs. -/
private structure InputRegs (F : FlowOracle) (x : SplitCostInput)
    (g tAddr cPtr wPtr csPtr : ℕ) (s : Data (numRegs F)) : Prop where
  n_eq : s.regs (nReg F) = x.n
  k_eq : s.regs (kReg F) = x.terminals.length
  ell_eq : s.regs (ell F) = x.limbWidth
  g_eq : s.regs (gAddr F) = g
  ts_eq : s.regs (tsAddr F) = tAddr
  cap_eq : s.regs (capPtr F) = cPtr
  wt_eq : s.regs (wtPtr F) = wPtr
  cost_eq : s.regs (costPtr F) = csPtr

private theorem InputRegs.of_eq {F : FlowOracle} {x : SplitCostInput}
    {g tAddr cPtr wPtr csPtr : ℕ} {s s' : Data (numRegs F)}
    (h : InputRegs F x g tAddr cPtr wPtr csPtr s)
    (heq : ∀ r : Fin (numRegs F), r.1 < 8 → s'.regs r = s.regs r) :
    InputRegs F x g tAddr cPtr wPtr csPtr s' where
  n_eq := (heq _ (fin_lt_of_val (by decide))).trans h.n_eq
  k_eq := (heq _ (fin_lt_of_val (by decide))).trans h.k_eq
  ell_eq := (heq _ (fin_lt_of_val (by decide))).trans h.ell_eq
  g_eq := (heq _ (fin_lt_of_val (by decide))).trans h.g_eq
  ts_eq := (heq _ (fin_lt_of_val (by decide))).trans h.ts_eq
  cap_eq := (heq _ (fin_lt_of_val (by decide))).trans h.cap_eq
  wt_eq := (heq _ (fin_lt_of_val (by decide))).trans h.wt_eq
  cost_eq := (heq _ (fin_lt_of_val (by decide))).trans h.cost_eq

/-- Helper: copy `CollectNonterms` outputs out of the callee bank in phase 1. -/
private theorem exec_phase1Out (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ : ℕ}
    {x : SplitCostInput} {s₀ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₀) (ht1_mem : t₁.mem = s₀.mem)
    (ht1_n : t₁.regs (bank F (m := 9) (by omega) CollectNonterms.nReg) = x.n)
    (ht1_fr : t₁.regs (bank F (m := 9) (by omega) CollectNonterms.fr) = f₀)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 18 → t₂.regs r = s₀.regs r)
    (ht2_spec : CollectNonterms.Spec (t₁.comap (bank F (m := 9) (by omega)))
      (t₂.comap (bank F (m := 9) (by omega))) x.terminals) :
    ∃ s₁, ExecWithin w (phase1Out F) t₂ s₁ 3 ∧
      InputRegs F x g tAddr cPtr wPtr csPtr s₁ ∧
      s₁.regs (psAddr F) = f₀ ∧ s₁.regs (psLen F) = (splitCostInputNonterminals x).length ∧
      s₁.regs (fr F) = f₀ + (splitCostInputNonterminals x).length ∧
      Block.HoldsList f₀ (splitCostInputNonterminals x) s₁.mem ∧
      MemUnchangedOutside s₀.mem s₁.mem f₀ (s₁.regs (fr F)) := by
  have ht2_pa : t₂.regs (bank F (m := 9) (by omega) CollectNonterms.psAddr) = f₀ := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.psAddr_eq
  have ht2_pl : t₂.regs (bank F (m := 9) (by omega) CollectNonterms.psLen) =
      (splitCostInputNonterminals x).length := by
    simpa only [Data.comap_regs, ht1_n, splitCostInputNonterminals] using ht2_spec.psLen_eq
  have ht2_fr : t₂.regs (bank F (m := 9) (by omega) CollectNonterms.fr) =
      f₀ + (splitCostInputNonterminals x).length := by
    simpa only [Data.comap_regs, ht1_fr, ht1_n, splitCostInputNonterminals] using ht2_spec.fr_eq
  refine WP.exists_execWithin ?_
  unfold phase1Out
  wram_exec [ht2_pa, ht2_pl, ht2_fr]
  refine ⟨hregs.of_eq fun r hr => ?_, by wram_simp, by wram_simp, by wram_simp,
    by simpa only [Data.set_mem, Data.comap_mem, Data.comap_regs, ht1_fr, ht1_n,
         splitCostInputNonterminals] using ht2_spec.holds,
    by wram_simp; simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr, ht1_n,
         splitCostInputNonterminals] using ht2_spec.frame⟩
  have h1 : r ≠ psAddr F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ psLen F := fin_ne_mk_of_lt (by omega)
  have h3 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, h3, hlow2 r (by omega)]

/-- Phase 1 spec: collects `ps = splitCostInputNonterminals x` at `f₀`. -/
private theorem exec_phase1 (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ : ℕ}
    {x : SplitCostInput} {s₀ : Data (numRegs F)}
    (inp : Inputs x g tAddr cPtr wPtr csPtr f₀ s₀.mem)
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₀)
    (hfr : s₀.regs (fr F) = f₀) (hfit : Fits w (f₀ + x.n)) (hfit3 : Fits w 3) :
    ∃ s₁, ExecWithin w (phase1 F) s₀ s₁ (10 * x.n + 17) ∧
      InputRegs F x g tAddr cPtr wPtr csPtr s₁ ∧
      s₁.regs (psAddr F) = f₀ ∧ s₁.regs (psLen F) = (splitCostInputNonterminals x).length ∧
      s₁.regs (fr F) = f₀ + (splitCostInputNonterminals x).length ∧
      Block.HoldsList f₀ (splitCostInputNonterminals x) s₁.mem ∧
      MemUnchangedOutside s₀.mem s₁.mem f₀ (s₁.regs (fr F)) := by
  let b := bank F (m := 9) (by omega)
  have hg_it : g + 3 + x.terminals.length + x.n ≤ f₀ := by
    have := inp.graph_le; unfold graphSize at this; omega
  have hf_g3 : Fits w (g + 3) := hfit.of_le (by omega)
  have hf_it : Fits w (g + 3 + x.terminals.length) := hfit.of_le (by omega)
  have hp1 : ∃ t₁, ExecWithin w (phase1In F) s₀ t₁ 6 ∧ t₁.mem = s₀.mem ∧
      t₁.regs (b CollectNonterms.nReg) = x.n ∧
      t₁.regs (b CollectNonterms.isTermPtr) = isTermAddr g x.terminals.length ∧
      t₁.regs (b CollectNonterms.fr) = f₀ ∧
      (∀ r : Fin (numRegs F), r.1 < 18 → t₁.regs r = s₀.regs r) := by
    refine WP.exists_execWithin ?_
    unfold phase1In isTermAddr
    wram_exec [hregs.n_eq, hregs.k_eq, hregs.g_eq, hfr, hfit3, hf_g3, hf_it]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
    have h1 : r ≠ tmp F := fin_ne_mk_of_lt (by omega)
    wram_simp [h1, bank_ne_caller F _ (by omega : r.1 < 19)]
  obtain ⟨t₁, ht1, ht1_mem, ht1_n, ht1_it, ht1_fr, ht1_low⟩ := hp1
  have hcn := CollectNonterms.exec (w := w) (ts := x.terminals) (t₁.comap b)
    (fun v hv => by
      rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_it]
      exact inp.graph.isTerm v (by rw [Data.comap_regs, ht1_n] at hv; exact hv))
    (by rw [Data.comap_regs, Data.comap_regs, Data.comap_regs, ht1_it, ht1_n, ht1_fr]
        unfold isTermAddr; omega)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_fr, ht1_n]; exact hfit)
    (hfit3.of_le (by decide))
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hcn
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 18 → t₂.regs r = s₀.regs r := fun r hr =>
    (ht2_frame r (bank_ne_caller F _ (by omega))).trans (ht1_low r hr)
  obtain ⟨s₁, ht3, h1, h2, h3, h4, h5, h6⟩ :=
    exec_phase1Out F hregs ht1_mem ht1_n ht1_fr hlow2 ht2_spec
  have ht2' : ExecWithin w (CollectNonterms.program.rename b) t₁ t₂ (10 * x.n + 8) := by
    simpa only [Data.comap_regs, ht1_n] using ht2
  exact ⟨s₁, (ht1.seq (ht2'.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6⟩

/-- Helper: copy inputs into `ComputeEssCSR F`'s callee bank in phase 2. -/
private theorem exec_phase2In (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ f₁ : ℕ}
    {x : SplitCostInput} {s₁ : Data (numRegs F)}
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₁)
    (hpa : s₁.regs (psAddr F) = f₀)
    (hpl : s₁.regs (psLen F) = (splitCostInputNonterminals x).length)
    (hfr1 : s₁.regs (fr F) = f₁) :
    let b := bank F (m := ComputeEssCSR.numRegs F)
      (le_trans (le_max_left _ _) (le_max_right 32 _))
    ∃ t₁, ExecWithin w (phase2In F) s₁ t₁ 4 ∧ t₁.mem = s₁.mem ∧
      t₁.regs (b (ComputeEssCSR.gAddr F)) = g ∧
      t₁.regs (b (ComputeEssCSR.psLen F)) = (splitCostInputNonterminals x).length ∧
      t₁.regs (b (ComputeEssCSR.psAddr F)) = f₀ ∧ t₁.regs (b (ComputeEssCSR.fr F)) = f₁ ∧
      (∀ r : Fin (numRegs F), r.1 < 19 → t₁.regs r = s₁.regs r) := by
  let b := bank F (m := ComputeEssCSR.numRegs F)
    (le_trans (le_max_left _ _) (le_max_right 32 _))
  refine WP.exists_execWithin ?_
  unfold phase2In
  wram_exec [hregs.g_eq, hpl, hpa, hfr1]
  refine ⟨rfl, ?_, ?_, ?_, by wram_simp, fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩ <;>
    · repeat (first | rw [set_regs_ne_bank (by decide)]
                    | rw [Data.set_regs, Function.update_self])

/-- Helper: copy `ComputeEssCSR F` outputs out of the callee bank in phase 2. -/
private theorem exec_phase2Out (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ f₁ : ℕ}
    {x : SplitCostInput} {ess : ℕ → List ℕ} {s₁ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₁)
    (hpa : s₁.regs (psAddr F) = f₀)
    (hpl : s₁.regs (psLen F) = (splitCostInputNonterminals x).length)
    (ht1_mem : t₁.mem = s₁.mem)
    (ht1_pa : t₁.regs (bank F (m := ComputeEssCSR.numRegs F)
      (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.psAddr F)) = f₀)
    (ht1_fr : t₁.regs (bank F (m := ComputeEssCSR.numRegs F)
      (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.fr F)) = f₁)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 19 → t₂.regs r = s₁.regs r)
    (ht2_spec : ComputeEssCSR.Spec F
      (t₁.comap (bank F (m := ComputeEssCSR.numRegs F)
        (le_trans (le_max_left _ _) (le_max_right 32 _))))
      (t₂.comap (bank F (m := ComputeEssCSR.numRegs F)
        (le_trans (le_max_left _ _) (le_max_right 32 _))))
      x.adj x.terminals (splitCostInputNonterminals x) ess) :
    let ps := splitCostInputNonterminals x
    ∃ s₂, ExecWithin w (phase2Out F) t₂ s₂ 3 ∧
      InputRegs F x g tAddr cPtr wPtr csPtr s₂ ∧
      s₂.regs (psAddr F) = f₀ ∧ s₂.regs (psLen F) = ps.length ∧
      f₁ ≤ s₂.regs (fr F) ∧ s₂.regs (fr F) ≤ f₁ + ComputeEssCSR.memBound F x.adj x.terminals ps ∧
      s₂.regs (essOff F) + (ps.length + 1) ≤ s₂.regs (fr F) ∧
      s₂.regs (essTgt F) + essTotal ps ess ≤ s₂.regs (fr F) ∧
      HoldsEssCSR s₂.mem f₀ (s₂.regs (essOff F)) (s₂.regs (essTgt F)) ps ess ∧
      MemUnchangedOutside s₁.mem s₂.mem f₁ (s₂.regs (fr F)) ∧
      ZeroAbove s₂.mem (s₂.regs (fr F)) := by
  have hfr2_ge : f₁ ≤ t₂.regs (bank F (m := ComputeEssCSR.numRegs F)
      (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.fr F)) := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_ge
  have hfr2_le : t₂.regs (bank F (m := ComputeEssCSR.numRegs F)
      (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.fr F)) ≤
      f₁ + ComputeEssCSR.memBound F x.adj x.terminals (splitCostInputNonterminals x) := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_le
  have hfrm12 : MemUnchangedOutside s₁.mem t₂.mem f₁ (t₂.regs (bank F (m := ComputeEssCSR.numRegs F)
      (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.fr F))) := by
    simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using ht2_spec.frame
  have hcsr2 : HoldsEssCSR t₂.mem f₀
      (t₂.regs (bank F (m := ComputeEssCSR.numRegs F)
        (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.essOff F)))
      (t₂.regs (bank F (m := ComputeEssCSR.numRegs F)
        (le_trans (le_max_left _ _) (le_max_right 32 _)) (ComputeEssCSR.essTgt F)))
      (splitCostInputNonterminals x) ess := by
    simpa only [Data.comap_mem, Data.comap_regs, ht1_pa] using ht2_spec.holds
  refine WP.exists_execWithin ?_
  unfold phase2Out
  wram_exec
  refine ⟨hregs.of_eq fun r hr => ?_,
    by wram_simp [hlow2 (psAddr F) (fin_lt_of_val (by decide)), hpa],
    by wram_simp [hlow2 (psLen F) (fin_lt_of_val (by decide)), hpl],
    by wram_simp [hfr2_ge], by wram_simp [hfr2_le],
    by wram_simp; exact ht2_spec.essOff_le, by wram_simp; exact ht2_spec.essTgt_le,
    by wram_simp; exact hcsr2, by wram_simp [hfrm12],
    by wram_simp; exact ht2_spec.zero_above⟩
  have h1 : r ≠ essOff F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ essTgt F := fin_ne_mk_of_lt (by omega)
  have h3 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, h3, hlow2 r (by omega)]

/-- Phase 2 spec: computes essential terminals for all `v ∈ ps` via `ComputeEssCSR F`. -/
private theorem exec_phase2 (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ f₁ : ℕ}
    {x : SplitCostInput} {m₀ : ℕ → ℕ} {s₁ : Data (numRegs F)}
    (inp : Inputs x g tAddr cPtr wPtr csPtr f₀ m₀)
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₁)
    (hpa : s₁.regs (psAddr F) = f₀)
    (hpl : s₁.regs (psLen F) = (splitCostInputNonterminals x).length)
    (hfr1 : s₁.regs (fr F) = f₁) (hf1_eq : f₁ = f₀ + (splitCostInputNonterminals x).length)
    (hps : Block.HoldsList f₀ (splitCostInputNonterminals x) s₁.mem)
    (hfrm1 : MemUnchangedOutside m₀ s₁.mem f₀ f₁)
    (hfit : Fits w (f₁ + ComputeEssCSR.memBound F x.adj x.terminals (splitCostInputNonterminals x)))
    (hfit_bits : ∀ v ∈ splitCostInputNonterminals x,
      Fits w (essentialFlowInstance x.adj x.terminals v).bitLength) :
    let ps := splitCostInputNonterminals x
    ∃ s₂ T, ∃ ess : ℕ → List ℕ, ExecWithin w (phase2 F) s₁ s₂ T ∧
      InputRegs F x g tAddr cPtr wPtr csPtr s₂ ∧
      s₂.regs (psAddr F) = f₀ ∧ s₂.regs (psLen F) = ps.length ∧
      f₁ ≤ s₂.regs (fr F) ∧
      s₂.regs (fr F) ≤ f₁ + ComputeEssCSR.memBound F x.adj x.terminals ps ∧
      s₂.regs (essOff F) + (ps.length + 1) ≤ s₂.regs (fr F) ∧
      s₂.regs (essTgt F) + essTotal ps ess ≤ s₂.regs (fr F) ∧
      HoldsEssCSR s₂.mem f₀ (s₂.regs (essOff F)) (s₂.regs (essTgt F)) ps ess ∧
      (∀ v ∈ ps, (ess v).Nodup) ∧ (∀ v ∈ ps, ∀ t ∈ ess v, t ∈ x.terminals) ∧
      (∀ v t : Fin x.n, (v : ℕ) ∉ x.terminals →
        ((t : ℕ) ∈ ess v.1 ↔ IsEssential x.weighted.graph x.weighted.terminalSet t v)) ∧
      MemUnchangedOutside s₁.mem s₂.mem f₁ (s₂.regs (fr F)) ∧
      ZeroAbove s₂.mem (s₂.regs (fr F)) ∧
      (T : ℝ) ≤ (ps.map (ComputeEssCSR.callTimeBound F x.adj x.terminals)).sum +
        ((essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length + 22) * ps.length +
          9 * (ps.length * x.terminals.length) + 30 : ℕ) := by
  dsimp only
  let ps := splitCostInputNonterminals x
  let b := bank F (m := ComputeEssCSR.numRegs F)
    (le_trans (le_max_left _ _) (le_max_right 32 _))
  obtain ⟨t₁, ht1, ht1_mem, ht1_g, ht1_pl, ht1_pa, ht1_fr, ht1_low⟩ :=
    exec_phase2In F hregs hpa hpl hfr1
  have hg1 : HoldsGraph t₁.mem g x.adj x.terminals := by
    rw [ht1_mem]; exact inp.graph.frame_below inp.graph_le fun a ha => hfrm1.eq_of_lt ha
  have hza1 : ZeroAbove t₁.mem f₁ := by
    rw [ht1_mem]; exact inp.zero_above.of_frontier_step hfrm1 (by omega)
  have hps_nd : ps.Nodup := List.nodup_range.filter _
  have hps_lt : ∀ v ∈ ps, v < x.adj.length :=
    fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).left
  have hps_nt : ∀ v ∈ ps, v ∉ x.terminals := fun _ hv =>
    decide_eq_true_iff.mp (List.mem_filter.mp hv).right
  obtain ⟨t₂₀, T₀, ess, ht2₀, ht2₀_spec, hT₀⟩ := ComputeEssCSR.exec F (w := w) (t₁.comap b)
    (RAM.IO.SplitCostInput.IsValid.graphValid inp.valid)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_g]; exact hg1)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_g, ht1_fr]
        have := inp.graph_le; dsimp only [SplitCostInput.n] at this; omega)
    (by rw [Data.comap_regs, ht1_pl])
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_pa]; exact hps)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_pa, ht1_fr]; dsimp only [ps]; omega)
    hps_nd hps_lt hps_nt (by rw [Data.comap_mem, Data.comap_regs, ht1_fr]; exact hza1)
    (by rw [Data.comap_regs, ht1_fr]; exact hfit) hfit_bits
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post
    (Q := fun d => ComputeEssCSR.Spec F (t₁.comap b) d x.adj x.terminals ps ess)
    (bank_injective F _) ⟨t₂₀, ht2₀, ht2₀_spec⟩
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 19 → t₂.regs r = s₁.regs r := fun r hr =>
    (ht2_frame r (bank_ne_caller F _ hr)).trans (ht1_low r hr)
  have hmem_iff : ∀ v t : Fin x.n, (v : ℕ) ∉ x.terminals →
      ((t : ℕ) ∈ ess v.1 ↔ IsEssential x.weighted.graph x.weighted.terminalSet t v) := fun v t hv =>
    ht2_spec.ess_mem_iff v (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, decide_eq_true hv⟩) t
  obtain ⟨s₂, ht3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exec_phase2Out F hregs hpa hpl ht1_mem ht1_pa ht1_fr hlow2 ht2_spec
  refine ⟨s₂, 4 + (T₀ + 3), ess, ht1.seq (ht2.seq ht3), h1, h2, h3, h4, h5, h6, h7, h8,
    ht2_spec.ess_nodup, ht2_spec.ess_subset, hmem_iff, h9, h10, ?_⟩
  push_cast at hT₀ ⊢; linarith

/-- Helper: transport `HoldsMultiCosts` across a memory frame preserving `[0, f₀)`. -/
private theorem holdsMultiCosts_frame_below {m₀ m : ℕ → ℕ} {csPtr n k ℓ f₀ f₂ : ℕ}
    {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ}
    (hcosts : HoldsMultiCosts m₀ csPtr n k ℓ f₀ ps ts ess crt)
    (hf0 : f₀ ≤ f₂) (hframe : MemUnchangedOutside m₀ m f₀ f₂) :
    HoldsMultiCosts m csPtr n k ℓ f₂ ps ts ess crt where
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

/-- Helper: copy inputs into `SplitCostFromEss F`'s callee bank in phase 3. -/
private theorem exec_phase3In (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ f₂ : ℕ}
    {x : SplitCostInput} {s₂ : Data (numRegs F)}
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₂)
    (hpa : s₂.regs (psAddr F) = f₀)
    (hpl : s₂.regs (psLen F) = (splitCostInputNonterminals x).length)
    (hfr2 : s₂.regs (fr F) = f₂) :
    let b := bank F (m := SplitCostFromEss.numRegs F)
      (le_trans (le_max_right _ _) (le_max_right 32 _))
    ∃ t₁, ExecWithin w (phase3In F) s₂ t₁ 12 ∧ t₁.mem = s₂.mem ∧
      t₁.regs (b (SplitCostFromEss.nReg F)) = x.n ∧
      t₁.regs (b (SplitCostFromEss.kReg F)) = x.terminals.length ∧
      t₁.regs (b (SplitCostFromEss.ell F)) = x.limbWidth ∧
      t₁.regs (b (SplitCostFromEss.psLen F)) = (splitCostInputNonterminals x).length ∧
      t₁.regs (b (SplitCostFromEss.psAddr F)) = f₀ ∧
      t₁.regs (b (SplitCostFromEss.tsAddr F)) = tAddr ∧
      t₁.regs (b (SplitCostFromEss.essOff F)) = s₂.regs (essOff F) ∧
      t₁.regs (b (SplitCostFromEss.essTgt F)) = s₂.regs (essTgt F) ∧
      t₁.regs (b (SplitCostFromEss.capPtr F)) = cPtr ∧
      t₁.regs (b (SplitCostFromEss.wtPtr F)) = wPtr ∧
      t₁.regs (b (SplitCostFromEss.costPtr F)) = csPtr ∧
      t₁.regs (b (SplitCostFromEss.fr F)) = f₂ ∧
      (∀ r : Fin (numRegs F), r.1 < 19 → t₁.regs r = s₂.regs r) := by
  let b := bank F (m := SplitCostFromEss.numRegs F)
    (le_trans (le_max_right _ _) (le_max_right 32 _))
  refine WP.exists_execWithin ?_
  unfold phase3In
  wram_exec [hregs.n_eq, hregs.k_eq, hregs.ell_eq, hpl, hpa, hregs.ts_eq, hregs.cap_eq,
    hregs.wt_eq, hregs.cost_eq, hfr2]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp,
    fun r hr => by wram_simp [bank_ne_caller F _ hr]⟩ <;>
    · repeat (first | rw [set_regs_ne_bank (by decide)]
                    | rw [Data.set_regs, Function.update_self])

/-- Helper: copy `SplitCostFromEss F` outputs out of the callee bank in phase 3. -/
private theorem exec_phase3Out (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₂ : ℕ}
    {x : SplitCostInput} {ess : ℕ → List ℕ} {s₂ t₁ t₂ : Data (numRegs F)}
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₂) (ht1_mem : t₁.mem = s₂.mem)
    (ht1_fr : t₁.regs (bank F (m := SplitCostFromEss.numRegs F)
      (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.fr F)) = f₂)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 19 → t₂.regs r = s₂.regs r)
    (ht2_spec : SplitCostFromEss.Spec F
      (t₁.comap (bank F (m := SplitCostFromEss.numRegs F)
        (le_trans (le_max_right _ _) (le_max_right 32 _))))
      (t₂.comap (bank F (m := SplitCostFromEss.numRegs F)
        (le_trans (le_max_right _ _) (le_max_right 32 _))))
      x.n x.terminals.length x.limbWidth (splitCostInputNonterminals x)
      x.terminals x.capacities (fun v => x.weights.getD v 0)
      (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0) ess) :
    let ps := splitCostInputNonterminals x
    let I := splitCostInputInstance x ess
    ∃ s₃, ExecWithin w (phase3Out F) t₂ s₃ 5 ∧
      InputRegs F x g tAddr cPtr wPtr csPtr s₃ ∧
      f₂ ≤ s₃.regs (fr F) ∧
      s₃.regs (fr F) ≤ f₂ + SplitCostFromEss.memBound F x.n x.terminals.length x.limbWidth ps I
        (totalWeight x) ∧
      s₃.regs (ellOut F) = I.limbWidth ∧
      (0 < s₃.regs (feasible F) → s₃.regs (ptrAddr F) + x.n * x.terminals.length ≤ s₃.regs (fr F)) ∧
      ((s₃.regs (feasible F) = 0 ∧ decodeFlowAnswer I (F.answer I) = none) ∨
        (s₃.regs (feasible F) = 1 ∧ ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
          HoldsFlowPtrMatrix s₃.mem (s₃.regs (ptrAddr F)) x.n x.terminals.length I.limbWidth
            (s₃.regs (fr F)) x.terminals I.edges vals)) ∧
      MemUnchangedOutside s₂.mem s₃.mem f₂ (s₃.regs (fr F)) ∧
      ZeroAbove s₃.mem (s₃.regs (fr F)) := by
  let I := splitCostInputInstance x ess
  have hfr3_ge : f₂ ≤ t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
      (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.fr F)) := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.post.fr_le
  have hfr3_le : t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
      (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.fr F)) ≤
      f₂ + SplitCostFromEss.memBound F x.n x.terminals.length x.limbWidth
        (splitCostInputNonterminals x) I (totalWeight x) := by
    simpa only [Data.comap_regs, ht1_fr, I, totalWeight, splitCostInputInstance]
      using ht2_spec.fr_le
  have hfrm23 : MemUnchangedOutside s₂.mem t₂.mem f₂
      (t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
        (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.fr F))) := by
    simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using ht2_spec.frame
  have hres2 :
      (t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
          (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.feasible F)) = 0 ∧
        decodeFlowAnswer I (F.answer I) = none) ∨
      (t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
          (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.feasible F)) = 1 ∧
        ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
          HoldsFlowPtrMatrix t₂.mem (t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
            (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.ptrAddr F)))
            x.n x.terminals.length I.limbWidth (t₂.regs (bank F (m := SplitCostFromEss.numRegs F)
              (le_trans (le_max_right _ _) (le_max_right 32 _)) (SplitCostFromEss.fr F)))
            x.terminals I.edges vals) :=
    ht2_spec.post.result.elim Or.inl fun ⟨h1, _, vals, hdec, _, hptr⟩ =>
      Or.inr ⟨h1, vals, hdec, hptr⟩
  refine WP.exists_execWithin ?_
  unfold phase3Out
  wram_exec
  refine ⟨hregs.of_eq fun r hr => ?_, by wram_simp [hfr3_ge], by wram_simp; exact hfr3_le,
    by wram_simp; exact ht2_spec.ellOut_eq, by wram_simp; exact ht2_spec.ptrAddr_le,
    by wram_simp; exact hres2, by wram_simp [hfrm23], by wram_simp; exact ht2_spec.zero_above⟩
  have h1 : r ≠ feasible F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ ellOut F := fin_ne_mk_of_lt (by omega)
  have h3 : r ≠ posAddr F := fin_ne_mk_of_lt (by omega)
  have h4 : r ≠ ptrAddr F := fin_ne_mk_of_lt (by omega)
  have h5 : r ≠ fr F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, h3, h4, h5, hlow2 r (by omega)]

/-- Phase 3 spec: invokes `SplitCostFromEss F` on the computed CSR essential-terminal lists. -/
private theorem exec_phase3 (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₀ f₂ : ℕ}
    {x : SplitCostInput} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ} {s₂ : Data (numRegs F)}
    (inp : Inputs x g tAddr cPtr wPtr csPtr f₀ m₀)
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₂)
    (hpa : s₂.regs (psAddr F) = f₀)
    (hpl : s₂.regs (psLen F) = (splitCostInputNonterminals x).length)
    (hfr2 : s₂.regs (fr F) = f₂) (hps_le2 : f₀ + (splitCostInputNonterminals x).length ≤ f₂)
    (hfrm02 : MemUnchangedOutside m₀ s₂.mem f₀ f₂)
    (heo_le : s₂.regs (essOff F) + ((splitCostInputNonterminals x).length + 1) ≤ f₂)
    (het_le : s₂.regs (essTgt F) + essTotal (splitCostInputNonterminals x) ess ≤ f₂)
    (hcsr : HoldsEssCSR s₂.mem f₀ (s₂.regs (essOff F)) (s₂.regs (essTgt F))
      (splitCostInputNonterminals x) ess)
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hza2 : ZeroAbove s₂.mem f₂)
    (hf_pow : Fits w (2 ^ x.limbWidth))
    (hf_pow' : Fits w (2 ^ (splitCostInputInstance x ess).limbWidth))
    (hfit : Fits w (f₂ + SplitCostFromEss.memBound F x.n x.terminals.length x.limbWidth
      (splitCostInputNonterminals x) (splitCostInputInstance x ess) (totalWeight x))) :
    let ps := splitCostInputNonterminals x
    let I := splitCostInputInstance x ess
    ∃ s₃ T, ExecWithin w (phase3 F) s₂ s₃ T ∧
      InputRegs F x g tAddr cPtr wPtr csPtr s₃ ∧
      f₂ ≤ s₃.regs (fr F) ∧
      s₃.regs (fr F) ≤ f₂ + SplitCostFromEss.memBound F x.n x.terminals.length x.limbWidth ps I
        (totalWeight x) ∧
      s₃.regs (ellOut F) = I.limbWidth ∧
      (0 < s₃.regs (feasible F) → s₃.regs (ptrAddr F) + x.n * x.terminals.length ≤ s₃.regs (fr F)) ∧
      ((s₃.regs (feasible F) = 0 ∧ decodeFlowAnswer I (F.answer I) = none) ∨
        (s₃.regs (feasible F) = 1 ∧ ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
          HoldsFlowPtrMatrix s₃.mem (s₃.regs (ptrAddr F)) x.n x.terminals.length I.limbWidth
            (s₃.regs (fr F)) x.terminals I.edges vals)) ∧
      MemUnchangedOutside s₂.mem s₃.mem f₂ (s₃.regs (fr F)) ∧
      ZeroAbove s₃.mem (s₃.regs (fr F)) ∧
      (T : ℝ) ≤ (SplitCostFromEss.overheadTime x.n x.terminals.length x.limbWidth ps I
          (totalWeight x) + 17 : ℕ) +
        (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε I + I.encode.length + 1) := by
  dsimp only
  let ps := splitCostInputNonterminals x
  let I := splitCostInputInstance x ess
  let b := bank F (m := SplitCostFromEss.numRegs F)
    (le_trans (le_max_right _ _) (le_max_right 32 _))
  have hf0 : f₀ ≤ f₂ := by omega
  obtain ⟨t₁, ht1, ht1_mem, ht1_n, ht1_k, ht1_ell, ht1_pl, ht1_pa, ht1_ts, ht1_eo, ht1_et,
    ht1_cp, ht1_wp, ht1_csp, ht1_fr, ht1_low⟩ := exec_phase3In F hregs hpa hpl hfr2
  have hvalid := splitCostInput_netValid inp.valid hess_nd hess_sub
  have hts2 : Block.HoldsList tAddr x.terminals s₂.mem :=
    holdsList_of_memUnchangedOutside_left inp.ts_holds hfrm02 inp.ts_le
  have hcaps2 : HoldsCapPtrs s₂.mem cPtr x.limbWidth f₂ x.capacities :=
    inp.caps_ptrs.frame_below hf0 fun a ha => hfrm02.eq_of_lt ha
  have hwt2 : HoldsWtPtrs s₂.mem wPtr x.n x.limbWidth f₂ ps (fun v => x.weights.getD v 0) :=
    inp.wt_ptrs.frame_below hf0 fun a ha => hfrm02.eq_of_lt ha
  have hcosts2 := holdsMultiCosts_frame_below (inp.costs_ptrs ess) hf0 hfrm02
  obtain ⟨t₂₀, T₀, ht2₀, ht2₀_spec, hT₀⟩ := SplitCostFromEss.exec F (w := w)
    (n := x.n) (k := x.terminals.length) (ℓ := x.limbWidth) (ps := ps) (ts := x.terminals)
    (caps := x.capacities) (weight := fun v => x.weights.getD v 0)
    (crt := fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0) (ess := ess)
    (t₁.comap b) hvalid (by rw [Data.comap_regs, ht1_n]) (by rw [Data.comap_regs, ht1_k]) rfl
    (by rw [Data.comap_regs, ht1_ell]) (by unfold SplitCostInput.limbWidth; omega)
    (by rw [Data.comap_regs, ht1_pl])
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_pa,
          ht1_eo, ht1_et]; exact hcsr)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_pa, ht1_fr]; exact hps_le2)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_eo, ht1_fr]; exact heo_le)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_et, ht1_fr]; exact het_le)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_ts]; exact hts2)
    (by rw [Data.comap_regs, Data.comap_regs, ht1_ts, ht1_fr]; have := inp.ts_le; omega)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_cp, ht1_fr]
        exact hcaps2)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_wp, ht1_fr]; exact hwt2)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_csp, ht1_fr]
        exact hcosts2)
    (by rw [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr]; exact hza2)
    hf_pow hf_pow' (by rw [Data.comap_regs, ht1_fr]; exact hfit)
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post
    (Q := fun d => SplitCostFromEss.Spec F (t₁.comap b) d x.n x.terminals.length x.limbWidth ps
      x.terminals x.capacities (fun v => x.weights.getD v 0)
      (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0) ess)
    (bank_injective F _) ⟨t₂₀, ht2₀, ht2₀_spec⟩
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 19 → t₂.regs r = s₂.regs r := fun r hr =>
    (ht2_frame r (bank_ne_caller F _ hr)).trans (ht1_low r hr)
  obtain ⟨s₃, ht3, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exec_phase3Out F hregs ht1_mem ht1_fr hlow2 ht2_spec
  refine ⟨s₃, 12 + (T₀ + 5), ht1.seq (ht2.seq ht3), h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  dsimp only [ps, I, totalWeight, splitCostInputInstance] at hT₀ ⊢
  push_cast at hT₀ ⊢; linarith

/-- Helper: bound the encoded length of `WriteSplitCostOutput.expectedOutput` by `W`. -/
private theorem expectedOutput_length_le {n ℓ W feas : ℕ} {ts : List ℕ}
    {edges : List MinCostFlow.Edge} {vals : List ℤ} (hℓ1 : 1 ≤ ℓ)
    (hvals_B : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ W) :
    (WriteSplitCostOutput.expectedOutput feas n ℓ ts edges vals).length ≤
      1 + (n * ts.length) * (2 + numDigits ℓ W) := by
  by_cases hpos : 0 < feas
  · simp only [WriteSplitCostOutput.expectedOutput, hpos, ↓reduceIte, List.length_cons,
      List.length_flatMap]
    have hrow : ∀ v ∈ List.finRange n,
        (ts.map fun t => (encodeNum ℓ (edgeFlowOn edges vals v.1 t)).length).sum ≤
          ts.length * (2 + numDigits ℓ W) := fun v _ => by
      have hle : ∀ t ∈ ts, (encodeNum ℓ (edgeFlowOn edges vals v.1 t)).length ≤
          2 + numDigits ℓ W := fun t ht => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        rw [encodeNum_length]
        have := numDigits_le_of_le hℓ1 (hvals_B v.1 v.isLt i hi); omega
      exact (List.sum_le_sum hle).trans (by rw [List.map_const', List.sum_replicate, smul_eq_mul])
    have hsum : ((List.finRange n).map fun v =>
        (ts.map fun t => (encodeNum ℓ (edgeFlowOn edges vals v.1 t)).length).sum).sum ≤
        (n * ts.length) * (2 + numDigits ℓ W) :=
      (List.sum_le_sum hrow).trans (by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, Nat.mul_assoc])
    omega
  · simp only [WriteSplitCostOutput.expectedOutput, hpos, ↓reduceIte, List.length_singleton]; omega

/-- Helper: copy inputs into `WriteSplitCostOutput`'s callee bank in phase 4. -/
private theorem exec_phase4In (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₃ : ℕ}
    {x : SplitCostInput} {ess : ℕ → List ℕ} {s₃ : Data (numRegs F)}
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₃) (hfr3 : s₃.regs (fr F) = f₃)
    (heo : s₃.regs (ellOut F) = (splitCostInputInstance x ess).limbWidth) :
    let b := bank F (m := 32) (le_max_left 32 _)
    ∃ t₁, ExecWithin w (phase4In F) s₃ t₁ 7 ∧ t₁.mem = s₃.mem ∧
      t₁.regs (b WriteSplitCostOutput.nReg) = x.n ∧
      t₁.regs (b WriteSplitCostOutput.kReg) = x.terminals.length ∧
      t₁.regs (b WriteSplitCostOutput.ellIn) = (splitCostInputInstance x ess).limbWidth ∧
      t₁.regs (b WriteSplitCostOutput.ellOut) = x.limbWidth ∧
      t₁.regs (b WriteSplitCostOutput.feasible) = s₃.regs (feasible F) ∧
      t₁.regs (b WriteSplitCostOutput.ptrAddr) = s₃.regs (ptrAddr F) ∧
      t₁.regs (b WriteSplitCostOutput.fr) = f₃ := by
  let b := bank F (m := 32) (le_max_left 32 _)
  refine WP.exists_execWithin ?_
  unfold phase4In
  wram_exec [hregs.n_eq, hregs.k_eq, heo, hregs.ell_eq, hfr3]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp⟩ <;>
    · repeat (first | rw [set_regs_ne_bank (by decide)]
                    | rw [Data.set_regs, Function.update_self])

/-- Helper: copy `WriteSplitCostOutput` outputs out of the callee bank in phase 4. -/
private theorem exec_phase4Out (F : FlowOracle) {w f₃ : ℕ}
    {x : SplitCostInput} {ess : ℕ → List ℕ} {vals : List ℤ} {s₃ t₁ t₂ : Data (numRegs F)}
    (hza3 : ZeroAbove s₃.mem f₃) (ht1_mem : t₁.mem = s₃.mem)
    (ht1_feas : t₁.regs (bank F (m := 32) (le_max_left 32 _) WriteSplitCostOutput.feasible) =
      s₃.regs (feasible F))
    (ht1_fr : t₁.regs (bank F (m := 32) (le_max_left 32 _) WriteSplitCostOutput.fr) = f₃)
    (hvals_dec : WriteSplitCostOutput.expectedOutput (s₃.regs (feasible F)) x.n x.limbWidth
      x.terminals (splitCostInputInstance x ess).edges vals =
      decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess)))
    (hout_len_le : (decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))).length ≤
      1 + (x.n * x.terminals.length) * (2 + numDigits x.limbWidth (totalWeight x)))
    (ht2_spec : WriteSplitCostOutput.Spec (t₁.comap (bank F (m := 32) (le_max_left 32 _)))
      (t₂.comap (bank F (m := 32) (le_max_left 32 _))) x.n x.terminals.length x.limbWidth
      x.terminals (splitCostInputInstance x ess).edges vals) :
    let I := splitCostInputInstance x ess
    ∃ y, ExecWithin w (phase4Out F) t₂ y 2 ∧
      f₃ ≤ y.regs (fr F) ∧
      y.regs (fr F) ≤ f₃ + 2 + (x.n * x.terminals.length) * (2 + numDigits x.limbWidth
        (totalWeight x)) ∧
      y.regs (outAddr F) + 1 + (decodedSplitCostOutput x ess (F.answer I)).length ≤ y.regs (fr F) ∧
      outputList y.mem (y.regs (outAddr F)) = decodedSplitCostOutput x ess (F.answer I) ∧
      MemUnchangedOutside s₃.mem y.mem f₃ (y.regs (fr F)) ∧ ZeroAbove y.mem (y.regs (fr F)) := by
  dsimp only
  have ht2_oa :
      t₂.regs (bank F (m := 32) (le_max_left 32 _) WriteSplitCostOutput.outAddr) = f₃ := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.outAddr_eq
  have ht2_fr : t₂.regs (bank F (m := 32) (le_max_left 32 _) WriteSplitCostOutput.fr) =
      f₃ + 1 + (decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))).length := by
    simpa only [Data.comap_regs, ht1_fr, ht1_feas, hvals_dec] using ht2_spec.fr_eq
  have hfrm34 : MemUnchangedOutside s₃.mem t₂.mem f₃
      (f₃ + 1 +
        (decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))).length) := by
    have h := ht2_spec.frame
    simp only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr, ht2_fr] at h; exact h
  have hout2 : outputList t₂.mem f₃ =
      decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess)) := by
    have h := ht2_spec.output_eq
    simp only [Data.comap_mem, Data.comap_regs, ht1_feas, hvals_dec, ht2_oa] at h; exact h
  have hza4 : ZeroAbove t₂.mem
      (f₃ + 1 + (decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))).length) :=
    hza3.of_frontier_step hfrm34 (by omega)
  refine WP.exists_execWithin ?_
  unfold phase4Out
  wram_exec [ht2_oa, ht2_fr]
  exact ⟨by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    by wram_simp; exact hout2, by wram_simp; exact hfrm34, by wram_simp; exact hza4⟩

/-- Phase 4 spec: writes `decodedSplitCostOutput` at `outAddr` via `WriteSplitCostOutput`. -/
private theorem exec_phase4 (F : FlowOracle) {w g tAddr cPtr wPtr csPtr f₃ : ℕ}
    {x : SplitCostInput} {ess : ℕ → List ℕ} {s₃ : Data (numRegs F)}
    (hx : x.IsValid) (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hregs : InputRegs F x g tAddr cPtr wPtr csPtr s₃)
    (hfr3 : s₃.regs (fr F) = f₃)
    (heo : s₃.regs (ellOut F) = (splitCostInputInstance x ess).limbWidth)
    (hptr_le : 0 < s₃.regs (feasible F) →
      s₃.regs (ptrAddr F) + x.n * x.terminals.length ≤ f₃)
    (hres : (s₃.regs (feasible F) = 0 ∧
        decodeFlowAnswer (splitCostInputInstance x ess) (F.answer (splitCostInputInstance x ess)) =
          none) ∨
      (s₃.regs (feasible F) = 1 ∧ ∃ vals,
        decodeFlowAnswer (splitCostInputInstance x ess) (F.answer (splitCostInputInstance x ess)) =
          some vals ∧
        HoldsFlowPtrMatrix s₃.mem (s₃.regs (ptrAddr F)) x.n x.terminals.length
          (splitCostInputInstance x ess).limbWidth f₃ x.terminals
          (splitCostInputInstance x ess).edges vals))
    (hza3 : ZeroAbove s₃.mem f₃)
    (hf_pow : Fits w (2 ^ x.limbWidth))
    (hf_pow' : Fits w (2 ^ (splitCostInputInstance x ess).limbWidth))
    (hfit : Fits w (f₃ + 2 + (x.n * x.terminals.length) * (2 + numDigits x.limbWidth
      (totalWeight x)))) :
    let I := splitCostInputInstance x ess
    let W := totalWeight x
    ∃ y, ExecWithin w (phase4 F) s₃ y
        ((17 * numDigits I.limbWidth W + 8 * numDigits x.limbWidth W + 28) *
          (x.n * x.terminals.length) + 27) ∧
      f₃ ≤ y.regs (fr F) ∧
      y.regs (fr F) ≤ f₃ + 2 + (x.n * x.terminals.length) * (2 + numDigits x.limbWidth W) ∧
      y.regs (outAddr F) + 1 + (decodedSplitCostOutput x ess (F.answer I)).length ≤ y.regs (fr F) ∧
      outputList y.mem (y.regs (outAddr F)) = decodedSplitCostOutput x ess (F.answer I) ∧
      MemUnchangedOutside s₃.mem y.mem f₃ (y.regs (fr F)) ∧
      ZeroAbove y.mem (y.regs (fr F)) := by
  dsimp only
  let I := splitCostInputInstance x ess
  let W := totalWeight x
  let b := bank F (m := 32) (le_max_left 32 _)
  obtain ⟨t₁, ht1, ht1_mem, ht1_n, ht1_k, ht1_in, ht1_out, ht1_feas, ht1_ptr, ht1_fr⟩ :=
    exec_phase4In F hregs hfr3 heo
  have hvalid := splitCostInput_netValid hx hess_nd hess_sub
  have hI_ok : I.IsCorrectAnswer (F.answer I) :=
    F.answer_isCorrect (splitCostFlowInstance_isValid hvalid)
  obtain ⟨vals, hvals_dec, hvals_ptr, hvals_B⟩ : ∃ vals : List ℤ,
      WriteSplitCostOutput.expectedOutput (s₃.regs (feasible F)) x.n x.limbWidth x.terminals
        I.edges vals = decodedSplitCostOutput x ess (F.answer I) ∧
      (0 < s₃.regs (feasible F) → HoldsFlowPtrMatrix s₃.mem (s₃.regs (ptrAddr F))
        x.n x.terminals.length I.limbWidth f₃ x.terminals I.edges vals) ∧
      (∀ v < x.n, ∀ i (hi : i < x.terminals.length),
        edgeFlowOn I.edges vals v x.terminals[i] ≤ W) := by
    rcases hres with ⟨h0, hnone⟩ | ⟨h1, vals, hsome, hptr⟩
    · refine ⟨[], ?_, fun h => by omega, fun v _ i _ => by
        simp only [edgeFlowOn, List.zip_nil_right, List.map_nil, List.sum_nil, Nat.zero_le]⟩
      dsimp only [I]
      simp only [WriteSplitCostOutput.expectedOutput, h0, Nat.lt_irrefl, ↓reduceIte,
        decodedSplitCostOutput, hnone]
    · refine ⟨vals, ?_, fun _ => hptr, fun v hv i hi =>
        edgeFlowOn_splitCost_le_sum_weights hvalid hI_ok hsome hv (List.getElem_mem hi)⟩
      dsimp only [I]
      simp only [WriteSplitCostOutput.expectedOutput, h1, Nat.zero_lt_one, ↓reduceIte,
        decodedSplitCostOutput, hsome]
  have hwo := WriteSplitCostOutput.exec (w := w) (n := x.n) (k := x.terminals.length)
    (ℓ' := I.limbWidth) (ℓ := x.limbWidth) (B := W) (ts := x.terminals) (edges := I.edges)
    (vals := vals) (t₁.comap b)
    (by rw [Data.comap_regs, ht1_n]) (by rw [Data.comap_regs, ht1_k]) rfl
    (by rw [Data.comap_regs, ht1_in]) (by rw [Data.comap_regs, ht1_out])
    (by unfold MinCostFlow.Instance.limbWidth; omega)
    (by unfold SplitCostInput.limbWidth; omega) hf_pow' hf_pow
    (fun h => by
      rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_ptr, ht1_fr]
      rw [Data.comap_regs, ht1_feas] at h; exact hvals_ptr h)
    (fun h => by
      rw [Data.comap_regs, Data.comap_regs, ht1_ptr, ht1_fr]
      rw [Data.comap_regs, ht1_feas] at h; exact hptr_le h)
    hvals_B (by rw [Data.comap_regs, ht1_fr]; exact hfit)
  obtain ⟨t₂, ht2, ht2_spec, _⟩ := ExecWithin.rename_post (bank_injective F _) hwo
  have hout_len_le : (decodedSplitCostOutput x ess (F.answer I)).length ≤
      1 + (x.n * x.terminals.length) * (2 + numDigits x.limbWidth W) :=
    hvals_dec ▸ expectedOutput_length_le (by unfold SplitCostInput.limbWidth; omega) hvals_B
  obtain ⟨y, ht3, h1, h2, h3, h4, h5, h6⟩ :=
    exec_phase4Out F hza3 ht1_mem ht1_feas ht1_fr hvals_dec hout_len_le ht2_spec
  exact ⟨y, (ht1.seq (ht2.seq ht3)).mono (by dsimp only [I, W]; omega), h1, h2, h3, h4, h5, h6⟩

/-- End-to-end execution of `SplitCostRoutine.program F` on a held valid `SplitCostInput`:
computes essential terminals for all non-terminals via Proposition 3.2, solves the bipartite
minimum-cost split-assignment flow network, and writes `decodedSplitCostOutput` at `outAddr`. -/
theorem exec (F : FlowOracle) {w : ℕ} {x : SplitCostInput} (s₀ : Data (numRegs F))
    (hx : x.IsValid)
    (hn : s₀.regs (nReg F) = x.n) (hk : s₀.regs (kReg F) = x.terminals.length)
    (hℓ : s₀.regs (ell F) = x.limbWidth)
    (hg : HoldsGraph s₀.mem (s₀.regs (gAddr F)) x.adj x.terminals)
    (hg_le : s₀.regs (gAddr F) + graphSize x.n x.terminals.length (edgeCount x.adj) ≤
      s₀.regs (fr F))
    (hts : Block.HoldsList (s₀.regs (tsAddr F)) x.terminals s₀.mem)
    (hts_le : s₀.regs (tsAddr F) + x.terminals.length ≤ s₀.regs (fr F))
    (hcaps : HoldsCapPtrs s₀.mem (s₀.regs (capPtr F)) x.limbWidth (s₀.regs (fr F)) x.capacities)
    (hwt : HoldsWtPtrs s₀.mem (s₀.regs (wtPtr F)) x.n x.limbWidth (s₀.regs (fr F))
      (splitCostInputNonterminals x) (fun v => x.weights.getD v 0))
    (hcosts : ∀ ess : ℕ → List ℕ,
      HoldsMultiCosts s₀.mem (s₀.regs (costPtr F)) x.n x.terminals.length x.limbWidth
        (s₀.regs (fr F)) (splitCostInputNonterminals x) x.terminals ess
        (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0))
    (hzero : ZeroAbove s₀.mem (s₀.regs (fr F)))
    (hf_pow : Fits w (2 ^ x.limbWidth))
    (hfit3 : Fits w 3)
    (hfit_bits : ∀ v ∈ splitCostInputNonterminals x,
      Fits w (essentialFlowInstance x.adj x.terminals v).bitLength)
    (hf_pow' : ∀ ess : ℕ → List ℕ,
      (∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup) →
      (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) →
      (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
        ∃ (hv : v < x.n) (ht : t < x.n),
          IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) →
      Fits w (2 ^ (splitCostInputInstance x ess).limbWidth))
    (hfit : ∀ ess : ℕ → List ℕ,
      (∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup) →
      (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) →
      (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
        ∃ (hv : v < x.n) (ht : t < x.n),
          IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) →
      Fits w (s₀.regs (fr F) + memBound F x ess)) :
    let ps := splitCostInputNonterminals x
    ∃ y T, ∃ ess : ℕ → List ℕ, ExecWithin w (program F) s₀ y T ∧
      Spec F x s₀ y ess ∧
      (T : ℝ) ≤ (ps.map (ComputeEssCSR.callTimeBound F x.adj x.terminals)).sum +
        (flowCallConst F : ℝ) *
          (MinCostFlow.timeBound F.K F.ε (splitCostInputInstance x ess) +
            (splitCostInputInstance x ess).encode.length + 1) +
        (overheadTime x ess : ℝ) := by
  dsimp only
  have inp : Inputs x (s₀.regs (gAddr F)) (s₀.regs (tsAddr F)) (s₀.regs (capPtr F))
      (s₀.regs (wtPtr F)) (s₀.regs (costPtr F)) (s₀.regs (fr F)) s₀.mem :=
    ⟨hx, hg, hg_le, hts, hts_le, hcaps, hwt, hcosts, hzero⟩
  have hregs0 : InputRegs F x (s₀.regs (gAddr F)) (s₀.regs (tsAddr F)) (s₀.regs (capPtr F))
      (s₀.regs (wtPtr F)) (s₀.regs (costPtr F)) s₀ :=
    ⟨hn, hk, hℓ, rfl, rfl, rfl, rfl, rfl⟩
  have hfit_nil : Fits w (s₀.regs (fr F) + memBound F x (fun _ => [])) :=
    hfit (fun _ => []) (fun _ _ => List.nodup_nil) (fun _ _ _ h => absurd h (List.not_mem_nil))
      (fun _ _ _ h => absurd h (List.not_mem_nil))
  have hps_len_le : (splitCostInputNonterminals x).length ≤ x.n := by
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  obtain ⟨s₁, hs1, hr1, hpa1, hpl1, hfr1, hps1, hfrm1⟩ :=
    exec_phase1 F inp hregs0 rfl (hfit_nil.of_le (by unfold memBound; omega)) hfit3
  obtain ⟨s₂, T₂, ess, hs2, hr2, hpa2, hpl2, hfr2_ge, hfr2_le, heo2_le, het2_le, hcsr2,
      hess_nd, hess_sub, hess_iff, hfrm2, hza2, hT₂⟩ :=
    exec_phase2 F inp hr1 hpa1 hpl1 rfl hfr1 hps1 (hfr1 ▸ hfrm1)
      (hfit_nil.of_le (by unfold memBound; omega)) hfit_bits
  have hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩ := fun v hv t ht => by
    have hv_lt : v < x.n := List.mem_range.mp (List.mem_filter.mp hv).left
    have hv_nt : v ∉ x.terminals := decide_eq_true_iff.mp (List.mem_filter.mp hv).right
    have ht_lt : t < x.n := hx.isValid.data.terminals_lt t (hess_sub v hv t ht)
    exact ⟨hv_lt, ht_lt, (hess_iff ⟨v, hv_lt⟩ ⟨t, ht_lt⟩ hv_nt).mp ht⟩
  have hfit_ess := hfit ess hess_nd hess_sub hess_ess
  have hfrm02 : MemUnchangedOutside s₀.mem s₂.mem (s₀.regs (fr F)) (s₂.regs (fr F)) :=
    hfrm1.trans_adj hfrm2 (by omega) hfr2_ge
  obtain ⟨s₃, T₃, hs3, hr3, hfr3_ge, hfr3_le, heo3, hptr3_le, hres3, hfrm3, hza3, hT₃⟩ :=
    exec_phase3 F inp hr2 hpa2 hpl2 rfl (by omega) hfrm02 heo2_le het2_le hcsr2 hess_nd hess_sub
      hza2 hf_pow (hf_pow' ess hess_nd hess_sub hess_ess)
      (hfit_ess.of_le (by unfold memBound; omega))
  have hfrm03 : MemUnchangedOutside s₀.mem s₃.mem (s₀.regs (fr F)) (s₃.regs (fr F)) :=
    hfrm02.trans_adj hfrm3 (by omega) hfr3_ge
  obtain ⟨y, hs4, hfry_ge, hfry_le, hout_le, hout_eq, hfrm4, hzay⟩ :=
    exec_phase4 F hx hess_nd hess_sub hr3 rfl heo3 hptr3_le hres3 hza3 hf_pow
      (hf_pow' ess hess_nd hess_sub hess_ess) (hfit_ess.of_le (by unfold memBound; omega))
  have hfrm0y : MemUnchangedOutside s₀.mem y.mem (s₀.regs (fr F)) (y.regs (fr F)) :=
    hfrm03.trans_adj hfrm4 (by omega) hfry_ge
  have hSpec : Spec F x s₀ y ess :=
    { ess_nodup := hess_nd
      ess_subset := hess_sub
      ess_mem_iff := hess_iff
      output := ⟨by omega, fun a ha => hfrm0y.eq_of_lt ha, hzay, hout_le, hout_eq⟩
      fr_le := by unfold memBound; omega }
  refine ⟨y, _, ess, hs1.seq (hs2.seq (hs3.seq hs4)), hSpec, ?_⟩
  unfold overheadTime
  push_cast at hT₂ hT₃ ⊢
  linarith

end SplitCostRoutine

end Papers.arxiv_2608_30945.RAM.SplitCost
