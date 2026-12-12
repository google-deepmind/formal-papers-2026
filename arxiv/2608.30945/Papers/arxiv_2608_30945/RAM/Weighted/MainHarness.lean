/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2608_30945.RAM.Weighted.MainLoop
public import Papers.arxiv_2608_30945.Statement.RunningTime

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_30945.RAM.Bridge.Asymptotics
import Papers.arxiv_2608_30945.RAM.Weighted.CapSim

/-!
# Refinement and Proposition 5.9 assembly harness

Combines the initial parser (`initStateCode`), capacity lowering (`capInitCode`, clamping every
capacity `c_t` to `min c_t (W + 1)`), main loop (`mainLoop_spec`), and output writer
(`WeightedSubroutines`) into two main results:

1. `glWeightedProgram_refines`: on any valid positive-weight instance `I` satisfying the
   split-assignment condition with `w ≥ logWidth (mainLogWidthMult sub) I.limbWords.length`,
   `glWeightedProgram sub` halts on `I.limbWords`, returning the exact output of
   `Algorithm.glWeightedSolveWith (flowMatchingOracle F)
     (flowSplitAssignmentOracle F (flowEssentialOracle F)) I` (using
   `glWeightedSolveWith_flowOracles_lowerCaps` from `RAM/Weighted/CapSim.lean`), along with a
   `LoopTrace` and explicit execution-time bound;
2. `proposition_5_9_of_subroutines`: turns any `∀ F, ∃ sub, sub.IsValid F` into a complete proof
   of `Proposition59Statement` (`Statement/RunningTime.lean`).

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM MinCostFlow MainReg

/-- Explicit word-width multiplier `k₀` for `glWeightedProgram sub`. -/
@[expose] def mainLogWidthMult (sub : WeightedSubroutines) : ℕ :=
  sub.dFr + Nat.log 2 (24 + sub.cFr) + 5

/-- Helper: reaching an empty state `S_end` within `glWeightedBudget I` steps of `stepWith`
determines `glWeightedSolveWith` to equal `S_end.part`. -/
private theorem solveWith_eq_of_reached {I : WeightedInstance} {S_end : Algorithm.GLWState}
    {M : Algorithm.MatchingOracle} {A : Algorithm.SplitAssignmentOracle}
    (hsteps : ∃ t ≤ Algorithm.glWeightedBudget I,
      (fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[t]
        (some (Algorithm.initialWState I)) = some S_end)
    (hempty : S_end.alive = []) :
    Algorithm.glWeightedSolveWith M A I = S_end.part := by
  have hfix : ∀ d, (fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[d]
      (some S_end) = some S_end := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [Option.bind_some, Algorithm.GLWState.stepWith, hempty, ↓reduceIte]
  obtain ⟨t, ht_le, ht_eq⟩ := hsteps
  have hbud : (fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[
      Algorithm.glWeightedBudget I] (some (Algorithm.initialWState I)) = some S_end := by
    have hsplit : Algorithm.glWeightedBudget I = (Algorithm.glWeightedBudget I - t) + t := by omega
    rw [hsplit, Function.iterate_add_apply, ht_eq, hfix]
  unfold Algorithm.glWeightedSolveWith Algorithm.glWeightedPartitionWith
  rw [hbud]
  simp only [hempty, ↓reduceIte, Option.getD_some]

/-- Helper: for `3 ≤ L` and `w ≥ logWidth (mainLogWidthMult sub) L`, the workspace envelope
`24 (L + 1)² + (L + 1) · cFr (L + 1)^{dFr} + (L + 1)` fits strictly below `2 ^ w`. -/
private theorem pow_env_lt (sub : WeightedSubroutines) {L w : ℕ}
    (hL3 : 3 ≤ L) (hw_log : logWidth (mainLogWidthMult sub) L ≤ w) :
    24 * (L + 1) ^ 2 + (L + 1) * (sub.cFr * (L + 1) ^ sub.dFr) + (L + 1) < 2 ^ w := by
  have hpow_w : (L + 1) ^ mainLogWidthMult sub ≤ 2 ^ w := pow_le_two_pow_of_logWidth hw_log
  have hpow_C : 24 + sub.cFr < (L + 1) ^ (Nat.log 2 (24 + sub.cFr) + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_left (by omega) _)
  have hmul1 : (24 + sub.cFr) * (L + 1) ^ (sub.dFr + 2) <
      (L + 1) ^ (Nat.log 2 (24 + sub.cFr) + 1) * (L + 1) ^ (sub.dFr + 2) :=
    Nat.mul_lt_mul_of_pos_right hpow_C (Nat.pos_of_ne_zero (by positivity))
  have hpow_add : (L + 1) ^ (Nat.log 2 (24 + sub.cFr) + 1) * (L + 1) ^ (sub.dFr + 2) =
      (L + 1) ^ (sub.dFr + Nat.log 2 (24 + sub.cFr) + 3) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : (L + 1) ^ 2 ≤ (L + 1) ^ (sub.dFr + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (L + 1) ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (L + 1)
  have h3 : (L + 1) * (sub.cFr * (L + 1) ^ sub.dFr) ≤ sub.cFr * (L + 1) ^ (sub.dFr + 2) := by
    have : (L + 1) ^ (sub.dFr + 1) ≤ (L + 1) ^ (sub.dFr + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc (L + 1) * (sub.cFr * (L + 1) ^ sub.dFr)
        = sub.cFr * ((L + 1) ^ sub.dFr * (L + 1)) := by ring
      _ = sub.cFr * (L + 1) ^ (sub.dFr + 1) := by rw [Nat.pow_succ]
      _ ≤ sub.cFr * (L + 1) ^ (sub.dFr + 2) := Nat.mul_le_mul_left _ this
  have h24_le : 24 * (L + 1) ^ 2 ≤ 24 * (L + 1) ^ (sub.dFr + 2) := Nat.mul_le_mul_left _ h1
  have hring : (24 + sub.cFr) * (L + 1) ^ (sub.dFr + 2) =
      24 * (L + 1) ^ (sub.dFr + 2) + sub.cFr * (L + 1) ^ (sub.dFr + 2) := by ring
  have hmul4 : 4 * (L + 1) ^ (sub.dFr + Nat.log 2 (24 + sub.cFr) + 3) ≤
      (L + 1) ^ mainLogWidthMult sub := by
    have h4 : 4 ≤ (L + 1) ^ 2 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    calc 4 * (L + 1) ^ (sub.dFr + Nat.log 2 (24 + sub.cFr) + 3)
        ≤ (L + 1) ^ 2 * (L + 1) ^ (sub.dFr + Nat.log 2 (24 + sub.cFr) + 3) :=
          Nat.mul_le_mul_right _ h4
      _ = (L + 1) ^ mainLogWidthMult sub := by
          rw [← Nat.pow_add]; unfold mainLogWidthMult; congr 1; omega
  have hle_sub : (L + 1) ^ (sub.dFr + 2) ≤ (L + 1) ^ (sub.dFr + Nat.log 2 (24 + sub.cFr) + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Helper: reassociate the sequential stages of `glWeightedCode sub` into one `ExecWithin`. -/
private theorem exec_glWeightedCode_assemble (sub : WeightedSubroutines)
    {w T_loop n m digW : ℕ} {x0 y1 y2 y3 y4 y5 y6 y7 y8 : Data (mainRegs sub)}
    (h1 : ExecWithin w (initStateCode.rename (initBank sub)) x0 y1 (58 * n + 22 * m + 120))
    (h2 : ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (rSt sub) (initBank sub InitReg.rSt))) <|
       Code.seq (.op (.copy (rFr sub) (initBank sub InitReg.rFr))) <|
       Code.seq (.op (.copy (capBank sub CapReg.rSt) (rSt sub))) <|
       .op (.copy (capBank sub CapReg.rFr) (rFr sub))) y1 y2 4)
    (h3 : ExecWithin w (capInitCode.rename (capBank sub)) y2 y3
      (79 * n + 38 * (n + 1) * digW + 90))
    (h4 : ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (rFr sub) (capBank sub CapReg.rFr))) <|
       Code.seq (.op (.const (rZero sub) 0)) <|
       Code.seq (.op (.const (rTmp sub) 2)) <|
       Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
       .op (.load (rAlLen sub) (rTmp sub))) y3 y4 5)
    (h5 : ExecWithin w (.loop (.lt (rZero sub) (rAlLen sub)) (mainLoopBody sub)) y4 y5 T_loop)
    (h6 : ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (outBank sub sub.outSt) (rSt sub)))
        (.op (.copy (outBank sub sub.outFr) (rFr sub)))) y5 y6 2)
    (h7 : ExecWithin w (sub.outCode.rename (outBank sub)) y6 y7 (sub.cOut * (n + 1)))
    (h8 : ExecWithin (B := .standard) w
      (.op (.copy (rOut sub) (outBank sub sub.outAddr))) y7 y8 1) :
    ExecWithin w (glWeightedCode sub) x0 y8
      ((58 * n + 22 * m + 120) + 4 + (79 * n + 38 * (n + 1) * digW + 90) + 5 +
        T_loop + 2 + sub.cOut * (n + 1) + 1) := by
  have h78 := h7.seq h8
  obtain ⟨_, ht6, h6a⟩ := h6
  obtain ⟨_, ht78, h78a⟩ := h78
  have h58 : ExecWithin (B := .standard) w
      (Code.seq (.loop (.lt (rZero sub) (rAlLen sub)) (mainLoopBody sub)) <|
       Code.seq (.op (.copy (outBank sub sub.outSt) (rSt sub))) <|
       Code.seq (.op (.copy (outBank sub sub.outFr) (rFr sub))) <|
       Code.seq (sub.outCode.rename (outBank sub)) <|
       .op (.copy (rOut sub) (outBank sub sub.outAddr))) y4 y8
      (T_loop + (2 + (sub.cOut * (n + 1) + 1))) := by
    cases h6a with
    | seq ha hb => exact h5.seq ((ha.within.seq (hb.within.seq h78a.within)).mono (by omega))
  obtain ⟨_, ht4, h4a⟩ := h4
  obtain ⟨_, ht58, h58a⟩ := h58
  have h28 : ExecWithin (B := .standard) w
      (Code.seq (capInitCode.rename (capBank sub)) <|
       Code.seq (.op (.copy (rFr sub) (capBank sub CapReg.rFr))) <|
       Code.seq (.op (.const (rZero sub) 0)) <|
       Code.seq (.op (.const (rTmp sub) 2)) <|
       Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
       Code.seq (.op (.load (rAlLen sub) (rTmp sub))) <|
       Code.seq (.loop (.lt (rZero sub) (rAlLen sub)) (mainLoopBody sub)) <|
       Code.seq (.op (.copy (outBank sub sub.outSt) (rSt sub))) <|
       Code.seq (.op (.copy (outBank sub sub.outFr) (rFr sub))) <|
       Code.seq (sub.outCode.rename (outBank sub)) <|
       .op (.copy (rOut sub) (outBank sub sub.outAddr))) y2 y8
      ((79 * n + 38 * (n + 1) * digW + 90) +
        (5 + (T_loop + (2 + (sub.cOut * (n + 1) + 1))))) := by
    cases h4a with
    | seq ha h4b => cases h4b with
    | seq hb h4c => cases h4c with
    | seq hc h4d => cases h4d with
    | seq hd he =>
      exact h3.seq ((ha.within.seq (hb.within.seq (hc.within.seq (hd.within.seq
        (he.within.seq h58a.within))))).mono (by omega))
  obtain ⟨_, ht2, h2a⟩ := h2
  obtain ⟨_, ht28, h28a⟩ := h28
  cases h2a with
  | seq ha h2b => cases h2b with
  | seq hb h2c => cases h2c with
  | seq hc hd =>
    exact (h1.seq (ha.within.seq (hb.within.seq (hc.within.seq (hd.within.seq
      h28a.within))))).mono (by omega)

/-- Helper: workspace size bounds for the initialization and capacity-clamping stages. -/
private theorem glWeighted_initCap_bounds {I : WeightedInstance} (hval : I.IsValid) :
    let L := I.limbWords.length
    stateEnd (L + 1) I.n I.m ≤ 12 * (L + 1) ^ 2 ∧
    Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ 5 * (L + 1) ^ 2 ∧
    stateEnd (L + 1) I.n I.m + (nontermList I).length + 6 +
      Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ 22 * (L + 1) ^ 2 := by
  intro L
  have hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L :=
    weightedInstance_limbWords_length_ge hval
  have hL2 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (L + 1)
  have hse_le : stateEnd (L + 1) I.n I.m ≤ 12 * (L + 1) ^ 2 := by
    dsimp only [stateEnd]
    have hsq : 4 * (L + 1) ≤ (L + 1) ^ 2 :=
      (Nat.mul_le_mul_right _ (by omega : 4 ≤ L + 1)).trans_eq (sq _).symm
    omega
  have hdigW_le : Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ 5 * (L + 1) ^ 2 := by
    have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
    have h1 : Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ 5 * L ^ 2 :=
      (SplitCost.numDigits_le_numBits hℓ).trans (weightedInstance_capBound_numBits_le hval)
    have hsq : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hnt_le : (nontermList I).length ≤ I.n :=
    (List.length_filter_le _ _).trans (by rw [List.length_range])
  exact ⟨hse_le, hdigW_le, by omega⟩

/-- Stages 1–3 of `glWeightedCode`: run `initStateCode`, copy `(rSt, rFr)` into `capBank`, run
`capInitCode`, and initialize the main-loop registers for `I' = lowerCapacities I`. -/
private theorem glWeighted_stage_initCap {sub : WeightedSubroutines}
    {I : WeightedInstance} {w : ℕ} (hval : I.IsValid)
    (hpow_env : 24 * (I.limbWords.length + 1) ^ 2 +
      (I.limbWords.length + 1) * (sub.cFr * (I.limbWords.length + 1) ^ sub.dFr) +
      (I.limbWords.length + 1) < 2 ^ w)
    (hfit_lw : Fits w (2 ^ I.limbWidth)) :
    let st := I.limbWords.length + 1
    let fr1 := stateEnd st I.n I.m + (nontermList I).length + 6 +
      Lib.numDigits I.limbWidth (nontermWeightSum I + 1)
    ∃ y1 y2 y3 y4,
      ExecWithin w (initStateCode.rename (initBank sub)) (Data.init I.limbWords) y1
        (58 * I.n + 22 * I.m + 120) ∧
      ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (rSt sub) (initBank sub InitReg.rSt))) <|
         Code.seq (.op (.copy (rFr sub) (initBank sub InitReg.rFr))) <|
         Code.seq (.op (.copy (capBank sub CapReg.rSt) (rSt sub))) <|
         .op (.copy (capBank sub CapReg.rFr) (rFr sub))) y1 y2 4 ∧
      ExecWithin w (capInitCode.rename (capBank sub)) y2 y3
        (79 * I.n + 38 * (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 90) ∧
      ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (rFr sub) (capBank sub CapReg.rFr))) <|
         Code.seq (.op (.const (rZero sub) 0)) <|
         Code.seq (.op (.const (rTmp sub) 2)) <|
         Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
         .op (.load (rAlLen sub) (rTmp sub))) y3 y4 5 ∧
      HoldsState y4.mem st I.limbWidth I.m fr1 (Algorithm.initialWState (lowerCapacities I)) ∧
      y4.regs (rSt sub) = st ∧ y4.regs (rFr sub) = fr1 ∧ y4.regs (rZero sub) = 0 ∧
      y4.regs (rAlLen sub) = (Algorithm.initialWState (lowerCapacities I)).alive.length := by
  intro st fr1
  have hL_ge := weightedInstance_limbWords_length_ge hval
  obtain ⟨hse_le, hdigW_le, _⟩ := glWeighted_initCap_bounds hval
  have hL2 : I.limbWords.length + 1 ≤ (I.limbWords.length + 1) ^ 2 :=
    Nat.le_self_pow (by decide : 2 ≠ 0) (I.limbWords.length + 1)
  have hinit_run := initStateCode_spec hval
    (by rw [fits_iff]; exact lt_of_le_of_lt hse_le (by omega) :
      Fits w (stateEnd (I.limbWords.length + 1) I.n I.m))
  obtain ⟨y1, h1Exec, ⟨h1St_b, h1Fr_b, h1S⟩, _⟩ :=
    ExecWithin.rename_post (initBank_inj sub) (x := Data.init I.limbWords) hinit_run
  rw [Data.comap_regs] at h1St_b h1Fr_b; rw [Data.comap_mem] at h1S
  obtain ⟨y2, h2Exec, h2Mem, h2St, h2CSt, h2CFr⟩ : ∃ y2, ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (rSt sub) (initBank sub InitReg.rSt))) <|
       Code.seq (.op (.copy (rFr sub) (initBank sub InitReg.rFr))) <|
       Code.seq (.op (.copy (capBank sub CapReg.rSt) (rSt sub))) <|
       .op (.copy (capBank sub CapReg.rFr) (rFr sub))) y1 y2 4 ∧
      y2.mem = y1.mem ∧ y2.regs (rSt sub) = st ∧
      y2.regs (capBank sub CapReg.rSt) = st ∧
      y2.regs (capBank sub CapReg.rFr) = stateEnd st I.n I.m := by
    refine WP.exists_execWithin ?_
    wram_exec [h1St_b, h1Fr_b]
    exact ⟨rfl, by wram_simp [h1St_b]; rfl, by wram_simp [h1St_b]; rfl, by wram_simp [h1Fr_b]; rfl⟩
  have hcap_run := capInitCode_spec hval hfit_lw
    (by rw [fits_iff]; dsimp only [st]; omega : Fits w (stateEnd st I.n I.m + I.n + 6 +
      Lib.numDigits I.limbWidth (nontermWeightSum I + 1)))
    (s := y2.comap (capBank sub)) (by rw [Data.comap_mem, h2Mem]; exact h1S)
    (by rw [Data.comap_regs]; exact h2CSt) (by rw [Data.comap_regs]; exact h2CFr)
  obtain ⟨y3, h3Exec, ⟨_, h3Fr_b, h3S⟩, h3Frame⟩ :=
    ExecWithin.rename_post (capBank_inj sub) hcap_run
  rw [Data.comap_regs] at h3Fr_b; rw [Data.comap_mem] at h3S
  have h3St : y3.regs (rSt sub) = st :=
    (h3Frame (rSt sub) fun j h => by
      have := congrArg Fin.val h; simp only [capBank] at this; omega).trans h2St
  have h3_al : y3.mem (st + 2) = (Algorithm.initialWState (lowerCapacities I)).alive.length := by
    simpa only [hdrAliveLen] using h3S.header.alive_len_eq
  have hfit_st2 : Fits w (st + 2) := by rw [fits_iff]; dsimp only [stateEnd] at hse_le; omega
  obtain ⟨y4, h4Exec, h4Mem, h4St, h4Fr, h4Zero, h4Al⟩ : ∃ y4, ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (rFr sub) (capBank sub CapReg.rFr))) <|
       Code.seq (.op (.const (rZero sub) 0)) <|
       Code.seq (.op (.const (rTmp sub) 2)) <|
       Code.seq (.op (.bin .add (rTmp sub) (rSt sub) (rTmp sub))) <|
       .op (.load (rAlLen sub) (rTmp sub))) y3 y4 5 ∧
      y4.mem = y3.mem ∧ y4.regs (rSt sub) = st ∧ y4.regs (rFr sub) = fr1 ∧
      y4.regs (rZero sub) = 0 ∧
      y4.regs (rAlLen sub) = (Algorithm.initialWState (lowerCapacities I)).alive.length := by
    refine WP.exists_execWithin ?_
    wram_exec [h3St, h3Fr_b, h3_al, hfit_st2]
    exact ⟨rfl, by wram_simp [h3St], by wram_simp [h3Fr_b]; rfl, by wram_simp, by wram_simp⟩
  exact ⟨y1, y2, y3, y4, h1Exec, h2Exec, h3Exec, h4Exec, by rw [h4Mem]; exact h3S,
    h4St, h4Fr, h4Zero, h4Al⟩

/-- Stage 5 of `glWeightedCode`: copy `(st, fr_end)`, invoke `sub.outCode`, and copy the output
pointer into `rOut sub`. -/
private theorem glWeighted_stage_output {F : FlowOracle} {sub : WeightedSubroutines}
    (hsub : sub.IsValid F) {I' : WeightedInstance} {w st ℓ fr_end : ℕ}
    {S_end : Algorithm.GLWState} {y5 : Data (mainRegs sub)}
    (hinv_end : GLWInv I' S_end) (h5S : HoldsState y5.mem st ℓ I'.m fr_end S_end)
    (h5St : y5.regs (rSt sub) = st) (h5Fr : y5.regs (rFr sub) = fr_end)
    (hfit_out : Fits w (fr_end + I'.n + 1)) :
    ∃ y6 y7 y8,
      ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (outBank sub sub.outSt) (rSt sub)))
          (.op (.copy (outBank sub sub.outFr) (rFr sub)))) y5 y6 2 ∧
      ExecWithin w (sub.outCode.rename (outBank sub)) y6 y7 (sub.cOut * (I'.n + 1)) ∧
      ExecWithin (B := .standard) w
        (.op (.copy (rOut sub) (outBank sub sub.outAddr))) y7 y8 1 ∧
      outputList y8.mem (y8.regs (rOut sub)) = S_end.part ∧
      Fits w (y8.regs (rOut sub) + S_end.part.length) := by
  obtain ⟨y6, h6Exec, h6Mem, h6OSt, h6OFr⟩ : ∃ y6, ExecWithin (B := .standard) w
      (Code.seq (.op (.copy (outBank sub sub.outSt) (rSt sub)))
        (.op (.copy (outBank sub sub.outFr) (rFr sub)))) y5 y6 2 ∧
      y6.mem = y5.mem ∧ y6.regs (outBank sub sub.outSt) = st ∧
      y6.regs (outBank sub sub.outFr) = fr_end := by
    refine WP.exists_execWithin ?_
    wram_exec [h5St, h5Fr]
    have hne : outBank sub sub.outFr ≠ outBank sub sub.outSt := fun h =>
      hsub.outSt_ne_fr (outBank_inj sub h).symm
    exact ⟨rfl, by wram_simp [hne, h5St], by wram_simp [h5Fr]⟩
  have hout_run := hsub.out_spec (x := y6.comap (outBank sub)) hinv_end
    (by rw [Data.comap_mem, h6Mem]; exact h5S)
    (by rw [Data.comap_regs]; exact h6OSt) (by rw [Data.comap_regs]; exact h6OFr) hfit_out
  obtain ⟨y7, h7Exec, ⟨h7Out, h7Fit⟩, _⟩ := ExecWithin.rename_post (outBank_inj sub) hout_run
  rw [Data.comap_mem, Data.comap_regs] at h7Out; rw [Data.comap_regs] at h7Fit
  obtain ⟨y8, h8Exec, h8Out, h8Fit⟩ : ∃ y8, ExecWithin (B := .standard) w
      (.op (.copy (rOut sub) (outBank sub sub.outAddr))) y7 y8 1 ∧
      outputList y8.mem (y8.regs (rOut sub)) = S_end.part ∧
      Fits w (y8.regs (rOut sub) + S_end.part.length) := by
    refine WP.exists_execWithin ?_
    wram_exec
    exact ⟨by wram_simp; exact h7Out, by wram_simp; exact h7Fit⟩
  exact ⟨y6, y7, y8, h6Exec, h7Exec, h8Exec, h8Out, h8Fit⟩

/-- Refinement postcondition of `glWeightedProgram sub`: ties the returned partition to
`Algorithm.glWeightedSolveWith`, bounds total instructions in terms of the loop time `T_loop`, and
carries the accumulated `LoopTrace`. -/
structure GLWeightedRefinesPost (F : FlowOracle) (sub : WeightedSubroutines)
    (I : WeightedInstance) (S_end : Algorithm.GLWState) (t_run T_loop : ℕ)
    (topM roundM ess split : List MinCostFlow.Instance) : Prop where
  /-- The returned partition equals the output of Algorithm 4 with the flow oracles. -/
  part_eq : S_end.part = Algorithm.glWeightedSolveWith (flowMatchingOracle F)
    (flowSplitAssignmentOracle F (flowEssentialOracle F)) I
  /-- Total instruction count is bounded by initialization, capacity clamping, loop, and output. -/
  time_le : t_run ≤ (58 * I.n + 22 * I.m + 120) + 4 +
    (79 * I.n + 38 * (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 90) +
    5 + T_loop + 2 + sub.cOut * (I.n + 1) + 2
  /-- Full call and instruction trace of the main loop on `lowerCapacities I`. -/
  trace : LoopTrace F sub (lowerCapacities I) (Algorithm.initialWState (lowerCapacities I)) S_end
    T_loop topM roundM ess split

/-- Helper: proves the main-loop memory window fits in `2 ^ w` after initialization. -/
private theorem glWeighted_loop_window (sub : WeightedSubroutines) {I : WeightedInstance} {w : ℕ}
    (hval : I.IsValid)
    (hpow_env : 24 * (I.limbWords.length + 1) ^ 2 +
      (I.limbWords.length + 1) * (sub.cFr * (I.limbWords.length + 1) ^ sub.dFr) +
      (I.limbWords.length + 1) < 2 ^ w) :
    let I' := lowerCapacities I
    let fr1 := stateEnd (I.limbWords.length + 1) I.n I.m + (nontermList I).length + 6 +
      Lib.numDigits I.limbWidth (nontermWeightSum I + 1)
    glwMeasure (Algorithm.initialWState I') ≤ I.limbWords.length ∧
      fr1 + (glwMeasure (Algorithm.initialWState I') + 1) *
        (sub.cFr * (I.limbWords.length + 1) ^ sub.dFr) < 2 ^ w := by
  intro I' fr1
  have hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ I.limbWords.length :=
    weightedInstance_limbWords_length_ge hval
  have hμ0_le : glwMeasure (Algorithm.initialWState I') ≤ I.limbWords.length := by
    have h1 : Algorithm.numEdges (Algorithm.normalize I.adj I.terminals) ≤ I.m :=
      numEdges_normalize_le I
    have h2 : glwMeasure (Algorithm.initialWState I') =
        I.n + Algorithm.numEdges (Algorithm.normalize I.adj I.terminals) := by
      unfold glwMeasure Algorithm.initialWState; rw [List.length_range]; rfl
    omega
  obtain ⟨_, _, hfr1_le⟩ := glWeighted_initCap_bounds hval
  have hmul : (glwMeasure (Algorithm.initialWState I') + 1) *
      (sub.cFr * (I.limbWords.length + 1) ^ sub.dFr) ≤
      (I.limbWords.length + 1) * (sub.cFr * (I.limbWords.length + 1) ^ sub.dFr) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨hμ0_le, by dsimp only [fr1] at hfr1_le ⊢; omega⟩

/-- **Refinement theorem for Algorithm 4 on the word RAM**: on any valid positive-weight instance
`I` satisfying the split-assignment condition with `w ≥ logWidth (mainLogWidthMult sub)
I.limbWords.length`, `glWeightedProgram sub` halts on `I.limbWords`, returning the exact output of
`Algorithm.glWeightedSolveWith (flowMatchingOracle F) (flowSplitAssignmentOracle F
(flowEssentialOracle F)) I`, together with the loop trace `LoopTrace` and total instruction
bound. -/
theorem glWeightedProgram_refines {F : FlowOracle} {sub : WeightedSubroutines}
    (hsub : sub.IsValid F) {I : WeightedInstance} {w : ℕ}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight)
    (hw_log : logWidth (mainLogWidthMult sub) I.limbWords.length ≤ w) :
    ∃ (S_end : Algorithm.GLWState) (t_run T_loop : ℕ)
      (topM roundM ess split : List MinCostFlow.Instance),
      ExecutesList w (glWeightedProgram sub) (.init I.limbWords) S_end.part t_run ∧
      GLWeightedRefinesPost F sub I S_end t_run T_loop topM roundM ess split := by
  set I' := lowerCapacities I
  set L := I.limbWords.length
  have hval' : I'.IsValid := lowerCapacities_isValid hval
  have hpos' : HasPositiveWeights I' := lowerCapacities_hasPositiveWeights hpos
  have hsplit' : SatisfiesSplitAssignmentCondition I'.graph I'.terminalSet I'.capacity I'.weight :=
    lowerCapacities_satisfiesSplit hval hsplit
  have hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L :=
    weightedInstance_limbWords_length_ge hval
  have hpow_env := pow_env_lt sub (by omega : 3 ≤ L) hw_log
  have hfit_lw : Fits w (2 ^ I.limbWidth) := by
    rw [fits_iff]
    have h2 : 2 ^ I.limbWidth ≤ 4 * L ^ 2 := weightedInstance_two_pow_limbWidth_le hval
    have hsq : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨y1, y2, y3, y4, h1Exec, h2Exec, h3Exec, h4Exec, h4S, h4St, h4Fr, h4Zero, h4Al⟩ :=
    glWeighted_stage_initCap (sub := sub) hval hpow_env hfit_lw
  set fr1 := stateEnd (L + 1) I.n I.m + (nontermList I).length + 6 +
    Lib.numDigits I.limbWidth (nontermWeightSum I + 1)
  obtain ⟨hμ0_le, hwin_loop⟩ := glWeighted_loop_window sub hval hpow_env
  obtain ⟨y5, S_end, fr_end, T_loop, topM, roundM, ess, split,
      h5Exec, ⟨h5S, h5St, h5Fr, hfr_end_le, htr⟩⟩ :=
    mainLoop_spec hsub hval' hpos' hsplit' hL_ge (weightedInstance_capBound_numBits_le hval)
      hfit_lw (glwMeasure (Algorithm.initialWState I')) (Algorithm.initialWState I') fr1 y4 rfl
      (GLWInv.initial hval' hsplit') (numEdges_normalize_le I') (lowerCapacities_capacities_le I)
      h4S h4St h4Fr h4Zero h4Al hwin_loop
  have hfit_out : Fits w (fr_end + I'.n + 1) := by
    rw [fits_iff]
    obtain ⟨_, _, hfr1_le⟩ := glWeighted_initCap_bounds hval
    have hmul : glwMeasure (Algorithm.initialWState I') * (sub.cFr * (L + 1) ^ sub.dFr) ≤
        (L + 1) * (sub.cFr * (L + 1) ^ sub.dFr) :=
      Nat.mul_le_mul_right _ (by dsimp only [I', L] at hμ0_le ⊢; omega)
    have hI'_n : I'.n = I.n := rfl
    rw [hI'_n]
    dsimp only [L, fr1] at hL_ge hpow_env hmul hfr_end_le ⊢; omega
  obtain ⟨y6, y7, y8, h6Exec, h7Exec, h8Exec, h8Out, h8Fit⟩ :=
    glWeighted_stage_output hsub htr.inv_end h5S h5St h5Fr hfit_out
  obtain ⟨t_run, ht_le, hexec⟩ :=
    exec_glWeightedCode_assemble sub h1Exec h2Exec h3Exec h4Exec h5Exec h6Exec h7Exec h8Exec
  have hbud : glwMeasure (Algorithm.initialWState I') = Algorithm.glWeightedBudget I' := by
    unfold glwMeasure Algorithm.initialWState Algorithm.glWeightedBudget; rw [List.length_range]
  refine ⟨S_end, t_run + 1, T_loop, topM, roundM, ess, split, ?_, ⟨?_, by omega, htr⟩⟩
  · have hrun := hexec.executesList (rOut sub) (by rwa [h8Out])
    rwa [h8Out] at hrun
  · exact (solveWith_eq_of_reached (hbud ▸ htr.reached) htr.empty_end).symm.trans
      (glWeightedSolveWith_flowOracles_lowerCaps F (flowEssentialOracle F) hval)

/-- Helper: polynomial term bounds used by `prop59_total_time_le`. -/
private theorem prop59_poly_terms_le {n m k : ℕ} (hk_le : k ≤ n) :
    let A1 : ℝ := ((n : ℝ) + m + 1) ^ 2
    let A2 : ℝ := ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2
    ((n : ℝ) + m + 1 ≤ A1) ∧
    ((n : ℝ) * ((n : ℝ) + m + 1) ≤ A1) ∧
    ((k : ℝ) * ((n : ℝ) + m + 1) ≤ A1) ∧
    ((m : ℝ) * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2)) ≤ A2) ∧
    ((k : ℝ) * ((min k m : ℕ) : ℝ) ^ 2 * ((n : ℝ) + m + 1) ≤ 3 * A2) := by
  intro A1 A2
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn_lin_A1 : (n : ℝ) * ((n : ℝ) + m + 1) ≤ A1 := by dsimp only [A1]; nlinarith
  refine ⟨by dsimp only [A1]; nlinarith, hn_lin_A1,
    (mul_le_mul_of_nonneg_right hk_le_n (by positivity)).trans hn_lin_A1, ?_, ?_⟩
  · have h1 : (m : ℝ) * ((m : ℝ) + 2) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
    calc (m : ℝ) * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2))
        = (((n : ℝ) + 1) * ((k : ℝ) + 1)) * ((m : ℝ) * ((m : ℝ) + 2)) := by ring
      _ ≤ (((n : ℝ) + 1) * ((k : ℝ) + 1)) * ((m : ℝ) + 2) ^ 2 := mul_le_mul_of_nonneg_left h1 h2
      _ = A2 := rfl
  · have h1 := prop59_round_linear_le (m := m) hk_le
    have hmin_le : ((min k m : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
      have : min k m ≤ m + 2 := (min_le_right k m).trans (by omega)
      exact_mod_cast this
    have hsq : ((min k m : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (min k m)]
    have hkn : (k : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) * ((min k m : ℕ) : ℝ) ^ 2 ≤ A2 :=
      mul_le_mul hkn hsq (sq_nonneg _) (by positivity)
    dsimp only [A2] at h2 ⊢
    linarith only [h1, h2]

/-- Helper: logarithmic term bounds used by `prop59_total_time_le`. -/
private theorem prop59_log_terms_le {n m k wMax digW : ℕ} (hn_nk : n ≤ n * k)
    (hdig_r : (digW : ℝ) ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) * wMax + 2) + 1) :
    let L1 : ℝ := Real.log ((n : ℝ) * wMax + 2)
    let L2 : ℝ := Real.log ((n : ℝ) + 2)
    let B : ℝ := ((m : ℝ) + 1) * ((n : ℝ) * k + 2) * (L1 + L2)
    (0 ≤ B) ∧
    ((n : ℝ) * (L1 + 1) ≤ ((Real.log 2)⁻¹ + 1) * B) ∧
    (((n : ℝ) + 1) * (digW : ℝ) ≤ (2 * (Real.log 2)⁻¹ + 2) * B) ∧
    ((m : ℝ) * (((n : ℝ) * k + 2) * (L1 + L2)) ≤ B) := by
  intro L1 L2 B
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt hlog2_pos)
  have hL1_nn : 0 ≤ L1 := Real.log_nonneg (by
    have : (0 : ℝ) ≤ (n : ℝ) * wMax := by positivity
    linarith)
  have hL2_nn : 0 ≤ L2 := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hone_le_log : (1 : ℝ) ≤ (Real.log 2)⁻¹ * L2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hn_le_nk : (n : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast hn_nk
  have hn1_B0 : (n : ℝ) + 1 ≤ ((m : ℝ) + 1) * ((n : ℝ) * k + 2) := by
    have : (0 : ℝ) ≤ (m : ℝ) * ((n : ℝ) * k + 2) := by positivity
    linarith only [hn_le_nk, this]
  have hn_B0 : (n : ℝ) ≤ ((m : ℝ) + 1) * ((n : ℝ) * k + 2) := by linarith only [hn1_B0]
  refine ⟨by dsimp only [B]; positivity, ?_, ?_, ?_⟩
  · have h1 : L1 + 1 ≤ ((Real.log 2)⁻¹ + 1) * (L1 + L2) := by
      have : 0 ≤ (Real.log 2)⁻¹ * L1 := mul_nonneg hinv_nn hL1_nn
      linarith only [hone_le_log, hL2_nn, this]
    calc (n : ℝ) * (L1 + 1)
        ≤ (((m : ℝ) + 1) * ((n : ℝ) * k + 2)) * (((Real.log 2)⁻¹ + 1) * (L1 + L2)) :=
          mul_le_mul hn_B0 h1 (by positivity) (by positivity)
      _ = ((Real.log 2)⁻¹ + 1) * B := by dsimp only [B]; ring
  · have h1 : (digW : ℝ) ≤ (2 * (Real.log 2)⁻¹ + 2) * (L1 + L2) := by
      have h1a : 0 ≤ (Real.log 2)⁻¹ * L1 := mul_nonneg hinv_nn hL1_nn
      have h1b : 0 ≤ (Real.log 2)⁻¹ * L2 := mul_nonneg hinv_nn hL2_nn
      linarith only [hdig_r, hone_le_log, hL1_nn, hL2_nn, h1a, h1b]
    calc ((n : ℝ) + 1) * (digW : ℝ)
        ≤ (((m : ℝ) + 1) * ((n : ℝ) * k + 2)) * ((2 * (Real.log 2)⁻¹ + 2) * (L1 + L2)) :=
          mul_le_mul hn1_B0 h1 (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (Real.log 2)⁻¹ + 2) * B := by dsimp only [B]; ring
  · have hnn : (0 : ℝ) ≤ ((n : ℝ) * k + 2) * (L1 + L2) := by positivity
    calc (m : ℝ) * (((n : ℝ) * k + 2) * (L1 + L2))
        ≤ ((m : ℝ) + 1) * (((n : ℝ) * k + 2) * (L1 + L2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = B := by dsimp only [B]; ring

/-- Helper: algebraic comparison showing the total instruction bound of `glWeightedProgram_refines`
is bounded by the LHS of `exists_prop59_time_bound`. -/
private theorem prop59_total_time_le {n m k wMax digW cStep cOut : ℕ}
    {T_loop F_sum : ℝ}
    (hk_le : k ≤ n) (hn_nk : n ≤ n * k)
    (hdig_r : (digW : ℝ) ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) * wMax + 2) + 1)
    (hTloop : T_loop ≤
      (cStep : ℝ) * F_sum +
      ((cStep : ℝ) + 10) * ((n : ℝ) + m + 1) +
      (cStep : ℝ) * (n : ℝ) * (((n : ℝ) + m + 1) + (Real.log ((n : ℝ) * wMax + 2) + 1)) +
      (cStep : ℝ) * (m : ℝ) * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) +
        ((n : ℝ) * k + 2) * (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2))) +
      (cStep : ℝ) * (k : ℝ) *
        (((min k m : ℕ) : ℝ) ^ 2 * ((n : ℝ) + m + 1) + ((n : ℝ) + m + 1))) :
    ((58 * n + 22 * m + 120 : ℕ) : ℝ) + 4 +
        ((79 * n + 38 * (n + 1) * digW + 90 : ℕ) : ℝ) + 5 + T_loop + 2 +
        ((cOut * (n + 1) : ℕ) : ℝ) + 2 ≤
      (cStep : ℝ) * F_sum +
      (5 * (cStep : ℝ) + (cOut : ℝ) + 250) *
        (((n : ℝ) + m + 1) ^ 2 + ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2) +
      ((2 * (Real.log 2)⁻¹ + 2) * ((cStep : ℝ) + 40)) *
        (((m : ℝ) + 1) * ((n : ℝ) * k + 2) *
          (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2))) := by
  set L1 : ℝ := Real.log ((n : ℝ) * wMax + 2)
  set L2 : ℝ := Real.log ((n : ℝ) + 2)
  set A1 : ℝ := ((n : ℝ) + m + 1) ^ 2
  set A2 : ℝ := ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2
  set B : ℝ := ((m : ℝ) + 1) * ((n : ℝ) * k + 2) * (L1 + L2)
  obtain ⟨hlin_A1, hn_lin_A1, hk_lin_A1, hsafe_A2, hround_A2⟩ := prop59_poly_terms_le (m := m) hk_le
  obtain ⟨hB_nn, hlog_B, hdig_B, hm_B⟩ := prop59_log_terms_le (m := m) (wMax := wMax) hn_nk hdig_r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_nn : (0 : ℝ) ≤ (cStep : ℝ) := Nat.cast_nonneg _
  have hCout_nn : (0 : ℝ) ≤ (cOut : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hA1_nn : (0 : ℝ) ≤ A1 := sq_nonneg _
  have hA2_nn : (0 : ℝ) ≤ A2 := by dsimp only [A2]; positivity
  have hCout_A1 : (cOut : ℝ) * ((n : ℝ) + 1) ≤ (cOut : ℝ) * A1 :=
    mul_le_mul_of_nonneg_left (by linarith only [hlin_A1, hm_nn]) hCout_nn
  have hC_lin : (cStep : ℝ) * ((n : ℝ) + m + 1) ≤ (cStep : ℝ) * A1 :=
    mul_le_mul_of_nonneg_left hlin_A1 hC_nn
  have hC_nlin : (cStep : ℝ) * ((n : ℝ) * ((n : ℝ) + m + 1)) ≤ (cStep : ℝ) * A1 :=
    mul_le_mul_of_nonneg_left hn_lin_A1 hC_nn
  have hC_klin : (cStep : ℝ) * ((k : ℝ) * ((n : ℝ) + m + 1)) ≤ (cStep : ℝ) * A1 :=
    mul_le_mul_of_nonneg_left hk_lin_A1 hC_nn
  have hC_safe : (cStep : ℝ) * ((m : ℝ) * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2))) ≤
      (cStep : ℝ) * A2 := mul_le_mul_of_nonneg_left hsafe_A2 hC_nn
  have hC_round : (cStep : ℝ) * ((k : ℝ) * ((min k m : ℕ) : ℝ) ^ 2 * ((n : ℝ) + m + 1)) ≤
      (cStep : ℝ) * (3 * A2) := mul_le_mul_of_nonneg_left hround_A2 hC_nn
  have hC_log : (cStep : ℝ) * ((n : ℝ) * (L1 + 1)) ≤
      (cStep : ℝ) * (((Real.log 2)⁻¹ + 1) * B) := mul_le_mul_of_nonneg_left hlog_B hC_nn
  have hC_mB : (cStep : ℝ) * ((m : ℝ) * (((n : ℝ) * k + 2) * (L1 + L2))) ≤ (cStep : ℝ) * B :=
    mul_le_mul_of_nonneg_left hm_B hC_nn
  have hC_invB : (0 : ℝ) ≤ (cStep : ℝ) * ((Real.log 2)⁻¹ * B) := by positivity
  have hC_A1_nn : (0 : ℝ) ≤ (cStep : ℝ) * A1 := mul_nonneg hC_nn hA1_nn
  have hC_A2_nn : (0 : ℝ) ≤ (cStep : ℝ) * A2 := mul_nonneg hC_nn hA2_nn
  have hCout_A2_nn : (0 : ℝ) ≤ (cOut : ℝ) * A2 := mul_nonneg hCout_nn hA2_nn
  have h2B_nn : (0 : ℝ) ≤ (2 * (Real.log 2)⁻¹ + 2) * B := by positivity
  push_cast
  linarith only [hTloop, hCout_A1, hC_lin, hC_nlin, hC_klin, hC_safe, hC_round, hC_log, hC_mB,
    hdig_B, hC_invB, hC_A1_nn, hC_A2_nn, hCout_A2_nn, h2B_nn, hA1_nn, hA2_nn, hlin_A1, hn_nn, hm_nn]

/-- Helper: real-cast measure, edge, and log nonnegativity bounds for the initial state of
`lowerCapacities I`. -/
private theorem prop59_init_state_real_bounds (I : WeightedInstance) :
    (glwMeasure (Algorithm.initialWState (lowerCapacities I)) : ℝ) ≤ (I.n : ℝ) + I.m ∧
    (Algorithm.numEdges (Algorithm.initialWState (lowerCapacities I)).adj : ℝ) ≤ (I.m : ℝ) ∧
    0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) ∧
    0 ≤ Real.log ((I.n : ℝ) + 2) := by
  have hed0 : Algorithm.numEdges (Algorithm.initialWState (lowerCapacities I)).adj ≤ I.m :=
    numEdges_normalize_le (lowerCapacities I)
  have hμ0 : glwMeasure (Algorithm.initialWState (lowerCapacities I)) ≤ I.n + I.m := by
    unfold glwMeasure Algorithm.initialWState; rw [List.length_range]
    exact Nat.add_le_add_left hed0 _
  refine ⟨by exact_mod_cast hμ0, by exact_mod_cast hed0,
    Real.log_nonneg (by
      have : (0 : ℝ) ≤ (I.n : ℝ) * maxWeight I.terminalSet I.weight := by positivity
      linarith),
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) I.n])⟩

/-- Helper: upper-bound `T_loop` in `LoopTrace` using initial-state sizes `(I.n, I.m)`. -/
private theorem prop59_loopTrace_time_le {F : FlowOracle} {sub : WeightedSubroutines}
    {I : WeightedInstance} {S_end : Algorithm.GLWState} {T_loop : ℕ}
    {topM roundM ess split : List MinCostFlow.Instance}
    (htr : LoopTrace F sub (lowerCapacities I) (Algorithm.initialWState (lowerCapacities I)) S_end
      T_loop topM roundM ess split) :
    (T_loop : ℝ) ≤
      (sub.cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
        (roundM.map (timeBound F.K F.ε)).sum + (ess.map (timeBound F.K F.ε)).sum +
        (split.map (timeBound F.K F.ε)).sum) +
      ((sub.cStep : ℝ) + 10) * ((I.n : ℝ) + I.m + 1) +
      (sub.cStep : ℝ) * (I.n : ℝ) * (((I.n : ℝ) + I.m + 1) +
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
      (sub.cStep : ℝ) * (I.m : ℝ) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) +
      (sub.cStep : ℝ) * (I.terminals.length : ℝ) *
        (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) := by
  obtain ⟨hμ0_r, hed0_r, hL1, hL2⟩ := prop59_init_state_real_bounds I
  have hal0 : ((Algorithm.initialWState (lowerCapacities I)).alive.length : ℝ) = (I.n : ℝ) := by
    simp only [Algorithm.initialWState, List.length_range]; rfl
  have ht0 : ((Algorithm.initialWState (lowerCapacities I)).terminals.length : ℝ) =
      (I.terminals.length : ℝ) := rfl
  have h1 : ((sub.cStep : ℝ) + 10) *
      ((glwMeasure (Algorithm.initialWState (lowerCapacities I)) : ℝ) + 1) ≤
      ((sub.cStep : ℝ) + 10) * ((I.n : ℝ) + I.m + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (sub.cStep : ℝ) *
      (Algorithm.numEdges (Algorithm.initialWState (lowerCapacities I)).adj : ℝ) *
      (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) ≤
      (sub.cStep : ℝ) * (I.m : ℝ) * _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hed0_r (Nat.cast_nonneg _)) (by positivity)
  have hT' : (T_loop : ℝ) ≤
      (sub.cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
        (roundM.map (timeBound F.K F.ε)).sum + (ess.map (timeBound F.K F.ε)).sum +
        (split.map (timeBound F.K F.ε)).sum) +
      ((sub.cStep : ℝ) + 10) *
        ((glwMeasure (Algorithm.initialWState (lowerCapacities I)) : ℝ) + 1) +
      (sub.cStep : ℝ) * ((Algorithm.initialWState (lowerCapacities I)).alive.length : ℝ) *
        (((I.n : ℝ) + I.m + 1) +
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1)) +
      (sub.cStep : ℝ) *
        (Algorithm.numEdges (Algorithm.initialWState (lowerCapacities I)).adj : ℝ) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) +
      (sub.cStep : ℝ) * ((Algorithm.initialWState (lowerCapacities I)).terminals.length : ℝ) *
        (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) := htr.time_le
  rw [hal0, ht0] at hT'
  linarith only [hT', h1, h2]

/-- **Proposition 5.9** (modulo `WeightedSubroutines`): given word-RAM implementations of the
one-step routine and output writer meeting `WeightedSubroutines.IsValid F`, `glWeightedProgram`
witnesses `Proposition59Statement`. -/
theorem proposition_5_9_of_subroutines
    (hsub : ∀ F : FlowOracle, ∃ sub : WeightedSubroutines, sub.IsValid F) :
    Proposition59Statement := by
  intro hMCF
  obtain ⟨F⟩ := FlowOracle.ofStatement hMCF
  obtain ⟨sub, hsubV⟩ := hsub F
  let C₁ : ℝ := sub.cStep
  let C₂ : ℝ := 5 * (sub.cStep : ℝ) + (sub.cOut : ℝ) + 250
  let C₃ : ℝ := (2 * (Real.log 2)⁻¹ + 2) * ((sub.cStep : ℝ) + 40)
  obtain ⟨K', ε', hsubpoly⟩ := exists_prop59_time_bound (K := F.K) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    sub.cRound sub.cEss (by positivity) (by positivity) (by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) F.tendsto_ε
  refine ⟨mainRegs sub, glWeightedProgram sub, mainLogWidthMult sub, K', ε',
    ⟨by unfold mainLogWidthMult; omega, glWeightedProgram_isRandFree hsubV, hsubpoly.tendsto,
      ?_⟩⟩
  intro I hval hpos hsplit w hw_log _
  obtain ⟨S_end, t_run, T_loop, topM, roundM, ess, split, hexec, ⟨hout, ht_le, htr⟩⟩ :=
    glWeightedProgram_refines hsubV hval hpos hsplit hw_log
  refine ⟨S_end.part, t_run, ⟨hexec, ?_, ?_⟩⟩
  · exact ⟨flowMatchingOracle F, flowSplitAssignmentOracle F (flowEssentialOracle F),
      flowMatchingOracle_isMatchingOracle F,
      flowSplitAssignmentOracle_isSplitAssignmentOracle F
        (flowEssentialOracle_isEssentialListOracle F),
      hout⟩
  · have hk_le : I.terminals.length ≤ I.n := weightedInstance_k_le_n hval
    have hn_km : I.n ≤ I.terminals.length + I.m := weightedInstance_n_le_k_add_m hval hpos hsplit
    have hn_nk : I.n ≤ I.n * I.terminals.length := weightedInstance_n_le_n_mul_k hpos hsplit
    have hed0 : Algorithm.numEdges (Algorithm.initialWState (lowerCapacities I)).adj ≤ I.m :=
      numEdges_normalize_le (lowerCapacities I)
    have hμ0 : glwMeasure (Algorithm.initialWState (lowerCapacities I)) ≤ I.n + I.m := by
      unfold glwMeasure Algorithm.initialWState; rw [List.length_range]
      exact Nat.add_le_add_left hed0 _
    have hcalls : Prop59Calls sub.cRound sub.cEss I.n I.m I.terminals.length
        (maxWeight I.terminalSet I.weight) topM roundM ess split :=
      ⟨htr.topM_len.trans (by omega), htr.topM_size, htr.roundM_len, htr.roundM_size,
        htr.ess_len.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hed0))), htr.ess_size,
        htr.split_len.trans (by omega), htr.split_size⟩
    refine le_trans ?_ (hsubpoly.bound topM roundM ess split I.n I.m I.terminals.length
      (maxWeight I.terminalSet I.weight) hk_le hn_km hn_nk hcalls)
    have ht_r : (t_run : ℝ) ≤
        ((58 * I.n + 22 * I.m + 120 : ℕ) : ℝ) + 4 +
          ((79 * I.n + 38 * (I.n + 1) *
            Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 90 : ℕ) : ℝ) +
          5 + (T_loop : ℝ) + 2 + ((sub.cOut * (I.n + 1) : ℕ) : ℝ) + 2 := by
      exact_mod_cast ht_le
    exact ht_r.trans (prop59_total_time_le hk_le hn_nk
      (weightedInstance_numDigits_capBound_le_log I) (prop59_loopTrace_time_le htr))

end Papers.arxiv_2608_30945.RAM.Weighted

end
