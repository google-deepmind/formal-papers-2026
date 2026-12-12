/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Step.CaseAlive
public import Papers.arxiv_2608_30945.RAM.Weighted.Output

import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.Step.CaseRound
import Papers.arxiv_2608_30945.RAM.Step.CaseSafe

/-!
# Full `WeightedSubroutines` bundle for Algorithm 4 on the word RAM

Combines the four per-operation specifications (`stepCode_case_removeTerm`,
`stepCode_case_contract`, `stepCode_case_safeEdge`, `stepCode_case_roundRemove`) into the unified
step specification `stepCode_spec`, and assembles the complete `WeightedSubroutines` bundle
`weightedSubroutines F C` together with `weightedSubroutines_isValid` (combining `stepCode F C`
with `Weighted.writePartCode`).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM MinCostFlow
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Weighted
open StepReg

/-! ## Unified resource constants for `stepCode F C` -/

/-- Unified per-step time constant dominating all four operations of `stepCode F C`. -/
@[expose] def stepCStep (F : FlowOracle) (C : StepCallees) : ℕ :=
  57 * flowCallConst F + 950 + C.safeEdge.cTime + C.hallSet.cTime

/-- Unified `RoundAndRemove` matching-call multiplier (`C.hallSet.cCalls + 1`). -/
@[expose] def stepCRound (C : StepCallees) : ℕ :=
  C.hallSet.cCalls + 1

/-- Unified safe-edge essential-terminal call multiplier (`C.safeEdge.cEss`). -/
@[expose] def stepCEss (C : StepCallees) : ℕ :=
  C.safeEdge.cEss

/-- Unified per-step frontier growth constant `cFr`. -/
@[expose] def stepCFr (C : StepCallees) : ℕ :=
  7 + C.safeEdge.cFr + C.hallSet.cFr

/-- Unified per-step frontier growth degree `dFr`. -/
@[expose] def stepDFr (F : FlowOracle) (C : StepCallees) : ℕ :=
  max (max (F.c * 7) 2) (max C.safeEdge.dFr C.hallSet.dFr)

/-! ## Unified one-step specification (`stepCode_spec`) -/

/-- The unified frontier budget `stepCFr C * (L + 1) ^ stepDFr F C` dominates the per-branch
frontier bounds for safe-edge removal, round-and-remove, and leaf contraction. -/
private theorem stepFrontier_bounds (F : FlowOracle) (C : StepCallees) {L : ℕ} (hL3 : 3 ≤ L) :
    3 * (L + 1) ^ (F.c * 7) + C.safeEdge.cFr * (L + 1) ^ C.safeEdge.dFr ≤
      stepCFr C * (L + 1) ^ stepDFr F C ∧
    7 * (L + 1) ^ (F.c * 7) + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr ≤
      stepCFr C * (L + 1) ^ stepDFr F C ∧
    2 + 5 * L ^ 2 ≤ stepCFr C * (L + 1) ^ stepDFr F C := by
  have hpow2 : (L + 1) ^ 2 ≤ (L + 1) ^ stepDFr F C :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [stepDFr]; omega)
  have hpowM : (L + 1) ^ (F.c * 7) ≤ (L + 1) ^ stepDFr F C :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [stepDFr]; omega)
  have hpowSafe : (L + 1) ^ C.safeEdge.dFr ≤ (L + 1) ^ stepDFr F C :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [stepDFr]; omega)
  have hpowHall : (L + 1) ^ C.hallSet.dFr ≤ (L + 1) ^ stepDFr F C :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [stepDFr]; omega)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left 3 hpowM
    have h2 := Nat.mul_le_mul_left C.safeEdge.cFr hpowSafe
    have h3 : (3 + C.safeEdge.cFr) * (L + 1) ^ stepDFr F C ≤
        stepCFr C * (L + 1) ^ stepDFr F C :=
      Nat.mul_le_mul_right _ (by dsimp only [stepCFr]; omega)
    have h4 : (3 + C.safeEdge.cFr) * (L + 1) ^ stepDFr F C =
        3 * (L + 1) ^ stepDFr F C + C.safeEdge.cFr * (L + 1) ^ stepDFr F C := by ring
    omega
  · have h1 := Nat.mul_le_mul_left 7 hpowM
    have h2 := Nat.mul_le_mul_left C.hallSet.cFr hpowHall
    have h3 : (7 + C.hallSet.cFr) * (L + 1) ^ stepDFr F C ≤
        stepCFr C * (L + 1) ^ stepDFr F C :=
      Nat.mul_le_mul_right _ (by dsimp only [stepCFr]; omega)
    have h4 : (7 + C.hallSet.cFr) * (L + 1) ^ stepDFr F C =
        7 * (L + 1) ^ stepDFr F C + C.hallSet.cFr * (L + 1) ^ stepDFr F C := by ring
    omega
  · have h1 : 2 + 5 * L ^ 2 ≤ 7 * (L + 1) ^ 2 := by nlinarith only [hL3]
    have h2 := Nat.mul_le_mul_left 7 hpow2
    have h3 : 7 * (L + 1) ^ stepDFr F C ≤ stepCFr C * (L + 1) ^ stepDFr F C :=
      Nat.mul_le_mul_right _ (by dsimp only [stepCFr]; omega)
    omega

/-- Unified specification of `stepCode F C` on any held non-empty valid state meeting
`WeightedSubroutines.IsValid.step_spec`. -/
theorem stepCode_spec (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr L : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight)
    (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcaps : ∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hbits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hfitL : Fits w (2 ^ ℓ))
    (hwin : fr + stepCFr C * (L + 1) ^ stepDFr F C < 2 ^ w) :
    ∃ y S' fr' T topM roundM ess split,
      ExecWithin w (stepCode F C) x y T ∧
      StepCodePost F C I st ℓ fr fr' (fr + stepCFr C * (L + 1) ^ stepDFr F C)
        (stepCStep F C) (stepCRound C) (stepCEss C) T S S' topM roundM ess split y := by
  obtain ⟨hfrSafe, hfrHall, hfrCon⟩ := stepFrontier_bounds F C (by omega : 3 ≤ L)
  cases hcap : S.capacities.findIdx? (· = 0) with
  | some i =>
    obtain ⟨y, T, hExec, hPost⟩ :=
      stepCode_case_removeTerm F C (w := w) (cStep := stepCStep F C) (cRound := stepCRound C)
        (cEss := stepCEss C) hval hinv halive hedges hcap (by dsimp only [stepCStep]; omega) hS
        hrSt hrFr (fits_iff.mpr (by omega))
    exact ⟨y, S.removeTerminal i, fr, T, [], [], [], [], hExec,
      ⟨hPost.holdsState, hPost.regs_rSt_eq, hPost.regs_rFr_eq, le_rfl, Nat.le_add_right _ _,
        hPost.account⟩⟩
  | none =>
    cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
    | some p =>
      obtain ⟨y, fr', T, hExec, hPost⟩ :=
        stepCode_case_contract F C (w := w) (cStep := stepCStep F C) (cRound := stepCRound C)
          (cEss := stepCEss C) hval hinv halive hedges hcaps hbits hcap hleaf
          (by dsimp only [stepCStep]; omega) hS hrSt hrFr hfitL (fits_iff.mpr (by omega))
      exact ⟨y, S.contract p ((S.adj.getD p []).headD 0), fr', T, [], [], [], [], hExec,
        ⟨hPost.holdsState, hPost.regs_rSt_eq, hPost.regs_rFr_eq, hPost.fr_ge,
          by have := hPost.fr_le; omega, hPost.account⟩⟩
    | none =>
      cases hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals with
      | some M =>
        obtain ⟨y, S', fr', T, topM, ess, split, hExec, hPost⟩ :=
          stepCode_case_safeEdge F C hC (w := w) (cStep := stepCStep F C) (cRound := stepCRound C)
            (cEss := stepCEss C) hval hpos hsplit hinv halive hedges hcaps hL_ge hbits hcap hleaf
            hmatch hS hrSt hrFr hfitL (by omega) (by dsimp only [stepCStep]; omega) le_rfl
        exact ⟨y, S', fr', T, topM, [], ess, split, hExec,
          ⟨hPost.holdsState, hPost.regs_rSt_eq, hPost.regs_rFr_eq, hPost.fr_ge,
            by have := hPost.fr_le; omega, hPost.account⟩⟩
      | none =>
        obtain ⟨y, S', fr', T, topM, roundM, hExec, hPost⟩ :=
          stepCode_case_roundRemove F C hC (w := w) (cStep := stepCStep F C)
            (cRound := stepCRound C) (cEss := stepCEss C) hval hpos hinv halive hedges hL_ge hcap
            hleaf hmatch hS hrSt hrFr (by omega) (by dsimp only [stepCStep]; omega) le_rfl
        exact ⟨y, S', fr', T, topM, roundM, [], [], hExec,
          ⟨hPost.holdsState, hPost.regs_rSt_eq, hPost.regs_rFr_eq, hPost.fr_ge,
            by have := hPost.fr_le; omega, hPost.account⟩⟩

/-! ## Complete `WeightedSubroutines` bundle -/

/-- Complete `WeightedSubroutines` bundle for Algorithm 4 on the word RAM, pairing `stepCode F C`
with `Weighted.writePartCode`. -/
@[expose] def weightedSubroutines (F : FlowOracle) (C : StepCallees) : WeightedSubroutines where
  stepRegs := stepRegs F C
  stepSt := rSt F C
  stepFr := rFr F C
  stepCode := stepCode F C
  cStep := stepCStep F C
  cRound := stepCRound C
  cEss := stepCEss C
  cFr := stepCFr C
  dFr := stepDFr F C
  outRegs := 9
  outSt := OutReg.rSt
  outFr := OutReg.rFr
  outAddr := OutReg.rOut
  outCode := writePartCode
  cOut := 10

/-- `weightedSubroutines F C` meets `WeightedSubroutines.IsValid F` whenever the callees `C` meet
`StepCalleesSpec F C`. -/
theorem weightedSubroutines_isValid (F : FlowOracle) (C : StepCallees)
    (hC : StepCalleesSpec F C) : (weightedSubroutines F C).IsValid F where
  stepSt_ne_fr := rSt_ne_rFr F C
  step_isRandFree := isRandFree_stepCode hC.safeEdge_spec.isRandFree hC.hallSet_spec.isRandFree
  step_spec := fun hval hpos hsplit hinv halive hedges hcaps hL_ge hbits hS hrSt hrFr hfitL hwin =>
    let ⟨y, S', fr', T, topM, roundM, ess, split, hExec, hPost⟩ :=
      stepCode_spec F C hC hval hpos hsplit hinv halive hedges hcaps hL_ge hbits hS hrSt hrFr
        hfitL hwin
    ⟨y, S', fr', T, topM, roundM, ess, split, hExec,
      ⟨hPost.holdsState, hPost.regs_rSt_eq, hPost.regs_rFr_eq, hPost.fr_ge, hPost.fr_le,
        hPost.account⟩⟩
  outSt_ne_fr := by dsimp only [weightedSubroutines]; decide
  out_isRandFree := isRandFree_writePartCode
  out_spec := fun hinv hS hrSt hrFr hfit => writePartCode_spec hinv hS hrSt hrFr hfit

end Papers.arxiv_2608_30945.RAM.Step

end
