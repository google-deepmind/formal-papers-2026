/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.HallLoopInner

import CslibFrontier.Computability.WordRAM.Call

/-!
# Word-RAM Hall-deficient set routine (`hallDeficientSetWith`)

Implements `Algorithm.GLWState.hallDeficientSetWith (ramMatchingOracle F)` on a `GLWState` held in
the `RAM.Weighted.HoldsState` layout:

1. Runs `hallInitCode` (`RAM/Matching/HallOps.lean`) to extract `S.nonterminals`, test whether any
   terminal has no pre-terminal in-neighbour (writing `[t]` immediately if so), and otherwise
   initialize `curD = S.terminals` and reserve `candD` while establishing `k ≤ edgeCount S.adj`.
2. If no singleton was found, runs up to `k` shrinking rounds (`hallShrink`), exiting early as soon
   as a round makes no change. Each inner step (`RAM/Matching/HallLoopInner.lean`) builds
   `D.eraseIdx i` via `buildCandCode`, calls `matchingRoutineCSR F`, and upon `none` copies `candD`
   back into `curD` via `copyArrayCode` and ends the round.

Main theorem `hallDeficientSetCode_spec`: outputs `D = S.hallDeficientSetWith (ramMatchingOracle F)`
as a word array, preserves `Weighted.HoldsState`, makes at most `(min k m) ^ 2` matching flow
calls (each on a duplicate-free subset of `S.terminals` of size at most `edgeCount S.adj`), and
runs in time `O(n + m + 1) + O(|calls| * (n + m + 1))` plus the sum of flow-call times.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow Papers.arxiv_2608_30945.RAM.Weighted HallReg

/-! ## Outer-loop and top-level program definitions -/

/-- One outer-loop shrinking round (`hallShrink`): scans indices `0..D.length - 1` and exits early
if no removal succeeds. -/
@[expose] def hallOuterStepCode (F : FlowOracle) : Code .standard (hallRegs F) :=
  .seq (.op (.const (hChanged F) 0))
    (.seq (.op (.const (hIdx F) 0))
      (.seq (.loop (.lt (hIdx F) (hDLen F)) (hallInnerStepCode F))
        (.branch (.eq (hChanged F) (hZero F))
          (.op (.copy (hRound F) (hK F)))
          (.op (.bin .add (hRound F) (hRound F) (hOne F))))))

/-- Complete word-RAM routine computing `S.hallDeficientSetWith (ramMatchingOracle F)` on a
`GLWState` held in `Weighted.HoldsState`. -/
@[expose] def hallDeficientSetCode (F : FlowOracle) : Code .standard (hallRegs F) :=
  .seq (hallInitCode.rename (initMap F))
    (.seq (.op (.const (hZero F) 0))
      (.seq (.op (.const (hOne F) 1))
        (.branch (.eq (hFoundSingle F) (hZero F))
          (.seq (.op (.const (hRound F) 0))
            (.seq (.loop (.lt (hRound F) (hK F)) (hallOuterStepCode F))
              (.seq (.op (.copy (hOutPtr F) (hCurPtr F)))
                (.op (.copy (hOutLen F) (hDLen F))))))
          (.op (.copy (hA F) (hA F))))))

/-- `hallDeficientSetCode F` contains no `rand` instruction. -/
theorem isRandFree_hallDeficientSetCode (F : FlowOracle) :
    (hallDeficientSetCode F).IsRandFree := by
  refine ⟨RAM.isRandFree_rename (initMap F) isRandFree_hallInitCode, trivial, trivial, ?_, trivial⟩
  refine ⟨trivial, ?_, trivial, trivial⟩
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  refine ⟨⟨RAM.isRandFree_rename (candMap F) isRandFree_buildCandCode, trivial,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      RAM.isRandFree_rename (matchMap F) (isRandFree_matchingRoutineCSR F),
      ⟨trivial, trivial⟩⟩,
    ⟨RAM.isRandFree_rename (copyMap F) isRandFree_copyArrayCode, trivial, trivial, trivial⟩,
    trivial⟩

/-! ## Postcondition -/

/-- Postcondition of `hallDeficientSetCode F`: writes
`D = S.hallDeficientSetWith (ramMatchingOracle F)` to `[hOutPtr, hOutPtr + D.length)` inside
`[fr, fr')`, preserves `Weighted.HoldsState`, and records the exact list `calls` of matching flow
instances solved. -/
structure HallSetPost (F : FlowOracle) (st ℓ capE fr winMax : ℕ) (S : Algorithm.GLWState)
    (mem₀ : ℕ → ℕ) (calls : List MinCostFlow.Instance) (y : Data (hallRegs F)) : Prop where
  /-- State pointer register is preserved. -/
  st_eq : y.regs (hSt F) = st
  /-- Output pointer lies at or above the input frontier. -/
  outPtr_ge : fr ≤ y.regs (hOutPtr F)
  /-- Output length equals `(S.hallDeficientSetWith (ramMatchingOracle F)).length`. -/
  outLen_eq : y.regs (hOutLen F) = (S.hallDeficientSetWith (ramMatchingOracle F)).length
  /-- Output array fits before the output frontier. -/
  outEnd_le : y.regs (hOutPtr F) + (S.hallDeficientSetWith (ramMatchingOracle F)).length ≤
    y.regs (hFr F)
  /-- Memory at `hOutPtr` holds `S.hallDeficientSetWith (ramMatchingOracle F)`. -/
  holds_out : Block.HoldsList (y.regs (hOutPtr F))
    (S.hallDeficientSetWith (ramMatchingOracle F)) y.mem
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ y.regs (hFr F)
  /-- Frontier grows by at most `4 * n + 1 + calls.length * winMax`. -/
  fr_le : y.regs (hFr F) ≤ fr + 4 * S.adj.length + 1 + calls.length * winMax
  /-- Memory strictly below `fr` is untouched. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above the output frontier is still `0`. -/
  zero_above : ∀ a, y.regs (hFr F) ≤ a → y.mem a = 0
  /-- Held `GLWState` is preserved at the new frontier. -/
  holdsState : HoldsState y.mem st ℓ capE (y.regs (hFr F)) S
  /-- At most `(min k m) ^ 2` matching flow calls are made. -/
  calls_length_le : calls.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2
  /-- Every flow call is a matching instance on `S.nonterminals` and a duplicate-free subset `D'`
  of `S.terminals` with `D'.length ≤ edgeCount S.adj`. -/
  calls_shape : ∀ I ∈ calls, ∃ D' : List ℕ,
    D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧ D'.length ≤ edgeCount S.adj ∧
      I = matchingFlowInstance S.adj S.nonterminals D'

/-- Every flow call recorded in `HallSetPost` satisfies `MatchingFlowSize I n m k` whenever
`S.nonterminals.length ≤ m`, `edgeCount S.adj ≤ m`, `S.adj.length ≤ n`, and
`S.terminals.length ≤ k`. -/
theorem HallSetPost.calls_matchingFlowSize {F : FlowOracle} {st ℓ capE fr winMax n m k : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {calls : List MinCostFlow.Instance}
    {y : Data (hallRegs F)} (hpost : HallSetPost F st ℓ capE fr winMax S mem₀ calls y)
    (hwf : StateWellFormed S)
    (hn : S.adj.length ≤ n) (hm : edgeCount S.adj ≤ m) (hk : S.terminals.length ≤ k)
    (hps_m : S.nonterminals.length ≤ m) :
    ∀ I ∈ calls, MatchingFlowSize I n m k := by
  intro I hI
  obtain ⟨D', hnd, hsub, hle_e, rfl⟩ := hpost.calls_shape I hI
  exact matchingFlowSize_of_hallCall hwf hn hm hk hps_m hsub hnd (le_trans hle_e hm)

/-! ## Outer-loop verification -/

/-- Per-call linear cost constant for `hallDeficientSetCode`. -/
private def hallPerCallCost (S : Algorithm.GLWState) : ℕ :=
  215 * S.adj.length + 90 * edgeCount S.adj + 330

/-- Fixed-point exit branch of `hallOuterLoop_spec`: when `hChanged = 0`, sets `hRound ← hK` and
exits the outer loop immediately with `(hallShrink ...)^[remR + 1] D = D`. -/
private theorem hallOuter_step_fixed (F : FlowOracle)
    {W st fr winMax remR usedCalls T1 : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ}
    {D : List ℕ} {calls1 : List MinCostFlow.Instance} {x y1 : Data (hallRegs F)}
    (hf0 : Fits W 0) (hc : (Cond.lt (hRound F) (hK F)).Holds x)
    (h1 : ExecWithin W (.loop (.lt (hIdx F) (hDLen F)) (hallInnerStepCode F))
      ((x.set (hChanged F) 0).set (hIdx F) 0) y1 T1)
    (h1inv : HallLoopInv F st fr winMax (usedCalls + calls1.length) S mem₀
      (hallShrink S (ramMatchingOracle F) D) y1)
    (hch0 : y1.regs (hChanged F) = 0) (hfix : hallShrink S (ramMatchingOracle F) D = D)
    (h1len : calls1.length ≤ D.length)
    (hbud : usedCalls + D.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (h1shape : ∀ I ∈ calls1, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
      D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D')
    (h1Time : (T1 : ℝ) ≤ (2 : ℕ) +
      (calls1.length : ℝ) * (210 * S.adj.length + 90 * edgeCount S.adj + 307 : ℕ) +
      (calls1.map (hallFlowCost F)).sum) :
    ∃ (y : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
      ExecWithin W (.loop (.lt (hRound F) (hK F)) (hallOuterStepCode F)) x y T ∧
      HallLoopInv F st fr winMax (usedCalls + calls.length) S mem₀
        ((hallShrink S (ramMatchingOracle F))^[remR + 1] D) y ∧
      usedCalls + calls.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2 ∧
      (∀ I ∈ calls, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
        D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D') ∧
      (T : ℝ) ≤ (11 : ℕ) + (calls.length : ℝ) * (hallPerCallCost S : ℕ) +
        (calls.map (hallFlowCost F)).sum := by
  have hbr : (Cond.eq (hChanged F) (hZero F)).Holds y1 := by
    simp only [Cond.holds_eq, hch0, h1inv.zero_eq]
  let y2 := y1.set (hRound F) (y1.regs (hK F))
  have h2ne' : ∀ r' : Fin (hallRegs F), r'.val ≠ 20 → y2.regs r' = y1.regs r' := fun r' hr' =>
    hallSetRegs_of_val_ne y1 (hRound F) r' _ hr'
  have hnc : ¬(Cond.lt (hRound F) (hK F)).Holds y2 := by
    rw [Cond.holds_lt, hallSetRegs_of_val_ne y1 (hRound F) (hK F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self]; exact lt_irrefl _
  have hiter : (hallShrink S (ramMatchingOracle F))^[remR + 1] D =
      hallShrink S (ramMatchingOracle F) D := by
    rw [hfix, hallShrink_fixed_iterate S (ramMatchingOracle F) hfix]
  have hstep_ex : ExecWithin (B := .standard) W (hallOuterStepCode F) x y2 (2 + (T1 + (1 + 1))) :=
    ((ExecWithin.const hf0).seq ((ExecWithin.const hf0).seq
      (h1.seq (ExecWithin.branch_pos hbr ExecWithin.copy)))).mono (by omega)
  have htime : ((2 + (T1 + (1 + 1)) + 2 + 2 : ℕ) : ℝ) ≤
      (11 : ℕ) + (calls1.length : ℝ) * (hallPerCallCost S : ℕ) +
        (calls1.map (hallFlowCost F)).sum := by
    have hpc : 210 * S.adj.length + 90 * edgeCount S.adj + 307 ≤ hallPerCallCost S := by
      unfold hallPerCallCost; omega
    have hmul : (calls1.length : ℝ) * ((210 * S.adj.length + 90 * edgeCount S.adj + 307 : ℕ) : ℝ) ≤
        (calls1.length : ℝ) * (hallPerCallCost S : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hpc) (Nat.cast_nonneg _)
    push_cast at hmul h1Time ⊢; linarith
  exact ⟨y2, 2 + (T1 + (1 + 1)) + 2 + 2, calls1,
    ExecWithin.loop_iter hc hstep_ex (ExecWithin.loop_exit hnc),
    hiter.symm ▸ h1inv.of_regs_mem_eq (fun r' hr' => h2ne' r' (by omega)) rfl,
    le_trans (Nat.add_le_add_left h1len usedCalls) hbud, h1shape, htime⟩

/-- Changed-round continuation helper for `hallOuterLoop_spec`: when `hChanged = 1`, increments
`hRound` and combines the current round with the inductive remainder `hrec`. -/
private theorem hallOuter_step_changed (F : FlowOracle)
    {W st fr winMax remR r usedCalls T1 T2 : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ}
    {D : List ℕ} {calls1 calls2 : List MinCostFlow.Instance} {x y1 y : Data (hallRegs F)}
    (hf0 : Fits W 0) (hf1 : Fits W (r + 1)) (hc : (Cond.lt (hRound F) (hK F)).Holds x)
    (h1 : ExecWithin W (.loop (.lt (hIdx F) (hDLen F)) (hallInnerStepCode F))
      ((x.set (hChanged F) 0).set (hIdx F) 0) y1 T1)
    (h1inv : HallLoopInv F st fr winMax (usedCalls + calls1.length) S mem₀
      (hallShrink S (ramMatchingOracle F) D) y1)
    (h1Round : y1.regs (hRound F) = r) (hch1 : y1.regs (hChanged F) = 1)
    (hcalls1_pos : 0 < calls1.length)
    (h1shape : ∀ I ∈ calls1, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
      D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D')
    (h1Time : (T1 : ℝ) ≤ (2 : ℕ) +
      (calls1.length : ℝ) * (210 * S.adj.length + 90 * edgeCount S.adj + 307 : ℕ) +
      (calls1.map (hallFlowCost F)).sum)
    (hrec : ExecWithin W (.loop (.lt (hRound F) (hK F)) (hallOuterStepCode F))
      (y1.set (hRound F) (r + 1)) y T2)
    (hrec_inv : HallLoopInv F st fr winMax (usedCalls + calls1.length + calls2.length) S mem₀
      ((hallShrink S (ramMatchingOracle F))^[remR] (hallShrink S (ramMatchingOracle F) D)) y)
    (hrec_bud : usedCalls + calls1.length + calls2.length ≤
      (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (hrec_shape : ∀ I ∈ calls2, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
      D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D')
    (hrec_time : (T2 : ℝ) ≤ (11 : ℕ) + (calls2.length : ℝ) * (hallPerCallCost S : ℕ) +
      (calls2.map (hallFlowCost F)).sum) :
    ∃ (y' : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
      ExecWithin W (.loop (.lt (hRound F) (hK F)) (hallOuterStepCode F)) x y' T ∧
      HallLoopInv F st fr winMax (usedCalls + calls.length) S mem₀
        ((hallShrink S (ramMatchingOracle F))^[remR + 1] D) y' ∧
      usedCalls + calls.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2 ∧
      (∀ I ∈ calls, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
        D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D') ∧
      (T : ℝ) ≤ (11 : ℕ) + (calls.length : ℝ) * (hallPerCallCost S : ℕ) +
        (calls.map (hallFlowCost F)).sum := by
  have hbr : ¬(Cond.eq (hChanged F) (hZero F)).Holds y1 := by
    simp only [Cond.holds_eq, hch1, h1inv.zero_eq]; exact Nat.one_ne_zero
  have h2 : ExecWithin (B := .standard) W (.op (.bin .add (hRound F) (hRound F) (hOne F)))
      y1 (y1.set (hRound F) (r + 1)) 1 := by
    simpa only [BinOp.eval, h1Round, h1inv.one_eq] using
      ExecWithin.bin (w := W) (f := .add) (d := hRound F) (i := hRound F) (j := hOne F)
        (x := y1) (by simpa only [BinOp.eval, h1Round, h1inv.one_eq] using hf1)
  have hstep_ex : ExecWithin (B := .standard) W (hallOuterStepCode F) x
      (y1.set (hRound F) (r + 1)) (2 + (T1 + (1 + 2))) :=
    ((ExecWithin.const hf0).seq ((ExecWithin.const hf0).seq
      (h1.seq (ExecWithin.branch_neg hbr h2)))).mono (by omega)
  have hiter : (hallShrink S (ramMatchingOracle F))^[remR] (hallShrink S (ramMatchingOracle F) D) =
      (hallShrink S (ramMatchingOracle F))^[remR + 1] D :=
    (Function.iterate_succ_apply _ remR D).symm
  have hadd : usedCalls + (calls1 ++ calls2).length = usedCalls + calls1.length + calls2.length :=
    by rw [List.length_append, Nat.add_assoc]
  have htime : ((2 + (T1 + (1 + 2)) + T2 + 2 : ℕ) : ℝ) ≤
      (11 : ℕ) + ((calls1 ++ calls2).length : ℝ) * (hallPerCallCost S : ℕ) +
        ((calls1 ++ calls2).map (hallFlowCost F)).sum := by
    have hc1_ge : (1 : ℝ) ≤ (calls1.length : ℝ) := by exact_mod_cast hcalls1_pos
    have hstep_per : ((210 * S.adj.length + 90 * edgeCount S.adj + 307 : ℕ) : ℝ) + 9 ≤
        (hallPerCallCost S : ℕ) := by
      have : (210 * S.adj.length + 90 * edgeCount S.adj + 307) + 9 ≤ hallPerCallCost S := by
        unfold hallPerCallCost; omega
      exact_mod_cast this
    have hle := mul_le_mul_of_nonneg_left hstep_per (Nat.cast_nonneg calls1.length)
    rw [List.length_append, List.map_append, List.sum_append]
    push_cast at hle h1Time hrec_time ⊢; nlinarith
  exact ⟨y, 2 + (T1 + (1 + 2)) + T2 + 2, calls1 ++ calls2, ExecWithin.loop_iter hc hstep_ex hrec,
    hiter ▸ hadd.symm ▸ hrec_inv, hadd.symm ▸ hrec_bud,
    fun J hJ => (List.mem_append.mp hJ).elim (h1shape J) (hrec_shape J), htime⟩

/-- Helper: executes the inner loop for one round of `hallOuterLoop_spec`. -/
private theorem hallOuter_run_inner (F : FlowOracle)
    {W st ℓ capE fr winMax r usedCalls : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ}
    {D : List ℕ} {x : Data (hallRegs F)}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (hk_le_m : S.terminals.length ≤ edgeCount S.adj) (hr : r < S.terminals.length)
    (hused : usedCalls ≤ r * S.terminals.length)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hxRound : x.regs (hRound F) = r) :
    usedCalls + D.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2 ∧
    ∃ (y1 : Data (hallRegs F)) (T1 : ℕ) (calls1 : List MinCostFlow.Instance),
      ExecWithin W (.loop (.lt (hIdx F) (hDLen F)) (hallInnerStepCode F))
        ((x.set (hChanged F) 0).set (hIdx F) 0) y1 T1 ∧
      HallInnerLoopPost F st fr winMax r D.length usedCalls S mem₀ D calls1 y1 ∧
      (T1 : ℝ) ≤ (2 : ℕ) +
        (calls1.length : ℝ) * (210 * S.adj.length + 90 * edgeCount S.adj + 307 : ℕ) +
        (calls1.map (hallFlowCost F)).sum := by
  have hmin_eq : min S.terminals.length (edgeCount S.adj) = S.terminals.length :=
    Nat.min_eq_left hk_le_m
  let x1 := x.set (hChanged F) 0
  let x2 := x1.set (hIdx F) 0
  have h2ne : ∀ r' : Fin (hallRegs F), r'.val ≠ 21 → r'.val ≠ 16 → x2.regs r' = x.regs r' :=
    fun r' h21 h16 => (hallSetRegs_of_val_ne x1 (hIdx F) r' _ h16).trans
      (hallSetRegs_of_val_ne x (hChanged F) r' _ h21)
  have hbud : usedCalls + D.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2 := by
    rw [hmin_eq, sq]
    have hmul := Nat.mul_le_mul_right S.terminals.length (show r + 1 ≤ S.terminals.length by omega)
    have hlin : r * S.terminals.length + S.terminals.length = (r + 1) * S.terminals.length := by
      ring
    have := hinv.dLen_le; omega
  refine ⟨hbud, hallInnerLoop_spec F hwf hstate hwin hfit_mem hfit_bits hk_le_m D.length 0 usedCalls
    x2 (zero_add _) hbud (hinv.of_regs_mem_eq (fun r' hr' => h2ne r' (by omega) (by omega)) rfl)
    (by simp only [x2, Data.set_regs, Function.update_self])
    ((h2ne _ (by dsimp only; omega) (by dsimp only; omega)).trans hxRound)
    (by rw [hallSetRegs_of_val_ne x1 (hIdx F) (hChanged F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self])
    (fun _ h => by omega)⟩

/-- Outer loop specification: iterates `hallShrink` up to `remR` rounds (stopping early upon a
fixed point), matching `(hallShrink S (ramMatchingOracle F))^[remR] D`. -/
private theorem hallOuterLoop_spec (F : FlowOracle)
    {W st ℓ capE fr winMax : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (hk_le_m : S.terminals.length ≤ edgeCount S.adj) :
    ∀ remR r usedCalls (D : List ℕ) (x : Data (hallRegs F)),
      r + remR = S.terminals.length →
      usedCalls ≤ r * S.terminals.length →
      HallLoopInv F st fr winMax usedCalls S mem₀ D x →
      x.regs (hRound F) = r →
      ∃ (y : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
        ExecWithin W (.loop (.lt (hRound F) (hK F)) (hallOuterStepCode F)) x y T ∧
        HallLoopInv F st fr winMax (usedCalls + calls.length) S mem₀
          ((hallShrink S (ramMatchingOracle F))^[remR] D) y ∧
        usedCalls + calls.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2 ∧
        (∀ I ∈ calls, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
          D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D') ∧
        (T : ℝ) ≤ (11 : ℕ) + (calls.length : ℝ) * (hallPerCallCost S : ℕ) +
          (calls.map (hallFlowCost F)).sum := by
  have hmin_eq : min S.terminals.length (edgeCount S.adj) = S.terminals.length :=
    Nat.min_eq_left hk_le_m
  intro remR; induction remR with
  | zero =>
    intro r usedCalls D x hrr hused hinv hxRound
    have hnc : ¬(Cond.lt (hRound F) (hK F)).Holds x := by
      simp only [Cond.holds_lt, hxRound, hinv.k_eq]; omega
    refine ⟨x, 2, [], ExecWithin.loop_exit hnc,
      by simpa only [List.length_nil, add_zero, Function.iterate_zero, id_eq] using hinv,
      by have hr : r = S.terminals.length := by omega
         rw [hr] at hused; simp only [List.length_nil, add_zero, hmin_eq, sq]; exact hused,
      (fun _ h => nomatch h), by
        simp only [List.length_nil, Nat.cast_zero, zero_mul, List.map_nil, List.sum_nil, add_zero]
        norm_num⟩
  | succ remR ih =>
    intro r usedCalls D x hrr hused hinv hxRound
    have hr : r < S.terminals.length := by omega
    have hc : (Cond.lt (hRound F) (hK F)).Holds x := by
      simp only [Cond.holds_lt, hxRound, hinv.k_eq]; exact hr
    have hf0 : Fits W 0 := fits_iff.mpr (by omega)
    obtain ⟨hbud, y1, T1, calls1, h1, ⟨h1inv, h1Round, h1ch, h1len, h1pos, h1shape⟩, h1Time⟩ :=
      hallOuter_run_inner F hwf hstate hwin hfit_mem hfit_bits hk_le_m hr hused hinv hxRound
    rcases h1ch with ⟨hch0, hfix⟩ | hch1
    · exact hallOuter_step_fixed F hf0 hc h1 h1inv hch0 hfix h1len hbud h1shape h1Time
    · have hused1 : usedCalls + calls1.length ≤ (r + 1) * S.terminals.length := by
        have hlin : r * S.terminals.length + S.terminals.length = (r + 1) * S.terminals.length :=
          by ring
        have := hinv.dLen_le; omega
      have h2inv' : HallLoopInv F st fr winMax (usedCalls + calls1.length) S mem₀
          (hallShrink S (ramMatchingOracle F) D) (y1.set (hRound F) (r + 1)) :=
        h1inv.of_regs_mem_eq
          (fun r' hr' => hallSetRegs_of_val_ne y1 (hRound F) r' _ (by dsimp only; omega)) rfl
      obtain ⟨y, T2, calls2, hrec, hrec_inv, hrec_bud, hrec_shape, hrec_time⟩ :=
        ih (r + 1) (usedCalls + calls1.length) (hallShrink S (ramMatchingOracle F) D)
          (y1.set (hRound F) (r + 1)) (by omega) hused1 h2inv'
          (by simp only [Data.set_regs, Function.update_self])
      have hf1 : Fits W (r + 1) := fits_iff.mpr (by have := hwf.terminals_length_le; omega)
      exact hallOuter_step_changed F hf0 hf1 hc h1 h1inv h1Round hch1 (h1pos hch1) h1shape h1Time
        hrec hrec_inv hrec_bud hrec_shape hrec_time

/-! ## Main specification -/

/-- Singleton-found branch of `hallDeficientSetCode_spec`: skips the shrinking loop and returns
`[t]` with zero flow calls. -/
private theorem hallDeficientSet_singleton (F : FlowOracle)
    {W st ℓ capE fr winMax t : ℕ} {S : Algorithm.GLWState} {x y1 : Data (hallRegs F)}
    (hwf : StateWellFormed S)
    (h1 : ExecWithin W (hallInitCode.rename (initMap F)) x y1
      (11 * S.alive.length + 11 * S.nonterminals.length + 7 * psDegSum S.adj S.nonterminals +
        20 * S.terminals.length + 50))
    (h1post : HallInitPost st ℓ capE fr S x.mem (y1.comap (initMap F)))
    (hf0 : Fits W 0) (hf1 : Fits W 1)
    (hfind_t : S.terminals.find? (fun u =>
      S.nonterminals.all (fun p => decide (u ∉ S.adj.getD p []))) = some t)
    (hfs1 : y1.regs (hFoundSingle F) = 1)
    (houtP : y1.regs (hOutPtr F) = fr + S.nonterminals.length + S.adj.length)
    (houtL : y1.regs (hOutLen F) = 1)
    (hfr1 : y1.regs (hFr F) = fr + S.nonterminals.length + S.adj.length + 1)
    (htH : Block.HoldsList (y1.regs (hOutPtr F)) [t] y1.mem) :
    ∃ (y : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
      ExecWithin W (hallDeficientSetCode F) x y T ∧
      HallSetPost F st ℓ capE fr winMax S x.mem calls y ∧
      (T : ℝ) ≤ (42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) +
        (calls.length : ℝ) * (215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) +
        (calls.map (hallFlowCost F)).sum := by
  have hps_le := nonterminals_length_le hwf
  have hk_le_n := hwf.terminals_length_le
  have hal_le := hwf.alive_length_le
  have hdeg_le := psDegSum_nonterminals_le hwf
  let y2a := y1.set (hZero F) 0
  let y2 := y2a.set (hOne F) 1
  have h2ne : ∀ r' : Fin (hallRegs F), r'.val ≠ 15 → r'.val ≠ 14 → y2.regs r' = y1.regs r' :=
    fun r' h15 h14 => (hallSetRegs_of_val_ne y2a (hOne F) r' _ h14).trans
      (hallSetRegs_of_val_ne y1 (hZero F) r' _ h15)
  have hbr : ¬(Cond.eq (hFoundSingle F) (hZero F)).Holds y2 := by
    rw [Cond.holds_eq, h2ne (hFoundSingle F) (by dsimp only; omega) (by dsimp only; omega),
      hallSetRegs_of_val_ne y2a (hOne F) (hZero F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self, hfs1]
    exact Nat.one_ne_zero
  let y := y2.set (hA F) (y2.regs (hA F))
  have hy1 : ∀ r' : Fin (hallRegs F), r'.val ≠ 17 → r'.val ≠ 15 → r'.val ≠ 14 →
      y.regs r' = y1.regs r' := fun r' h17 h15 h14 =>
    (hallSetRegs_of_val_ne y2 (hA F) r' _ h17).trans (h2ne r' h15 h14)
  have hD_eq := hallDeficientSetWith_of_some (M := ramMatchingOracle F) hfind_t
  have hyFr : y.regs (hFr F) = y1.regs (hFr F) :=
    hy1 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hyOutP : y.regs (hOutPtr F) = fr + S.nonterminals.length + S.adj.length :=
    (hy1 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans houtP
  have hyOutL : y.regs (hOutLen F) = 1 :=
    (hy1 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans houtL
  have hyFr_eq : y.regs (hFr F) = fr + S.nonterminals.length + S.adj.length + 1 := hyFr.trans hfr1
  have hfull : ExecWithin W (hallDeficientSetCode F) x y
      ((11 * S.alive.length + 11 * S.nonterminals.length + 7 * psDegSum S.adj S.nonterminals +
        20 * S.terminals.length + 50) + (2 + (1 + 2))) :=
    (h1.seq ((ExecWithin.const hf0).seq ((ExecWithin.const hf1).seq
      (ExecWithin.branch_neg hbr ExecWithin.copy)))).mono (by omega)
  refine ⟨y, _, [], hfull,
    ⟨(hy1 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
       h1post.st_eq,
     by rw [hyOutP]; omega, by rw [hD_eq, List.length_singleton]; exact hyOutL,
     by rw [hyOutP, hyFr_eq, hD_eq, List.length_singleton],
     by rw [hyOutP, hD_eq]; exact houtP ▸ htH,
     by rw [hyFr_eq]; omega, by rw [hyFr_eq]; omega, h1post.frame_below,
     fun a ha => h1post.zero_above a (hyFr ▸ ha), hyFr.symm ▸ h1post.holdsState,
     by simp only [List.length_nil, Nat.zero_le], fun _ h => nomatch h⟩, ?_⟩
  simp only [List.length_nil, Nat.cast_zero, zero_mul, List.map_nil, List.sum_nil, add_zero]
  exact_mod_cast (show (11 * S.alive.length + 11 * S.nonterminals.length +
      7 * psDegSum S.adj S.nonterminals + 20 * S.terminals.length + 50) + (2 + (1 + 2)) ≤
      42 * S.adj.length + 7 * edgeCount S.adj + 80 by omega)

/-- Builds the initial `HallLoopInv` on `S.terminals` from `HallInitPost` in the non-singleton
branch after setting `hZero ← 0`, `hOne ← 1`, and `hRound ← 0`. -/
private theorem hallInit_to_loopInv {F : FlowOracle} {st ℓ capE fr winMax : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {y1 : Data (hallRegs F)}
    (hwf : StateWellFormed S)
    (h1post : HallInitPost st ℓ capE fr S mem₀ (y1.comap (initMap F)))
    (hpsH : Block.HoldsList (y1.regs (hPsPtr F)) S.nonterminals y1.mem)
    (hcurP : y1.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length)
    (hdL : y1.regs (hDLen F) = S.terminals.length)
    (htermH : Block.HoldsList (y1.regs (hCurPtr F)) S.terminals y1.mem)
    (hcandP : y1.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (hfrEq : y1.regs (hFr F) =
      fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length) :
    HallLoopInv F st fr winMax 0 S mem₀ S.terminals
      (((y1.set (hZero F) 0).set (hOne F) 1).set (hRound F) 0) := by
  let y2a := y1.set (hZero F) 0
  let y2 := y2a.set (hOne F) 1
  let y3 := y2.set (hRound F) 0
  have h31 : ∀ r' : Fin (hallRegs F), r'.val ≠ 20 → r'.val ≠ 14 → r'.val ≠ 15 →
      y3.regs r' = y1.regs r' := fun r' h20 h14 h15 =>
    (hallSetRegs_of_val_ne y2 (hRound F) r' _ h20).trans
      ((hallSetRegs_of_val_ne y2a (hOne F) r' _ h14).trans
        (hallSetRegs_of_val_ne y1 (hZero F) r' _ h15))
  exact
    { st_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.st_eq
      n_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.n_eq
      off_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.off_eq
      edge_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.edge_eq
      k_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.k_eq
      psPtr_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.psPtr_eq
      psLen_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        h1post.psLen_eq
      curPtr_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans hcurP
      dLen_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
        hdL
      candPtr_eq := (h31 _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans hcandP
      one_eq := by
        rw [hallSetRegs_of_val_ne y2 (hRound F) (hOne F) _ (by dsimp only; omega),
          Data.set_regs, Function.update_self]
      zero_eq := by
        rw [hallSetRegs_of_val_ne y2 (hRound F) (hZero F) _ (by dsimp only; omega),
          hallSetRegs_of_val_ne y2a (hOne F) (hZero F) _ (by dsimp only; omega),
          Data.set_regs, Function.update_self]
      fr_ge := by
        rw [h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega), hfrEq]
      fr_le := by
        rw [h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega), hfrEq,
          zero_mul, add_zero]
      holds_ps := h1post.psPtr_eq ▸ hpsH
      holds_d := hcurP ▸ htermH
      frame_below := h1post.frame_below
      zero_above := fun a ha => h1post.zero_above a (by
        rwa [h31 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)] at ha)
      d_nodup := hwf.terminals_nodup
      d_sub := fun _ h => h
      dLen_le := le_refl _ }

/-- Helper: packages `HallSetPost` after copying `hCurPtr`/`hDLen` to `hOutPtr`/`hOutLen`. -/
private theorem hallDeficientSet_loop_post {F : FlowOracle} {st ℓ capE fr winMax : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {calls : List MinCostFlow.Instance}
    {y4 : Data (hallRegs F)} (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfind_none : S.terminals.find? (fun u =>
      S.nonterminals.all (fun p => decide (u ∉ S.adj.getD p []))) = none)
    (h4inv : HallLoopInv F st fr winMax (0 + calls.length) S mem₀
      ((hallShrink S (ramMatchingOracle F))^[S.terminals.length] S.terminals) y4)
    (h4bud : 0 + calls.length ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (h4shape : ∀ I ∈ calls, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
      D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D') :
    HallSetPost F st ℓ capE fr winMax S mem₀ calls
      ((y4.set (hOutPtr F) (y4.regs (hCurPtr F))).set (hOutLen F)
        ((y4.set (hOutPtr F) (y4.regs (hCurPtr F))).regs (hDLen F))) := by
  have hps_le := nonterminals_length_le hwf; have hk_le_n := hwf.terminals_length_le
  let y5 := y4.set (hOutPtr F) (y4.regs (hCurPtr F))
  let y := y5.set (hOutLen F) (y5.regs (hDLen F))
  have hyne : ∀ r' : Fin (hallRegs F), r'.val ≠ 11 → r'.val ≠ 12 → y.regs r' = y4.regs r' :=
    fun r' h11 h12 => (hallSetRegs_of_val_ne y5 (hOutLen F) r' _ h12).trans
      (hallSetRegs_of_val_ne y4 (hOutPtr F) r' _ h11)
  have hD_eq := hallDeficientSetWith_of_none (M := ramMatchingOracle F) hfind_none
  have hyOutP : y.regs (hOutPtr F) = fr + S.nonterminals.length + S.adj.length := by
    rw [hallSetRegs_of_val_ne y5 (hOutLen F) (hOutPtr F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self, h4inv.curPtr_eq]
  have hyOutL : y.regs (hOutLen F) = (S.hallDeficientSetWith (ramMatchingOracle F)).length := by
    rw [Data.set_regs, Function.update_self,
      hallSetRegs_of_val_ne y4 (hOutPtr F) (hDLen F) _ (by dsimp only; omega), h4inv.dLen_eq, hD_eq]
  have hyFr : y.regs (hFr F) = y4.regs (hFr F) :=
    hyne _ (by dsimp only; omega) (by dsimp only; omega)
  have hyFr_ge : fr ≤ y.regs (hFr F) := by rw [hyFr]; have := h4inv.fr_ge; omega
  have hyFr_le : y.regs (hFr F) ≤ fr + 4 * S.adj.length + 1 + calls.length * winMax := by
    rw [hyFr]; have := h4inv.fr_le; simp only [zero_add] at this; omega
  exact ⟨(hyne _ (by dsimp only; omega) (by dsimp only; omega)).trans h4inv.st_eq,
    by rw [hyOutP]; omega, hyOutL,
    by rw [hyOutP, hyFr, hD_eq]; have := h4inv.fr_ge; have := h4inv.dLen_le; omega,
    by rw [hyOutP, hD_eq]; exact h4inv.holds_d, hyFr_ge, hyFr_le, h4inv.frame_below,
    fun a ha => h4inv.zero_above a (hyFr ▸ ha),
    hstate.frame_above_fr hwf hyFr_ge h4inv.frame_below
      (fun a ha => h4inv.zero_above a (hyFr ▸ ha)),
    by simpa only [zero_add] using h4bud, h4shape⟩

/-- Non-singleton branch of `hallDeficientSetCode_spec`: initializes the shrinking loop, runs
`hallOuterLoop_spec`, writes `(hOutPtr, hOutLen)`, and packages `HallSetPost`. -/
private theorem hallDeficientSet_loop (F : FlowOracle)
    {W st ℓ capE fr winMax : ℕ} {S : Algorithm.GLWState} {x y1 : Data (hallRegs F)}
    (hwf : StateWellFormed S) (hstate : HoldsState x.mem st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (h1 : ExecWithin W (hallInitCode.rename (initMap F)) x y1
      (11 * S.alive.length + 11 * S.nonterminals.length + 7 * psDegSum S.adj S.nonterminals +
        20 * S.terminals.length + 50))
    (h1post : HallInitPost st ℓ capE fr S x.mem (y1.comap (initMap F)))
    (hf0 : Fits W 0) (hf1 : Fits W 1)
    (hfind_none : S.terminals.find? (fun u =>
      S.nonterminals.all (fun p => decide (u ∉ S.adj.getD p []))) = none)
    (hfs0 : y1.regs (hFoundSingle F) = 0)
    (hpsH : Block.HoldsList (y1.regs (hPsPtr F)) S.nonterminals y1.mem)
    (hcurP : y1.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length)
    (hdL : y1.regs (hDLen F) = S.terminals.length)
    (htermH : Block.HoldsList (y1.regs (hCurPtr F)) S.terminals y1.mem)
    (hcandP : y1.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (hfrEq : y1.regs (hFr F) =
      fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length)
    (hk_le_m : S.terminals.length ≤ edgeCount S.adj) :
    ∃ (y : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
      ExecWithin W (hallDeficientSetCode F) x y T ∧
      HallSetPost F st ℓ capE fr winMax S x.mem calls y ∧
      (T : ℝ) ≤ (42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) +
        (calls.length : ℝ) * (215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) +
        (calls.map (hallFlowCost F)).sum := by
  have hps_le := nonterminals_length_le hwf; have hk_le_n := hwf.terminals_length_le
  have hal_le := hwf.alive_length_le; have hdeg_le := psDegSum_nonterminals_le hwf
  let y2a := y1.set (hZero F) 0; let y2 := y2a.set (hOne F) 1; let y3 := y2.set (hRound F) 0
  have hbr : (Cond.eq (hFoundSingle F) (hZero F)).Holds y2 := by
    rw [Cond.holds_eq,
      (hallSetRegs_of_val_ne y2a (hOne F) (hFoundSingle F) _ (by dsimp only; omega)).trans
        (hallSetRegs_of_val_ne y1 (hZero F) (hFoundSingle F) _ (by dsimp only; omega)),
      hallSetRegs_of_val_ne y2a (hOne F) (hZero F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self, hfs0]
  have h3inv := hallInit_to_loopInv (winMax := winMax) hwf h1post hpsH hcurP hdL htermH hcandP hfrEq
  obtain ⟨y4, T4, calls, h4, h4inv, h4bud, h4shape, h4Time⟩ :=
    hallOuterLoop_spec F hwf hstate hwin hfit_mem hfit_bits hk_le_m S.terminals.length 0 0
      S.terminals y3 (zero_add _) (by omega) h3inv
      (by simp only [y3, Data.set_regs, Function.update_self])
  let y5 := y4.set (hOutPtr F) (y4.regs (hCurPtr F))
  let y := y5.set (hOutLen F) (y5.regs (hDLen F))
  have hfull : ExecWithin W (hallDeficientSetCode F) x y
      ((11 * S.alive.length + 11 * S.nonterminals.length + 7 * psDegSum S.adj S.nonterminals +
        20 * S.terminals.length + 50) + (2 + (1 + (T4 + 2) + 1))) :=
    (h1.seq ((ExecWithin.const hf0).seq ((ExecWithin.const hf1).seq
      (ExecWithin.branch_pos hbr ((ExecWithin.const hf0).seq
        (h4.seq (ExecWithin.copy.seq ExecWithin.copy))))))).mono (by omega)
  have htime : (((11 * S.alive.length + 11 * S.nonterminals.length +
      7 * psDegSum S.adj S.nonterminals + 20 * S.terminals.length + 50) +
      (2 + (1 + (T4 + 2) + 1)) : ℕ) : ℝ) ≤
      (42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) +
        (calls.length : ℝ) * (215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) +
        (calls.map (hallFlowCost F)).sum := by
    have hbaseR : (((11 * S.alive.length + 11 * S.nonterminals.length +
        7 * psDegSum S.adj S.nonterminals + 20 * S.terminals.length + 50) + 6 + 11 : ℕ) : ℝ) ≤
        (42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) := by
      exact_mod_cast (show _ ≤ _ by omega)
    dsimp only [hallPerCallCost] at h4Time; push_cast at hbaseR h4Time ⊢; linarith
  exact ⟨y, _, calls, hfull,
    hallDeficientSet_loop_post hwf hstate hfind_none h4inv h4bud h4shape, htime⟩

/-- Specification of `hallDeficientSetCode F`: computes
`S.hallDeficientSetWith (ramMatchingOracle F)` from a `GLWState` held in `Weighted.HoldsState`,
making at most `(min k m) ^ 2` matching flow calls in `O(n + m + 1) + O(|calls| * (n + m + 1))`
plus the sum of flow-call times. -/
theorem hallDeficientSetCode_spec (F : FlowOracle) {W st ℓ capE fr winMax : ℕ}
    {S : Algorithm.GLWState} {x : Data (hallRegs F)}
    (hxSt : x.regs (hSt F) = st) (hxFr : x.regs (hFr F) = fr)
    (hwf : StateWellFormed S) (hstate : HoldsState x.mem st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W) :
    ∃ (y : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
      ExecWithin W (hallDeficientSetCode F) x y T ∧
      HallSetPost F st ℓ capE fr winMax S x.mem calls y ∧
      (T : ℝ) ≤ (42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) +
        (calls.length : ℝ) * (215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) +
        (calls.map fun I =>
          (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1)).sum := by
  have hps_le := nonterminals_length_le hwf
  have hk_le_n := hwf.terminals_length_le
  have hinit_fit : fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + 2 <
      2 ^ W := by omega
  obtain ⟨y1, h1, h1post, _⟩ := ExecWithin.rename_post (initMap_injective F)
    (Q := HallInitPost st ℓ capE fr S x.mem)
    (hallInitCode_spec (w := W) (x := x.comap (initMap F))
      (by simp only [Data.comap_regs, initMap]; exact hxSt)
      (by simp only [Data.comap_regs, initMap]; exact hxFr)
      hwf hstate hinit_fit)
  have hf0 : Fits W 0 := fits_iff.mpr (by omega)
  have hf1 : Fits W 1 := fits_iff.mpr (by omega)
  have hfc : hallFlowCost F = fun I =>
      (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) :=
    funext (hallFlowCost_eq F)
  rcases h1post.outcome with
      ⟨t, hfind_t, hfs1, houtP, houtL, hfr1, htH⟩ |
      ⟨hfind_none, hfs0, hpsH, hcurP, hdL, htermH, hcandP, hfrEq, hk_le_m⟩
  · simpa only [hfc] using
      hallDeficientSet_singleton F (winMax := winMax) hwf h1 h1post hf0 hf1
        hfind_t hfs1 houtP houtL hfr1 htH
  · simpa only [hfc] using
      hallDeficientSet_loop F hwf hstate hwin hfit_mem hfit_bits h1 h1post hf0 hf1
        hfind_none hfs0 hpsH hcurP hdL htermH hcandP hfrEq hk_le_m

end Papers.arxiv_2608_30945.RAM.Matching

end
