/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.RAM.Lib.NumBasic
public import Papers.arxiv_2608_30945.RAM.Lib.NumSum
public import Papers.arxiv_2608_30945.RAM.Weighted.CapSimDefs
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Papers.arxiv_2608_30945.Bridge.LiveGraph
import Papers.arxiv_2608_30945.RAM.Weighted.CapSim
import Papers.arxiv_2608_30945.Statement.Main

/-!
# Initial capacity clamping for Algorithm 4 on the word RAM

In `Proposition59Statement`, terminal capacities `c_t` in the input `I` may be arbitrarily larger
than the total non-terminal weight `W = ∑_{v ∈ V \ T} w_v ≤ n · w_max`, whereas the target time
bound depends only on `n, k, m` and `log(n w_max + 2)`.

This file implements `capInitCode`, which transforms `HoldsState` for `Algorithm.initialWState I`
into `HoldsState` for `Algorithm.initialWState (lowerCapacities I)` (`RAM/Weighted/CapSim.lean`,
replacing every terminal capacity `c_t` by `min c_t (W + 1)`):

1. **Capacity-bound preservation:** proves `capacities_le_of_stepWith` (no step of
   `Algorithm.GLWState.stepWith` ever increases any terminal capacity) and
   `initialWState_wellFormed`.
2. **Word-RAM routine (`capInitCode`):** given `HoldsState` for `Algorithm.initialWState I`,
   collects the non-terminal weight pointers at the frontier, appends the constant `1`, sums them
   via `RAM.Lib.SumNums` to obtain `W + 1`, and replaces each `capPtr[i]` with
   `min(capPtr[i], ptrW)` via `RAM.Lib.MinAddr`, producing `HoldsState` for
   `Algorithm.initialWState (lowerCapacities I)` in
   `O((n + k + 1) * (numDigits ℓ (W + 1) + 1))` instructions, independent of the limb lengths of the
   original capacities.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM

/-! ## Non-terminal list and capacity-bound preservation -/

/-- List of non-terminal vertex indices `0, …, n - 1` of `I`. -/
@[expose] def nontermList (I : WeightedInstance) : List ℕ :=
  (List.range I.n).filter (· ∉ I.terminals)

/-- Total weight `W = ∑_{v ∈ V \ T} w_v` of the non-terminals of `I`. -/
@[expose] def nontermWeightSum (I : WeightedInstance) : ℕ :=
  ((nontermList I).map fun v => I.weights.getD v 0).sum

/-- `nontermWeightSum I` equals `liveWeight (Algorithm.initialWState I)`. -/
theorem nontermWeightSum_eq_liveWeight (I : WeightedInstance) :
    nontermWeightSum I = liveWeight (Algorithm.initialWState I) :=
  rfl

/-- Helper: every entry of `l.eraseIdx i` belongs to `l`. -/
private theorem mem_of_mem_eraseIdx {α : Type*} {l : List α} {i : ℕ} {x : α}
    (hx : x ∈ l.eraseIdx i) : x ∈ l := by
  induction l generalizing i with
  | nil => simp only [List.eraseIdx_nil, List.not_mem_nil] at hx
  | cons a t ih =>
    cases i with
    | zero => exact List.mem_cons_of_mem a hx
    | succ i =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih ht)

/-- Helper: every entry of `l.modify i f` is either `f y` for some `y ∈ l` or belongs to `l`. -/
private theorem mem_of_mem_modify {α : Type*} {l : List α} {i : ℕ} {f : α → α} {x : α}
    (hx : x ∈ l.modify i f) : (∃ y ∈ l, x = f y) ∨ x ∈ l := by
  induction l generalizing i with
  | nil => simp only [List.modify_nil, List.not_mem_nil] at hx
  | cons a t ih =>
    cases i with
    | zero =>
      dsimp only [List.modify] at hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
      · exact Or.inr (List.mem_cons_of_mem a ht)
    | succ i =>
      dsimp only [List.modify] at hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Or.inr List.mem_cons_self
      · rcases ih ht with ⟨y, hy, rfl⟩ | hmem
        · exact Or.inl ⟨y, List.mem_cons_of_mem a hy, rfl⟩
        · exact Or.inr (List.mem_cons_of_mem a hmem)

/-- Removing a safe edge leaves all terminal capacities unchanged. -/
private theorem capacities_le_of_removeSafeEdgeWith {S S' : Algorithm.GLWState} {B : ℕ}
    {A : Algorithm.SplitAssignmentOracle} {matching : List (ℕ × ℕ)}
    (hcap : ∀ c ∈ S.capacities, c ≤ B)
    (hstep : S.removeSafeEdgeWith A matching = some S') :
    ∀ c ∈ S'.capacities, c ≤ B := by
  unfold Algorithm.GLWState.removeSafeEdgeWith at hstep
  cases hsec : Algorithm.secondaryEdges S.adj matching with
  | none => rw [hsec] at hstep; cases hstep
  | some E =>
    rw [hsec] at hstep; simp only [Option.bind_eq_bind] at hstep; dsimp only [Option.bind] at hstep
    cases hA : A S (S.criticalityCost E) with
    | none => rw [hA] at hstep; cases hstep
    | some α =>
      rw [hA] at hstep; dsimp only [Option.bind] at hstep
      cases hfind : E.find? _ with
      | none => rw [hfind] at hstep; cases hstep
      | some e =>
        rw [hfind] at hstep; dsimp only [Option.bind] at hstep; cases hstep; exact hcap

/-- No step of `Algorithm.GLWState.stepWith` ever increases any terminal capacity. -/
theorem capacities_le_of_stepWith {S S' : Algorithm.GLWState} {B : ℕ}
    {M : Algorithm.MatchingOracle} {A : Algorithm.SplitAssignmentOracle}
    (hcap : ∀ c ∈ S.capacities, c ≤ B)
    (hstep : S.stepWith M A = some S') :
    ∀ c ∈ S'.capacities, c ≤ B := by
  unfold Algorithm.GLWState.stepWith at hstep
  split_ifs at hstep with hempty
  · cases hstep; exact hcap
  · cases hzero : S.capacities.findIdx? (· = 0) with
    | some i =>
      rw [hzero] at hstep; cases hstep
      intro c hc; exact hcap c (mem_of_mem_eraseIdx hc)
    | none =>
      rw [hzero] at hstep
      cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | some p =>
        rw [hleaf] at hstep; cases hstep
        intro c hc; dsimp only [Algorithm.GLWState.contract] at hc
        rcases mem_of_mem_modify hc with ⟨y, hy, rfl⟩ | hmem
        · exact (Nat.sub_le y _).trans (hcap y hy)
        · exact hcap c hmem
      | none =>
        rw [hleaf] at hstep
        cases hM : M S.adj S.nonterminals S.terminals with
        | some matching =>
          rw [hM] at hstep; exact capacities_le_of_removeSafeEdgeWith hcap hstep
        | none =>
          rw [hM] at hstep
          unfold Algorithm.GLWState.roundAndRemoveWith at hstep; dsimp only [Option.bind] at hstep
          set D := S.hallDeficientSetWith M
          set pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
          cases hM2 : M S.adj pts (D.erase (D.headD 0)) with
          | none => rw [hM2] at hstep; cases hstep
          | some _ =>
            rw [hM2] at hstep; cases hstep; intro c hc
            obtain ⟨tc, htc, rfl⟩ := List.mem_map.mp hc
            exact hcap tc.2 (List.of_mem_zip (List.mem_filter.mp htc).left).right

/-- Every non-terminal weight of `I` is at most `nontermWeightSum I`. -/
theorem nonterm_weight_le_sum {I : WeightedInstance} {v : ℕ} (hv : v ∈ nontermList I) :
    I.weights.getD v 0 ≤ nontermWeightSum I :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun u => I.weights.getD u 0) hv)

/-! ## Word-RAM routine `capInitCode` -/

namespace CapReg

/-- State base address `st` (preserved). -/
abbrev rSt : Fin 28 := 16
/-- Frontier address `fr` (updated to `fr'`). -/
abbrev rFr : Fin 28 := 17
/-- Vertex count `n`. -/
abbrev rN : Fin 28 := 18
/-- Terminal count `k`. -/
abbrev rK : Fin 28 := 19
/-- Limb width `ℓ`. -/
abbrev rLW : Fin 28 := 20
/-- Pointer to the computed sum `W = nontermWeightSum I`. -/
abbrev rPtrW : Fin 28 := 21
/-- Loop index. -/
abbrev rI : Fin 28 := 22
/-- Non-terminal count. -/
abbrev rCnt : Fin 28 := 23
/-- Base pointer 1 (`isTermBase` / `capPtrBase`). -/
abbrev rB1 : Fin 28 := 24
/-- Base pointer 2 (`wtPtrBase`). -/
abbrev rB2 : Fin 28 := 25
/-- Scratch register 1. -/
abbrev rT1 : Fin 28 := 26
/-- Scratch register 2. -/
abbrev rT2 : Fin 28 := 27

/-- Embedding of `Lib.SumNums`'s 16 registers into `0..15` of `Fin 28`. -/
@[expose] def sumBank : Fin 16 → Fin 28 := Fin.castAdd 12

/-- Embedding of `Lib.MinAddr`'s 13 registers into `0..12` of `Fin 28`. -/
@[expose] def minBank : Fin 13 → Fin 28 := Fin.castAdd 15

theorem sumBank_injective : sumBank.Injective := Fin.castAdd_injective 16 12
theorem minBank_injective : minBank.Injective := Fin.castAdd_injective 13 15

end CapReg

open CapReg

/-- Phase 1 of `capInitCode`: read `n, ℓ, k, isTermBase, wtPtrBase` from the state header,
collect `wtPtr[v]` for all non-terminals `v < n` into `[fr0, fr0 + ntCnt)`, and stage inputs for
`Lib.SumNums.program`. -/
@[expose] def collectNontermWtsCode : Code .standard 28 := ram[
  rN ← *rSt;
  rT1 ← #1; rT1 ← rSt + rT1; rLW ← *rT1;
  rT1 ← #5; rT1 ← rSt + rT1; rK ← *rT1;
  rT1 ← #7; rT1 ← rSt + rT1; rB1 ← *rT1;
  rT1 ← #9; rT1 ← rSt + rT1; rB2 ← *rT1;
  rI ← #0; rCnt ← #0;
  while rI < rN do [
    rT1 ← rB1 + rI; rT1 ← *rT1;
    rT2 ← #0;
    if rT1 = rT2 then [
      rT1 ← rB2 + rI; rT1 ← *rT1;
      rT2 ← rFr + rCnt; *rT2 ← rT1;
      rT1 ← #1; rCnt ← rCnt + rT1
    ] else [ rT1 ← rT1 ];
    rT1 ← #1; rI ← rI + rT1
  ]
]

/-- Append a pointer to `encodeNum ℓ 1 = [0, 1, 1]` at the end of the collected weight-pointer
array and stage registers for `Lib.SumNums.program` so it sums to `W + 1`. -/
@[expose] def stageSumCode : Code .standard 28 :=
  Code.seq (ram[
    rT1 ← #1;
    rT2 ← rFr + rCnt;
    rB1 ← rT2 + rT1;
    *rT2 ← rB1;
    rT2 ← #0;
    *rB1 ← rT2;
    rB1 ← rB1 + rT1;
    *rB1 ← rT1;
    rB1 ← rB1 + rT1;
    *rB1 ← rT1;
    rB1 ← rB1 + rT1;
    rCnt ← rCnt + rT1
  ]) <|
  Code.seq (.op (.copy (sumBank Lib.SumNums.arrBase) rFr)) <|
  Code.seq (.op (.copy (sumBank Lib.SumNums.len) rCnt)) <|
  Code.seq (.op (.copy (sumBank Lib.SumNums.ell) rLW)) <|
  .op (.copy (sumBank Lib.SumNums.fr) rB1)

/-- Record `rPtrW` and updated `rFr` from `Lib.SumNums.program`'s output registers. -/
@[expose] def finishSumCode : Code .standard 28 :=
  Code.seq (.op (.copy rPtrW (sumBank Lib.SumNums.outAddr))) <|
  .op (.copy rFr (sumBank Lib.SumNums.fr))

/-- Body of Phase 3: replace `capPtr[i]` with `MinAddr(capPtr[i], rPtrW)` and increment `rI`. -/
@[expose] def clampCapBody : Code .standard 28 :=
  Code.seq (ram[
    rT1 ← rB1 + rI;
    rT2 ← *rT1
  ]) <|
  Code.seq (.op (.copy (minBank Lib.MinAddr.a) rT2)) <|
  Code.seq (.op (.copy (minBank Lib.MinAddr.b) rPtrW)) <|
  Code.seq (Lib.MinAddr.program.rename minBank) <|
  Code.seq (.op (.copy rT2 (minBank Lib.MinAddr.res))) <|
  ram[
    *rT1 ← rT2;
    rT1 ← #1;
    rI ← rI + rT1
  ]

/-- Phase 3 of `capInitCode`: clamp all `k` capacity pointers `capPtr[0..k-1]` to at most `W`. -/
@[expose] def clampCapsCode : Code .standard 28 :=
  Code.seq (ram[
    rT1 ← #8; rT1 ← rSt + rT1; rB1 ← *rT1;
    rI ← #0
  ]) <|
  .loop (.lt rI rK) clampCapBody

/-- Complete capacity-clamping routine: maps `HoldsState` of `Algorithm.initialWState I` to
`HoldsState` of `Algorithm.initialWState (lowerCapacities I)`. -/
@[expose] def capInitCode : Code .standard 28 :=
  collectNontermWtsCode.seq <|
  stageSumCode.seq <|
  (Lib.SumNums.program.rename sumBank).seq <|
  finishSumCode.seq clampCapsCode

theorem isRandFree_capInitCode : capInitCode.IsRandFree := by decide +kernel

/-! ## Verification of `capInitCode` -/

/-- Prefix of `nontermList I` strictly below `i`. -/
private def nontermPrefix (I : WeightedInstance) (i : ℕ) : List ℕ :=
  (List.range i).filter (· ∉ I.terminals)

private theorem nontermPrefix_zero (I : WeightedInstance) : nontermPrefix I 0 = [] := by
  simp only [nontermPrefix, List.range_zero, List.filter_nil]

private theorem nontermPrefix_succ (I : WeightedInstance) (i : ℕ) :
    nontermPrefix I (i + 1) =
      if i ∈ I.terminals then nontermPrefix I i else nontermPrefix I i ++ [i] := by
  simp only [nontermPrefix, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hi : i ∈ I.terminals
  · simp only [hi, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  · simp only [hi, not_false_eq_true, decide_true, ↓reduceIte]

private theorem nontermPrefix_length_le (I : WeightedInstance) (i : ℕ) :
    (nontermPrefix I i).length ≤ i := by
  simpa only [nontermPrefix, List.length_range] using List.length_filter_le _ (List.range i)

/-- `Algorithm.initialWState I` is `StateWellFormed` whenever `I.IsValid`. -/
theorem initialWState_wellFormed {I : WeightedInstance} (hval : I.IsValid) :
    StateWellFormed (Algorithm.initialWState I) := by
  have hlen : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  refine ⟨List.nodup_range,
    fun v hv => by dsimp only [Algorithm.initialWState]; rw [hlen]; exact List.mem_range.mp hv,
    hval.data.terminals_nodup,
    fun t ht => by
      dsimp only [Algorithm.initialWState]; rw [hlen]; exact hval.data.terminals_lt t ht,
    hval.data.capacities_length,
    by dsimp only [Algorithm.initialWState]; rw [hlen]; exact hval.weights_length,
    by dsimp only [Algorithm.initialWState]; rw [hlen]; exact List.length_replicate,
    fun l hl u hu => ?_⟩
  dsimp only [Algorithm.initialWState] at hl ⊢
  rw [hlen]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have hi' : i < I.n := by rwa [hlen] at hi
  simp only [Algorithm.normalize, List.getElem_mapIdx] at hu
  split_ifs at hu with hit
  · exact absurd hu List.not_mem_nil
  · have hmem := List.mem_eraseDups.mp hu
    exact (decide_eq_true_eq.mp (List.mem_filter.mp hmem).right).left

/-- Loop invariant for `collectNontermWtsCode`. -/
private structure CollectNontermInv (I : WeightedInstance) (st fr0 : ℕ) (s z : Data 28) : Prop where
  regs_rSt_eq : z.regs rSt = st
  regs_rFr_eq : z.regs rFr = fr0
  regs_rN_eq : z.regs rN = I.n
  regs_rK_eq : z.regs rK = I.terminals.length
  regs_rLW_eq : z.regs rLW = I.limbWidth
  regs_rB1_eq : z.regs rB1 = isTermBase st I.n
  regs_rB2_eq : z.regs rB2 = wtPtrBase st I.n
  regs_rI_le : z.regs rI ≤ I.n
  regs_rCnt_eq : z.regs rCnt = (nontermPrefix I (z.regs rI)).length
  arr_eq : ∀ j (hj : j < (nontermPrefix I (z.regs rI)).length),
    z.mem (fr0 + j) = s.mem (wtPtrBase st I.n + (nontermPrefix I (z.regs rI))[j])
  mem_out : Lib.MemUnchangedOutside s.mem z.mem fr0 (fr0 + (nontermPrefix I (z.regs rI)).length)

/-- Terminal branch of `collectNontermBody_step` (`z.regs rI ∈ I.terminals`). -/
private theorem collectNontermBody_term {I : WeightedInstance} {w st fr0 : ℕ}
    {s z : Data 28} (hIz : CollectNontermInv I st fr0 s z) (hi : z.regs rI < I.n)
    (hmem : z.regs rI ∈ I.terminals) (hIT1 : z.mem (isTermBase st I.n + z.regs rI) = 1)
    (hfB1 : Fits w (isTermBase st I.n + z.regs rI)) (hfI1 : Fits w (z.regs rI + 1)) :
    ∃ y, ExecWithin w
      ram[rT1 ← rB1 + rI; rT1 ← *rT1; rT2 ← #0;
        if rT1 = rT2 then [
          rT1 ← rB2 + rI; rT1 ← *rT1; rT2 ← rFr + rCnt; *rT2 ← rT1;
          rT1 ← #1; rCnt ← rCnt + rT1
        ] else [ rT1 ← rT1 ];
        rT1 ← #1; rI ← rI + rT1] z y 12 ∧
      CollectNontermInv I st fr0 s y ∧ I.n - y.regs rI < I.n - z.regs rI := by
  refine WP.exists_execWithin ?_
  wram_exec [hIz.regs_rSt_eq, hIz.regs_rFr_eq, hIz.regs_rN_eq, hIz.regs_rK_eq, hIz.regs_rLW_eq,
    hIz.regs_rB1_eq, hIz.regs_rB2_eq, hIz.regs_rCnt_eq, hIT1, hfB1, hfI1]
  refine ⟨⟨by wram_simp [hIz.regs_rSt_eq], by wram_simp [hIz.regs_rFr_eq],
    by wram_simp [hIz.regs_rN_eq], by wram_simp [hIz.regs_rK_eq], by wram_simp [hIz.regs_rLW_eq],
    by wram_simp [hIz.regs_rB1_eq], by wram_simp [hIz.regs_rB2_eq], by wram_simp; omega,
    by wram_simp [hIz.regs_rCnt_eq, nontermPrefix_succ, hmem], fun j hj => ?_, ?_⟩,
    by wram_simp; omega⟩
  · wram_simp at hj ⊢; simp only [nontermPrefix_succ, hmem, ↓reduceIte] at hj ⊢
    exact hIz.arr_eq j hj
  · wram_simp; simp only [nontermPrefix_succ, hmem, ↓reduceIte]; exact hIz.mem_out

/-- One iteration of the loop in `collectNontermWtsCode` preserves `CollectNontermInv`. -/
private theorem collectNontermBody_step {I : WeightedInstance} {w st capE fr0 : ℕ}
    (hfit : Fits w (fr0 + I.n))
    {s z : Data 28} (hS : HoldsState s.mem st I.limbWidth capE fr0 (Algorithm.initialWState I))
    (hIz : CollectNontermInv I st fr0 s z) (hc : (Cond.lt rI rN).Holds z) :
    ∃ y, ExecWithin w
      ram[rT1 ← rB1 + rI; rT1 ← *rT1; rT2 ← #0;
        if rT1 = rT2 then [
          rT1 ← rB2 + rI; rT1 ← *rT1; rT2 ← rFr + rCnt; *rT2 ← rT1;
          rT1 ← #1; rCnt ← rCnt + rT1
        ] else [ rT1 ← rT1 ];
        rT1 ← #1; rI ← rI + rT1] z y 12 ∧
      CollectNontermInv I st fr0 s y ∧ I.n - y.regs rI < I.n - z.regs rI := by
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hfr_ge : stateEnd st I.n capE ≤ fr0 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  have hi : z.regs rI < I.n := by simp only [Cond.Holds] at hc; have := hIz.regs_rN_eq; omega
  have hcnt_le : (nontermPrefix I (z.regs rI)).length ≤ z.regs rI :=
    nontermPrefix_length_le I (z.regs rI)
  have hIT_read : z.mem (isTermBase st I.n + z.regs rI) =
      if z.regs rI ∈ I.terminals then 1 else 0 := by
    rw [hIz.mem_out.eq_of_lt (by dsimp only [isTermBase, stateEnd] at hfr_ge ⊢; omega)]
    have h := hS.is_term (z.regs rI) (by simp only [Algorithm.initialWState, hnorm_len]; exact hi)
    simp only [Algorithm.initialWState, hnorm_len] at h; exact h
  have hWP_read : z.mem (wtPtrBase st I.n + z.regs rI) = s.mem (wtPtrBase st I.n + z.regs rI) :=
    hIz.mem_out.eq_of_lt (by dsimp only [wtPtrBase, stateEnd] at hfr_ge ⊢; omega)
  have hfB1 : Fits w (isTermBase st I.n + z.regs rI) :=
    hfit.of_le (by dsimp only [isTermBase, stateEnd] at hfr_ge ⊢; omega)
  have hfB2 : Fits w (wtPtrBase st I.n + z.regs rI) :=
    hfit.of_le (by dsimp only [wtPtrBase, stateEnd] at hfr_ge ⊢; omega)
  have hfFr : Fits w (fr0 + (nontermPrefix I (z.regs rI)).length) := hfit.of_le (by omega)
  have hfI1 : Fits w (z.regs rI + 1) := hfit.of_le (by omega)
  have hfCnt1 : Fits w ((nontermPrefix I (z.regs rI)).length + 1) := hfit.of_le (by omega)
  by_cases hmem : z.regs rI ∈ I.terminals
  · exact collectNontermBody_term hIz hi hmem (by rw [hIT_read]; simp only [hmem, ↓reduceIte])
      hfB1 hfI1
  · refine WP.exists_execWithin ?_
    have hIT0 : z.mem (isTermBase st I.n + z.regs rI) = 0 := by
      rw [hIT_read]; simp only [hmem, ↓reduceIte]
    wram_exec [hIz.regs_rSt_eq, hIz.regs_rFr_eq, hIz.regs_rN_eq, hIz.regs_rK_eq, hIz.regs_rLW_eq,
      hIz.regs_rB1_eq, hIz.regs_rB2_eq, hIz.regs_rCnt_eq, hIT0, hWP_read, hfB1, hfB2, hfFr,
      hfI1, hfCnt1]
    refine ⟨⟨by wram_simp [hIz.regs_rSt_eq], by wram_simp [hIz.regs_rFr_eq],
      by wram_simp [hIz.regs_rN_eq], by wram_simp [hIz.regs_rK_eq], by wram_simp [hIz.regs_rLW_eq],
      by wram_simp [hIz.regs_rB1_eq], by wram_simp [hIz.regs_rB2_eq], by wram_simp; omega,
      by wram_simp [hIz.regs_rCnt_eq, nontermPrefix_succ, hmem, List.length_append,
        List.length_singleton], fun j hj => ?_, ?_⟩, by wram_simp; omega⟩
    · wram_simp at hj ⊢
      simp only [nontermPrefix_succ, hmem, ↓reduceIte, List.length_append,
        List.length_singleton] at hj ⊢
      by_cases hje : j = (nontermPrefix I (z.regs rI)).length
      · subst hje; wram_simp
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      · wram_simp; rw [List.getElem_append_left (by omega)]; exact hIz.arr_eq j (by omega)
    · wram_simp
      simp only [nontermPrefix_succ, hmem, ↓reduceIte, List.length_append, List.length_singleton]
      exact (hIz.mem_out.mono le_rfl (by omega)).update (by omega) (by omega)

/-- Phase 1 spec: `collectNontermWtsCode` writes the weight pointers of `nontermList I` at
`[fr0, fr0 + (nontermList I).length)` in `14 * I.n + 19` instructions. -/
private theorem collectNontermWtsCode_spec {I : WeightedInstance} {w st capE fr0 : ℕ}
    (hfit : Fits w (fr0 + I.n))
    {s : Data 28} (hS : HoldsState s.mem st I.limbWidth capE fr0 (Algorithm.initialWState I))
    (hrSt : s.regs rSt = st) (hrFr : s.regs rFr = fr0) :
    ∃ y, ExecWithin w collectNontermWtsCode s y (14 * I.n + 19) ∧
      y.regs rSt = st ∧ y.regs rFr = fr0 ∧ y.regs rN = I.n ∧
      y.regs rK = I.terminals.length ∧ y.regs rLW = I.limbWidth ∧
      y.regs rCnt = (nontermList I).length ∧
      (∀ j (hj : j < (nontermList I).length),
        y.mem (fr0 + j) = s.mem (wtPtrBase st I.n + (nontermList I)[j])) ∧
      Lib.MemUnchangedOutside s.mem y.mem fr0 (fr0 + (nontermList I).length) := by
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hfr_ge : stateEnd st I.n capE ≤ fr0 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  have hhdr := hS.header
  have hN_eq : s.mem st = I.n := by
    simpa only [Algorithm.initialWState, hnorm_len, hdrN, Nat.add_zero] using hhdr.n_eq
  have hLW_eq : s.mem (st + 1) = I.limbWidth := by simpa only [hdrLimbW] using hhdr.limb_width_eq
  have hK_eq : s.mem (st + 5) = I.terminals.length := by
    simpa only [Algorithm.initialWState, hdrK] using hhdr.k_eq
  have hITP_eq : s.mem (st + 7) = isTermBase st I.n := by
    simpa only [Algorithm.initialWState, hnorm_len, hdrIsTermPtr] using hhdr.is_term_ptr_eq
  have hWP_eq : s.mem (st + 9) = wtPtrBase st I.n := by
    simpa only [Algorithm.initialWState, hnorm_len, hdrWtPtr] using hhdr.wt_ptr_eq
  have hf9 : Fits w (st + 9) := hfit.of_le (by dsimp only [stateEnd] at hfr_ge; omega)
  refine WP.exists_execWithin ?_
  unfold collectNontermWtsCode
  wram_exec [hrSt, hrFr, hN_eq, hLW_eq, hK_eq, hITP_eq, hWP_eq, hf9]
  refine WP.name fun z0 hz0 => ?_
  have hIz0 : CollectNontermInv I st fr0 s z0 :=
    ⟨by rw [hz0]; wram_simp [hrSt], by rw [hz0]; wram_simp [hrFr], by rw [hz0]; wram_simp,
      by rw [hz0]; wram_simp, by rw [hz0]; wram_simp, by rw [hz0]; wram_simp,
      by rw [hz0]; wram_simp, by rw [hz0]; wram_simp; exact Nat.zero_le _,
      by rw [hz0]; wram_simp [nontermPrefix_zero]; rfl,
      fun j hj => by
        rw [hz0] at hj; wram_simp [nontermPrefix_zero] at hj; simp only [List.length_nil] at hj
        omega,
      by rw [hz0]; wram_simp [nontermPrefix_zero]
         simp only [List.length_nil, Nat.add_zero]; exact Lib.MemUnchangedOutside.refl _ _ _⟩
  obtain ⟨y, hyExec, hIy, hnot⟩ :=
    ExecWithin.loop_invariant (w := w) (cond := .lt rI rN)
      (I := CollectNontermInv I st fr0 s) (μ := fun z => I.n - z.regs rI) (T := 12)
      (fun _ hIz hc => collectNontermBody_step hfit hS hIz hc) hIz0
  have hyI : y.regs rI = I.n := by
    simp only [Cond.Holds] at hnot; have := hIy.regs_rN_eq; have := hIy.regs_rI_le; omega
  have hmu : I.n - z0.regs rI = I.n := by rw [hz0]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hmu])) ?_
  refine ⟨by omega, hIy.regs_rSt_eq, hIy.regs_rFr_eq, hIy.regs_rN_eq, hIy.regs_rK_eq,
    hIy.regs_rLW_eq,
    by simpa only [hyI, nontermPrefix, nontermList] using hIy.regs_rCnt_eq,
    fun j hj => by simpa only [hyI, nontermPrefix, nontermList] using hIy.arr_eq j (by
      simpa only [hyI, nontermPrefix, nontermList] using hj),
    by simpa only [hyI, nontermPrefix, nontermList] using hIy.mem_out⟩

/-- Helper: `Lib.numDigits ℓ` is monotone for `1 ≤ ℓ`. -/
private theorem numDigits_mono {ℓ a b : ℕ} (hℓ : 1 ≤ ℓ) (hab : a ≤ b) :
    Lib.numDigits ℓ a ≤ Lib.numDigits ℓ b := by
  by_cases ha : a = 0
  · subst ha; simp only [Lib.numDigits, Nat.digits_zero, List.length_nil]; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    have hB : 1 < 2 ^ ℓ := Nat.one_lt_two_pow (by omega)
    simp only [Lib.numDigits, Nat.length_digits (2 ^ ℓ) a hB ha,
      Nat.length_digits (2 ^ ℓ) b hB hb]
    exact Nat.add_le_add_right (Nat.log_mono_right hab) 1

/-- Helper: if `f x ≤ M` for every `x ∈ l`, then `(l.map f).sum ≤ l.length * M`. -/
private theorem sum_map_le_mul_of_mem {α : Type*} (f : α → ℕ) (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, le_refl]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Helper: `encodeNum ℓ 1 = [0, 1, 1]` whenever `1 ≤ ℓ`. -/
private theorem holdsNum_one_of_words {mem : ℕ → ℕ} {a ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h0 : mem a = 0) (h1 : mem (a + 1) = 1) (h2 : mem (a + 2) = 1) :
    Lib.HoldsNum mem a ℓ 1 := by
  have hB : 1 < 2 ^ ℓ := Nat.one_lt_two_pow (by omega)
  have hdig : Nat.digits (2 ^ ℓ) 1 = [1] := Nat.digits_of_lt (2 ^ ℓ) 1 (by decide) hB
  rw [Lib.holdsNum_iff]
  refine ⟨h0, by rw [Lib.numDigits, hdig]; exact h1, fun i hi => ?_⟩
  have hi0 : i = 0 := by
    rw [Lib.numDigits, hdig] at hi; simp only [List.length_singleton] at hi; omega
  subst hi0
  simpa only [Nat.add_zero, hdig, List.getElem_singleton] using h2

/-- Helper: invoke `Lib.MinAddr.program.rename minBank` inside `clampCapBody`, preserving
all upper registers (`≥ 16`) and memory. -/
private theorem clampCapBody_min_call {w ℓ a b va vb : ℕ} {z1 : Data 28}
    (hℓ : 1 ≤ ℓ) (ha : z1.regs (minBank Lib.MinAddr.a) = a)
    (hb : z1.regs (minBank Lib.MinAddr.b) = b)
    (hnumA : Lib.HoldsNum z1.mem a ℓ va) (hnumB : Lib.HoldsNum z1.mem b ℓ vb)
    (hfA : Fits w (a + 2 + Lib.numDigits ℓ va)) (hfB : Fits w (b + 2 + Lib.numDigits ℓ vb)) :
    ∃ z2, ExecWithin w (Lib.MinAddr.program.rename minBank) z1 z2 (13 * Lib.numDigits ℓ vb + 22) ∧
      z2.mem = z1.mem ∧ z2.regs (minBank Lib.MinAddr.res) = (if va ≤ vb then a else b) ∧
      (∀ r : Fin 28, 16 ≤ r.1 → z2.regs r = z1.regs r) := by
  have hmin := Lib.MinAddr.exec (w := w) (z1.comap minBank) hℓ
    (by rw [Data.comap_mem, Data.comap_regs, ha]; exact hnumA)
    (by rw [Data.comap_mem, Data.comap_regs, hb]; exact hnumB)
    (by rw [Data.comap_regs, ha]; exact hfA) (by rw [Data.comap_regs, hb]; exact hfB)
  obtain ⟨z2, hz2Exec, hminSpec, hz2Frame⟩ := ExecWithin.rename_post minBank_injective hmin
  have hmin_le : min (Lib.numDigits ℓ va) (Lib.numDigits ℓ vb) ≤ Lib.numDigits ℓ vb :=
    min_le_right _ _
  refine ⟨z2, hz2Exec.mono (by omega), ?_, ?_, fun r hr => hz2Frame r fun j h => ?_⟩
  · simpa only [Data.comap_mem] using hminSpec.mem
  · simpa only [Data.comap_regs, ha, hb] using hminSpec.res_eq
  · have := congrArg Fin.val h; simp only [minBank, Fin.val_castAdd] at this; omega

/-- Helper: extracts the `HoldsNum` predicates and fit bounds needed for `clampCapBody_step`. -/
private theorem clampCapBody_setup {I : WeightedInstance} {w st capE fr1 ptrW i : ℕ}
    (hval : I.IsValid) (hfit : Fits w fr1) {mem0 memz : ℕ → ℕ}
    (hS : HoldsState mem0 st I.limbWidth capE fr1 (Algorithm.initialWState I))
    (hW : Lib.HoldsNum mem0 ptrW I.limbWidth (nontermWeightSum I + 1))
    (hW_bound : stateEnd st I.n capE ≤ ptrW ∧
      ptrW + 2 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ fr1)
    (hi : i < I.terminals.length)
    (hzOut : Lib.MemUnchangedOutside mem0 memz (capPtrBase st I.n) (capPtrBase st I.n + i)) :
    let hi_c : i < I.capacities.length := by rw [hval.data.capacities_length]; exact hi
    Lib.HoldsNum memz (mem0 (capPtrBase st I.n + i)) I.limbWidth (I.capacities[i]'hi_c) ∧
    Lib.HoldsNum memz ptrW I.limbWidth (nontermWeightSum I + 1) ∧
    memz (capPtrBase st I.n + i) = mem0 (capPtrBase st I.n + i) ∧
    Fits w (capPtrBase st I.n + i) ∧ Fits w (i + 1) ∧
    Fits w (mem0 (capPtrBase st I.n + i) + 2 +
      Lib.numDigits I.limbWidth (I.capacities[i]'hi_c)) := by
  intro hi_c
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hfr_ge : stateEnd st I.n capE ≤ fr1 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hval.data.terminals_nodup hval.data.terminals_lt
  have hcap_i := hS.cap i (by simp only [Algorithm.initialWState]; exact hi_c)
  simp only [Algorithm.initialWState, hnorm_len] at hcap_i
  obtain ⟨hnum_i, hout_i⟩ := hcap_i
  have hlen_i := Lib.encodeNum_length I.limbWidth (I.capacities[i]'hi_c)
  refine ⟨hnum_i.frame fun a h1 h2 => ?_, hW.frame fun a h1 _ =>
      hzOut.eq_of_ge (by dsimp only [capPtrBase, stateEnd] at hW_bound ⊢; omega),
    hzOut.eq_of_ge le_rfl,
    hfit.of_le (by dsimp only [capPtrBase, stateEnd] at hfr_ge ⊢; omega),
    hfit.of_le (by dsimp only [stateEnd] at hfr_ge; omega), hfit.of_le (by
      rcases hout_i with hlt | ⟨_, hle⟩
      · dsimp only [stateEnd] at hfr_ge; omega
      · omega)⟩
  rcases hout_i with hlt | ⟨hge, _⟩
  · exact hzOut.eq_of_lt (by dsimp only [capPtrBase] at hlt h2 ⊢; omega)
  · exact hzOut.eq_of_ge (by dsimp only [capPtrBase, stateEnd] at hge h1 ⊢; omega)

/-- Helper: one iteration of `clampCapBody` updates `capPtr[i]` to the address of
`min (I.capacities[i]) (W + 1)`. -/
private theorem clampCapBody_step {I : WeightedInstance} {w st capE fr1 ptrW : ℕ}
    (hval : I.IsValid) (hfit : Fits w fr1)
    {mem0 : ℕ → ℕ} (hS : HoldsState mem0 st I.limbWidth capE fr1 (Algorithm.initialWState I))
    (hW : Lib.HoldsNum mem0 ptrW I.limbWidth (nontermWeightSum I + 1))
    (hW_bound : stateEnd st I.n capE ≤ ptrW ∧
      ptrW + 2 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ fr1)
    {z : Data 28}
    (hzSt : z.regs rSt = st) (hzFr : z.regs rFr = fr1) (hzK : z.regs rK = I.terminals.length)
    (hzPtrW : z.regs rPtrW = ptrW) (hzB1 : z.regs rB1 = capPtrBase st I.n)
    (hi : z.regs rI < I.terminals.length)
    (hzCaps : ∀ i (hi' : i < z.regs rI),
      z.mem (capPtrBase st I.n + i) =
        if I.capacities[i]'(by rw [hval.data.capacities_length]; omega) ≤ nontermWeightSum I + 1
        then mem0 (capPtrBase st I.n + i) else ptrW)
    (hzOut : Lib.MemUnchangedOutside mem0 z.mem (capPtrBase st I.n)
      (capPtrBase st I.n + z.regs rI)) :
    ∃ y, ExecWithin w clampCapBody z y
        (13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 31) ∧
      y.regs rSt = st ∧ y.regs rFr = fr1 ∧ y.regs rK = I.terminals.length ∧
      y.regs rPtrW = ptrW ∧ y.regs rB1 = capPtrBase st I.n ∧ y.regs rI = z.regs rI + 1 ∧
      (∀ i (hi' : i < z.regs rI + 1),
        y.mem (capPtrBase st I.n + i) =
          if I.capacities[i]'(by rw [hval.data.capacities_length]; omega) ≤ nontermWeightSum I + 1
          then mem0 (capPtrBase st I.n + i) else ptrW) ∧
      Lib.MemUnchangedOutside mem0 y.mem (capPtrBase st I.n)
        (capPtrBase st I.n + (z.regs rI + 1)) := by
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  obtain ⟨hnum_z, hW_z, hptr_read, hf_slot, hf_i1, hfA⟩ :=
    clampCapBody_setup hval hfit hS hW hW_bound hi hzOut
  refine WP.exists_execWithin ?_
  unfold clampCapBody
  wram_exec [hzB1, hzPtrW, hptr_read, hf_slot]
  refine WP.name fun z1 hz1 => ?_
  obtain ⟨z2, hz2Exec, hz2_mem, hz2_res, hz2_r⟩ := clampCapBody_min_call (w := w) (z1 := z1) hℓ
    (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp) (by rw [hz1]; exact hnum_z)
    (by rw [hz1]; exact hW_z) hfA (hfit.of_le hW_bound.right)
  refine WP.of_execWithin hz2Exec ?_
  have hz2_T1 : z2.regs rT1 = capPtrBase st I.n + z.regs rI := by
    rw [hz2_r rT1 (by decide), hz1]; wram_simp
  have hz2_I : z2.regs rI = z.regs rI := by rw [hz2_r rI (by decide), hz1]; wram_simp
  have hz2_St : z2.regs rSt = st := by rw [hz2_r rSt (by decide), hz1]; wram_simp [hzSt]
  have hz2_Fr : z2.regs rFr = fr1 := by rw [hz2_r rFr (by decide), hz1]; wram_simp [hzFr]
  have hz2_K : z2.regs rK = I.terminals.length := by rw [hz2_r rK (by decide), hz1]; wram_simp [hzK]
  have hz2_PtrW : z2.regs rPtrW = ptrW := by rw [hz2_r rPtrW (by decide), hz1]; wram_simp [hzPtrW]
  have hz2_B1 : z2.regs rB1 = capPtrBase st I.n := by
    rw [hz2_r rB1 (by decide), hz1]; wram_simp [hzB1]
  wram_exec [hz2_res, hz2_T1, hz2_I, hz2_St, hz2_Fr, hz2_K, hz2_PtrW, hz2_B1, hf_i1]
  refine ⟨by wram_simp [hz2_St], by wram_simp [hz2_Fr], by wram_simp [hz2_K],
    by wram_simp [hz2_PtrW], by wram_simp [hz2_B1], by wram_simp [hz2_I], fun i hi' => ?_, ?_⟩
  · by_cases hie : i = z.regs rI
    · subst hie; wram_simp
    · wram_simp; rw [hz2_mem, hz1]; exact hzCaps i (by omega)
  · wram_simp [hz2_mem, hz1]
    exact (hzOut.mono le_rfl (by omega)).update (by omega) (by omega)

/-- Loop invariant for `clampCapsCode`. -/
private structure ClampCapsInv (I : WeightedInstance) (st fr1 ptrW : ℕ) (s z : Data 28) :
    Prop where
  regs_rSt_eq : z.regs rSt = st
  regs_rFr_eq : z.regs rFr = fr1
  regs_rK_eq : z.regs rK = I.terminals.length
  regs_rPtrW_eq : z.regs rPtrW = ptrW
  regs_rB1_eq : z.regs rB1 = capPtrBase st I.n
  regs_rI_le : z.regs rI ≤ I.terminals.length
  caps_eq : ∀ i (_ : i < z.regs rI) (hi' : i < I.capacities.length),
    z.mem (capPtrBase st I.n + i) =
      if I.capacities[i] ≤ nontermWeightSum I + 1 then s.mem (capPtrBase st I.n + i) else ptrW
  mem_out : Lib.MemUnchangedOutside s.mem z.mem (capPtrBase st I.n) (capPtrBase st I.n + z.regs rI)

/-- Helper: preserve the header of `HoldsState` across `clampCapsCode`. -/
private theorem clampCaps_holdsHeader {I : WeightedInstance} {st capE : ℕ}
    {mem0 mem1 : ℕ → ℕ}
    (hHdr : HoldsHeader mem0 st I.limbWidth capE (Algorithm.initialWState I))
    (heq : ∀ p, p < capPtrBase st I.n → mem1 p = mem0 p) :
    HoldsHeader mem1 st I.limbWidth capE (Algorithm.initialWState (lowerCapacities I)) :=
  ⟨(heq _ (by dsimp only [hdrN, capPtrBase]; omega)).trans hHdr.n_eq,
    (heq _ (by dsimp only [hdrLimbW, capPtrBase]; omega)).trans hHdr.limb_width_eq,
    (heq _ (by dsimp only [hdrAliveLen, capPtrBase]; omega)).trans hHdr.alive_len_eq,
    (heq _ (by dsimp only [hdrAlivePtr, capPtrBase]; omega)).trans hHdr.alive_ptr_eq,
    (heq _ (by dsimp only [hdrIsAlivePtr, capPtrBase]; omega)).trans hHdr.is_alive_ptr_eq,
    (heq _ (by dsimp only [hdrK, capPtrBase]; omega)).trans hHdr.k_eq,
    (heq _ (by dsimp only [hdrTermPtr, capPtrBase]; omega)).trans hHdr.term_ptr_eq,
    (heq _ (by dsimp only [hdrIsTermPtr, capPtrBase]; omega)).trans hHdr.is_term_ptr_eq,
    (heq _ (by dsimp only [hdrCapPtr, capPtrBase]; omega)).trans hHdr.cap_ptr_eq,
    (heq _ (by dsimp only [hdrWtPtr, capPtrBase]; omega)).trans hHdr.wt_ptr_eq,
    (heq _ (by dsimp only [hdrPartPtr, capPtrBase]; omega)).trans hHdr.part_ptr_eq,
    (heq _ (by dsimp only [hdrOffPtr, capPtrBase]; omega)).trans hHdr.off_ptr_eq,
    (heq _ (by dsimp only [hdrEdgePtr, capPtrBase]; omega)).trans hHdr.edge_ptr_eq,
    (heq _ (by dsimp only [hdrSeenPtr, capPtrBase]; omega)).trans hHdr.seen_ptr_eq,
    (heq _ (by dsimp only [hdrCapEdges, capPtrBase]; omega)).trans hHdr.cap_edges_eq⟩

/-- Helper: verifies the updated capacity-pointer and preserved weight-pointer invariants after
`clampCapsCode`. -/
private theorem clampCaps_holdsState_caps_wts {I : WeightedInstance} {st capE fr1 ptrW : ℕ}
    {mem0 mem1 : ℕ → ℕ} (hval : I.IsValid)
    (hS : HoldsState mem0 st I.limbWidth capE fr1 (Algorithm.initialWState I))
    (hW : Lib.HoldsNum mem0 ptrW I.limbWidth (nontermWeightSum I + 1))
    (hW_bound : stateEnd st I.n capE ≤ ptrW ∧
      ptrW + 2 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ fr1)
    (hyCaps : ∀ i (_ : i < I.terminals.length) (hi' : i < I.capacities.length),
      mem1 (capPtrBase st I.n + i) =
        if I.capacities[i] ≤ nontermWeightSum I + 1 then mem0 (capPtrBase st I.n + i) else ptrW)
    (hyOutK : Lib.MemUnchangedOutside mem0 mem1 (capPtrBase st I.n)
      (capPtrBase st I.n + I.terminals.length)) :
    let S' := Algorithm.initialWState (lowerCapacities I)
    (∀ i (hi : i < S'.capacities.length),
      let a := mem1 (capPtrBase st S'.adj.length + i)
      Lib.HoldsNum mem1 a I.limbWidth S'.capacities[i] ∧
        NumOutsideState a (encodeNum I.limbWidth S'.capacities[i]).length st
          (stateEnd st S'.adj.length capE) fr1) ∧
    (∀ v (hv : v < S'.weights.length),
      let a := mem1 (wtPtrBase st S'.adj.length + v)
      Lib.HoldsNum mem1 a I.limbWidth S'.weights[v] ∧
        NumOutsideState a (encodeNum I.limbWidth S'.weights[v]).length st
          (stateEnd st S'.adj.length capE) fr1) := by
  intro S'
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hval.data.terminals_nodup hval.data.terminals_lt
  have heq_hi : ∀ p, capPtrBase st I.n + I.n ≤ p → mem1 p = mem0 p := fun p hp =>
    hyOutK.eq_of_ge (by omega)
  refine ⟨fun i hi => ?_, fun v hv => ?_⟩
  · have hi' : i < I.capacities.length := by
      simpa only [S', Algorithm.initialWState, lowerCapacities, List.length_map] using hi
    have hcap_get : S'.capacities[i] = min I.capacities[i] (nontermWeightSum I + 1) :=
      List.getElem_map (f := fun c => min c (nontermWeightSum I + 1))
    have hadj_len : S'.adj.length = I.n := hnorm_len
    have hi_k : i < I.terminals.length := by rw [← hval.data.capacities_length]; exact hi'
    dsimp only; rw [hadj_len, hcap_get, hyCaps i hi_k hi']
    by_cases hle : I.capacities[i] ≤ nontermWeightSum I + 1
    · simp only [hle, ↓reduceIte, min_eq_left hle]
      have hci := hS.cap i (by simp only [Algorithm.initialWState]; exact hi')
      simp only [Algorithm.initialWState, hnorm_len] at hci
      refine ⟨hci.left.frame fun a h1 h2 => ?_, hci.right⟩
      rcases hci.right with hlt | ⟨hge, _⟩
      · exact hyOutK.eq_of_lt (by dsimp only [capPtrBase] at hlt h2 ⊢; omega)
      · exact hyOutK.eq_of_ge (by dsimp only [capPtrBase, stateEnd] at hge h1 ⊢; omega)
    · simp only [hle, ↓reduceIte, min_eq_right (le_of_not_ge hle)]
      refine ⟨hW.frame fun a h1 _ =>
        hyOutK.eq_of_ge (a := a) (by dsimp only [capPtrBase, stateEnd] at hW_bound ⊢; omega),
        Or.inr ?_⟩
      rw [Lib.encodeNum_length]; exact ⟨hW_bound.left, by omega⟩
  · dsimp only [S', Algorithm.initialWState, lowerCapacities] at hv ⊢
    rw [hnorm_len]
    have hv_n : v < I.n := by dsimp only [WeightedInstance.n]; rw [← hval.weights_length]; exact hv
    rw [heq_hi _ (by dsimp only [capPtrBase, wtPtrBase]; omega)]
    have hwi := hS.wt v (by simp only [Algorithm.initialWState]; exact hv)
    simp only [Algorithm.initialWState, hnorm_len] at hwi
    refine ⟨hwi.left.frame fun a h1 h2 => ?_, hwi.right⟩
    rcases hwi.right with hlt | ⟨hge, _⟩
    · exact hyOutK.eq_of_lt (by dsimp only [capPtrBase] at hlt h2 ⊢; omega)
    · exact hyOutK.eq_of_ge (by dsimp only [capPtrBase, stateEnd] at hge h1 ⊢; omega)

/-- Helper: reconstruct `HoldsState` for `lowerCapacities I` after `clampCapsCode` updates
`capPtr[0..k-1]`. -/
private theorem clampCaps_holdsState {I : WeightedInstance} {st capE fr1 ptrW : ℕ}
    {mem0 mem1 : ℕ → ℕ} (hval : I.IsValid)
    (hS : HoldsState mem0 st I.limbWidth capE fr1 (Algorithm.initialWState I))
    (hW : Lib.HoldsNum mem0 ptrW I.limbWidth (nontermWeightSum I + 1))
    (hW_bound : stateEnd st I.n capE ≤ ptrW ∧
      ptrW + 2 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ fr1)
    (hyCaps : ∀ i (_ : i < I.terminals.length) (hi' : i < I.capacities.length),
      mem1 (capPtrBase st I.n + i) =
        if I.capacities[i] ≤ nontermWeightSum I + 1 then mem0 (capPtrBase st I.n + i) else ptrW)
    (hyOutK : Lib.MemUnchangedOutside mem0 mem1 (capPtrBase st I.n)
      (capPtrBase st I.n + I.terminals.length)) :
    HoldsState mem1 st I.limbWidth capE fr1 (Algorithm.initialWState (lowerCapacities I)) := by
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hfr_ge : stateEnd st I.n capE ≤ fr1 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hval.data.terminals_nodup hval.data.terminals_lt
  have heq_hdr : ∀ p, p < capPtrBase st I.n → mem1 p = mem0 p := fun p hp => hyOutK.eq_of_lt hp
  have heq_hi : ∀ p, capPtrBase st I.n + I.n ≤ p → mem1 p = mem0 p := fun p hp =>
    hyOutK.eq_of_ge (by omega)
  obtain ⟨hCaps', hWts'⟩ := clampCaps_holdsState_caps_wts hval hS hW hW_bound hyCaps hyOutK
  refine ⟨hS.one_le_limb_width, hS.edges_le_cap, hS.state_end_le,
    clampCaps_holdsHeader hS.header heq_hdr, ?_, ?_, ?_, ?_, hCaps', hWts', ?_, ?_, ?_, ?_⟩
  · exact hS.alive.frame fun p _ hp => by
      simp only [Algorithm.initialWState, List.length_range] at hp
      exact heq_hdr p (by dsimp only [aliveBase, capPtrBase, WeightedInstance.n] at hp ⊢; omega)
  · intro v hv; simp only [Algorithm.initialWState, lowerCapacities, hnorm_len] at hv ⊢
    rw [heq_hdr _ (by dsimp only [isAliveBase, capPtrBase]; omega)]
    have h := hS.is_alive v (by simp only [Algorithm.initialWState, hnorm_len]; exact hv)
    simp only [Algorithm.initialWState, hnorm_len] at h; exact h
  · exact hS.terms.frame fun p _ hp =>
      heq_hdr p (by simp only [Algorithm.initialWState, hnorm_len] at hp
                    dsimp only [termBase, capPtrBase] at hp ⊢; omega)
  · intro v hv; simp only [Algorithm.initialWState, lowerCapacities, hnorm_len] at hv ⊢
    rw [heq_hdr _ (by dsimp only [isTermBase, capPtrBase]; omega)]
    have h := hS.is_term v (by simp only [Algorithm.initialWState, hnorm_len]; exact hv)
    simp only [Algorithm.initialWState, hnorm_len] at h; exact h
  · exact hS.part.frame fun p hp _ =>
      heq_hi p (by simp only [Algorithm.initialWState, hnorm_len] at hp
                   dsimp only [capPtrBase, partBase] at hp ⊢; omega)
  · exact hS.csr.frame
      (fun u hu => heq_hi _ (by
        have hlen_eq : (Algorithm.initialWState I).adj.length = I.n := hnorm_len
        dsimp only [capPtrBase, offBase]; omega))
      (fun j hj => heq_hi _ (by
        have hlen_eq : (Algorithm.initialWState I).adj.length = I.n := hnorm_len
        dsimp only [capPtrBase, edgeBase]; omega))
  · intro v hv; simp only [Algorithm.initialWState, lowerCapacities, hnorm_len] at hv ⊢
    rw [heq_hi _ (by dsimp only [capPtrBase, seenBase]; omega),
      heq_hdr _ (by dsimp only [hdrStamp, capPtrBase]; omega)]
    simpa only [Algorithm.initialWState, hnorm_len] using
      hS.seen_le v (by simp only [Algorithm.initialWState, hnorm_len]; exact hv)
  · intro p hp
    rw [heq_hi p (by dsimp only [capPtrBase, stateEnd] at hfr_ge ⊢; omega)]
    exact hS.zero_above p hp

/-- Phase 3 spec: `clampCapsCode` replaces each `capPtr[i]` (`i < k`) by the address of
`min (I.capacities[i]) (W + 1)` without modifying any other memory cells. -/
private theorem clampCapsCode_spec {I : WeightedInstance} {w st capE fr1 ptrW : ℕ}
    (hval : I.IsValid) (hfit : Fits w fr1) {s : Data 28}
    (hW : Lib.HoldsNum s.mem ptrW I.limbWidth (nontermWeightSum I + 1))
    (hW_bound : stateEnd st I.n capE ≤ ptrW ∧
      ptrW + 2 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤ fr1)
    (hS : HoldsState s.mem st I.limbWidth capE fr1 (Algorithm.initialWState I))
    (hrSt : s.regs rSt = st) (hrFr : s.regs rFr = fr1) (hrK : s.regs rK = I.terminals.length)
    (hrPtrW : s.regs rPtrW = ptrW) :
    ∃ y, ExecWithin w clampCapsCode s y
        (I.terminals.length * (13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 33) + 6) ∧
      y.regs rSt = st ∧ y.regs rFr = fr1 ∧
      HoldsState y.mem st I.limbWidth capE fr1 (Algorithm.initialWState (lowerCapacities I)) := by
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hfr_ge : stateEnd st I.n capE ≤ fr1 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  have hCP_eq : s.mem (st + 8) = capPtrBase st I.n := by
    simpa only [Algorithm.initialWState, hnorm_len, hdrCapPtr] using hS.header.cap_ptr_eq
  have hf8 : Fits w (st + 8) := hfit.of_le (by dsimp only [stateEnd] at hfr_ge; omega)
  refine WP.exists_execWithin ?_
  unfold clampCapsCode
  wram_exec [hrSt, hrFr, hrK, hrPtrW, hCP_eq, hf8]
  refine WP.name fun z0 hz0 => ?_
  have hIz0 : ClampCapsInv I st fr1 ptrW s z0 :=
    ⟨by rw [hz0]; wram_simp [hrSt], by rw [hz0]; wram_simp [hrFr], by rw [hz0]; wram_simp [hrK],
      by rw [hz0]; wram_simp [hrPtrW], by rw [hz0]; wram_simp,
      by rw [hz0]; wram_simp; exact Nat.zero_le _,
      fun i hi _ => by rw [hz0] at hi; wram_simp at hi,
      by rw [hz0]; wram_simp; exact Lib.MemUnchangedOutside.refl _ _ _⟩
  let Tbody := 13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 31
  obtain ⟨y, hyExec, hIy, hnot⟩ :=
    ExecWithin.loop_invariant (w := w) (cond := .lt rI rK) (body := clampCapBody)
      (I := ClampCapsInv I st fr1 ptrW s) (μ := fun z => I.terminals.length - z.regs rI)
      (T := Tbody) (fun z hIz hc => by
        have hi : z.regs rI < I.terminals.length := by
          simp only [Cond.Holds] at hc; have := hIz.regs_rK_eq; omega
        obtain ⟨y, hyE, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          clampCapBody_step hval hfit hS hW hW_bound hIz.regs_rSt_eq hIz.regs_rFr_eq hIz.regs_rK_eq
            hIz.regs_rPtrW_eq
            hIz.regs_rB1_eq hi
            (fun i hi' => hIz.caps_eq i hi' (by rw [hval.data.capacities_length]; omega))
              hIz.mem_out
        exact ⟨y, hyE, ⟨h1, h2, h3, h4, h5, by omega, fun i hi' _ => h7 i (by omega),
          by rw [h6]; exact h8⟩, by omega⟩) hIz0
  have hyI : y.regs rI = I.terminals.length := by
    simp only [Cond.Holds] at hnot; have := hIy.regs_rK_eq; have := hIy.regs_rI_le; omega
  have hmu : I.terminals.length - z0.regs rI = I.terminals.length := by rw [hz0]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hmu])) ?_
  refine ⟨by dsimp only [Tbody]; rw [Nat.add_assoc], hIy.regs_rSt_eq, hIy.regs_rFr_eq,
    clampCaps_holdsState hval hS hW hW_bound (fun i hi hi' => hIy.caps_eq i (by omega) hi')
      (by rw [← hyI]; exact hIy.mem_out)⟩

/-- Phase 2 staging spec: `stageSumCode` appends the constant `1` to the collected pointer array
and loads `Lib.SumNums`'s argument registers. -/
private theorem stageSumCode_spec {w st fr0 k ℓ cnt : ℕ} {y1 : Data 28}
    (hf_mid : Fits w (fr0 + cnt + 4))
    (h1St : y1.regs rSt = st) (h1Fr : y1.regs rFr = fr0) (h1K : y1.regs rK = k)
    (h1LW : y1.regs rLW = ℓ) (h1Cnt : y1.regs rCnt = cnt) :
    let frMid := fr0 + cnt + 4
    ∃ y2, ExecWithin w stageSumCode y1 y2 16 ∧
      y2.regs rSt = st ∧ y2.regs rK = k ∧
      y2.regs (sumBank Lib.SumNums.arrBase) = fr0 ∧
      y2.regs (sumBank Lib.SumNums.len) = cnt + 1 ∧
      y2.regs (sumBank Lib.SumNums.ell) = ℓ ∧
      y2.regs (sumBank Lib.SumNums.fr) = frMid ∧
      y2.mem (fr0 + cnt) = fr0 + cnt + 1 ∧ y2.mem (fr0 + cnt + 1) = 0 ∧
      y2.mem (fr0 + cnt + 2) = 1 ∧ y2.mem (fr0 + cnt + 3) = 1 ∧
      Lib.MemUnchangedOutside y1.mem y2.mem (fr0 + cnt) frMid := by
  intro frMid
  refine WP.exists_execWithin ?_
  unfold stageSumCode
  wram_exec [h1St, h1Fr, h1K, h1LW, h1Cnt, hf_mid]
  refine ⟨by wram_simp [h1St], by wram_simp [h1K], by wram_simp [h1Fr],
    by wram_simp [h1Cnt], by wram_simp [h1LW], by wram_simp [h1Fr, h1Cnt]; dsimp only [frMid],
    by wram_simp [h1Fr, h1Cnt], by wram_simp [h1Fr, h1Cnt],
    by wram_simp [h1Fr, h1Cnt], by wram_simp [h1Fr, h1Cnt], ?_⟩
  have hupd :=
    ((((Lib.MemUnchangedOutside.refl y1.mem (fr0 + cnt) frMid).update
    (p := fr0 + cnt) (v := fr0 + cnt + 1) (by omega) (by dsimp only [frMid]; omega)).update
    (p := fr0 + cnt + 1) (v := 0) (by omega) (by dsimp only [frMid]; omega)).update
    (p := fr0 + cnt + 2) (v := 1) (by omega) (by dsimp only [frMid]; omega)).update
    (p := fr0 + cnt + 3) (v := 1) (by omega) (by dsimp only [frMid]; omega)
  dsimp only [Data.write, Data.set]
  simpa only [h1Fr, h1Cnt, Nat.add_assoc] using hupd

/-- Helper: each pointer in `y2.mem[fr0..fr0+ntWts.length)` holds the corresponding weight or `1`,
strictly below `frMid`. -/
private theorem capInit_sumArr_spec {I : WeightedInstance} {st capE fr0 : ℕ}
    (hval : I.IsValid) {mem0 mem1 mem2 : ℕ → ℕ}
    (hS : HoldsState mem0 st I.limbWidth capE fr0 (Algorithm.initialWState I))
    (h1Arr : ∀ j (hj : j < (nontermList I).length),
      mem1 (fr0 + j) = mem0 (wtPtrBase st I.n + (nontermList I)[j]))
    (h1Out : Lib.MemUnchangedOutside mem0 mem1 fr0 (fr0 + (nontermList I).length))
    (h2PtrOne : mem2 (fr0 + (nontermList I).length) = fr0 + (nontermList I).length + 1)
    (h2One0 : mem2 (fr0 + (nontermList I).length + 1) = 0)
    (h2One1 : mem2 (fr0 + (nontermList I).length + 2) = 1)
    (h2One2 : mem2 (fr0 + (nontermList I).length + 3) = 1)
    (h2Out : Lib.MemUnchangedOutside mem1 mem2 (fr0 + (nontermList I).length)
      (fr0 + (nontermList I).length + 4)) :
    let ntWts : List ℕ := ((nontermList I).map fun v => I.weights.getD v 0) ++ [1]
    ∀ i (hi : i < ntWts.length),
      Lib.HoldsNum mem2 (mem2 (fr0 + i)) I.limbWidth ntWts[i] ∧
      mem2 (fr0 + i) + 2 + Lib.numDigits I.limbWidth ntWts[i] ≤
        fr0 + (nontermList I).length + 4 := by
  intro ntWts i hi
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  have hfr_ge : stateEnd st I.n capE ≤ fr0 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  have hntWts_len : ntWts.length = (nontermList I).length + 1 := by
    simp only [ntWts, List.length_append, List.length_map, List.length_singleton]
  by_cases hilt : i < (nontermList I).length
  · rw [(h2Out.eq_of_lt (by omega)).trans (h1Arr i hilt)]
    set v := (nontermList I)[i]
    have hv_lt : v < I.n := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hilt)).left
    have hv_w : v < I.weights.length := by rw [hval.weights_length]; exact hv_lt
    have hget_w : ntWts[i] = I.weights[v] := by
      dsimp only [ntWts]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hilt), List.getElem_map]
      exact List.getD_eq_getElem _ _ hv_w
    rw [hget_w]
    have hwv := hS.wt v (by simp only [Algorithm.initialWState]; exact hv_w)
    simp only [Algorithm.initialWState, hnorm_len] at hwv
    have hlen_w := Lib.encodeNum_length I.limbWidth I.weights[v]
    refine ⟨hwv.left.frame fun a h1 h2 =>
        (h2Out.eq_of_lt (by rcases hwv.right with hlt | ⟨_, hle⟩ <;>
          (dsimp only [stateEnd] at hfr_ge; omega))).trans
        (h1Out.eq_of_lt (by rcases hwv.right with hlt | ⟨_, hle⟩ <;>
          (dsimp only [stateEnd] at hfr_ge; omega))), ?_⟩
    rcases hwv.right with hlt | ⟨_, hle⟩ <;> (dsimp only [stateEnd] at hfr_ge; omega)
  · have hieq : i = (nontermList I).length := by omega
    subst hieq
    have hget_one : ntWts[(nontermList I).length] = 1 := by
      dsimp only [ntWts]; rw [List.getElem_append_right (by rw [List.length_map])]
      simp only [List.length_map, Nat.sub_self, List.getElem_singleton]
    rw [h2PtrOne, hget_one]
    have hnd1 : Lib.numDigits I.limbWidth 1 = 1 := by
      unfold Lib.numDigits
      rw [Nat.digits_of_lt (2 ^ I.limbWidth) 1 (by decide) (Nat.one_lt_two_pow (by omega))]; rfl
    exact ⟨holdsNum_one_of_words hℓ h2One0
      (by simpa only [Nat.add_assoc] using h2One1)
      (by simpa only [Nat.add_assoc] using h2One2), by rw [hnd1]⟩

/-- Helper: arithmetic bound combining the instruction counts of all five stages of
`capInitCode`. -/
private theorem capInit_time_bound {I : WeightedInstance} (hval : I.IsValid) :
    let ntWts : List ℕ := ((nontermList I).map fun v => I.weights.getD v 0) ++ [1]
    (14 * I.n + 19) + (16 + ((32 * ntWts.length +
        25 * (ntWts.map (Lib.numDigits I.limbWidth)).sum + 15) + (2 + (I.terminals.length *
        (13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 33) + 6)))) ≤
      79 * I.n + 38 * (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 90 := by
  intro ntWts
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hval.data.terminals_nodup hval.data.terminals_lt
  have hnt_le : (nontermList I).length ≤ I.n := nontermPrefix_length_le I I.n
  have hntWts_len : ntWts.length = (nontermList I).length + 1 := by
    simp only [ntWts, List.length_append, List.length_map, List.length_singleton]
  have hntWts_sum : ntWts.sum = nontermWeightSum I + 1 := by
    simp only [ntWts, List.sum_append, List.sum_singleton]; rfl
  have hdig_sum : (ntWts.map (Lib.numDigits I.limbWidth)).sum ≤
      (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) := by
    have h1 := sum_map_le_mul_of_mem (Lib.numDigits I.limbWidth) ntWts
      (Lib.numDigits I.limbWidth (nontermWeightSum I + 1)) fun wv hwv =>
      numDigits_mono hℓ (hntWts_sum ▸ List.le_sum_of_mem hwv)
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hmul : I.terminals.length *
      (13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 33) ≤
      13 * ((I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1)) + 33 * I.n := by
    have hstep1 := Nat.mul_le_mul_right
      (13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 33) hk_le
    have hring : I.n * (13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 33) +
        13 * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) =
        13 * ((I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1)) + 33 * I.n := by ring
    omega
  have h38 : 38 * (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) =
      38 * ((I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1)) := by ring
  omega

/-- Postcondition of `capInitCode`: preserves `rSt`, advances `rFr` past `W + 1`, and holds
`Algorithm.initialWState (lowerCapacities I)` in memory. -/
structure CapInitPost (I : WeightedInstance) (st capE fr0 : ℕ) (y : Data 28) : Prop where
  /-- Register `rSt` still holds `st`. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Register `rFr` holds the new frontier after storing `W + 1`. -/
  regs_rFr_eq : y.regs rFr = fr0 + (nontermList I).length + 6 +
    Lib.numDigits I.limbWidth (nontermWeightSum I + 1)
  /-- Memory holds `Algorithm.initialWState (lowerCapacities I)` with the updated frontier. -/
  holdsState : HoldsState y.mem st I.limbWidth capE
    (fr0 + (nontermList I).length + 6 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1))
    (Algorithm.initialWState (lowerCapacities I))

/-- Helper: runs `Lib.SumNums.program` and `finishSumCode` in `capInitCode` to compute `W + 1` at
`frMid` and update `HoldsState` to the new frontier `fr'`. -/
private theorem capInit_run_sum {I : WeightedInstance} {w st capE fr0 : ℕ}
    (hval : I.IsValid) (hpow : Fits w (2 ^ I.limbWidth))
    (hfit : Fits w (fr0 + I.n + 6 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1)))
    {y2 : Data 28}
    (h2S : HoldsState y2.mem st I.limbWidth capE (fr0 + (nontermList I).length + 4)
      (Algorithm.initialWState I))
    (h2St : y2.regs rSt = st) (h2K : y2.regs rK = I.terminals.length)
    (h2ArrB : y2.regs (sumBank Lib.SumNums.arrBase) = fr0)
    (h2Len : y2.regs (sumBank Lib.SumNums.len) = (nontermList I).length + 1)
    (h2Ell : y2.regs (sumBank Lib.SumNums.ell) = I.limbWidth)
    (h2FrS : y2.regs (sumBank Lib.SumNums.fr) = fr0 + (nontermList I).length + 4)
    (hsum_arr : ∀ i (hi : i < (((nontermList I).map fun v => I.weights.getD v 0) ++ [1]).length),
      let ptr := y2.mem (fr0 + i)
      Lib.HoldsNum y2.mem ptr I.limbWidth
        ((((nontermList I).map fun v => I.weights.getD v 0) ++ [1])[i]'hi) ∧
      ptr + 2 + Lib.numDigits I.limbWidth
        ((((nontermList I).map fun v => I.weights.getD v 0) ++ [1])[i]'hi) ≤
        fr0 + (nontermList I).length + 4) :
    let frMid := fr0 + (nontermList I).length + 4
    let fr' := fr0 + (nontermList I).length + 6 +
      Lib.numDigits I.limbWidth (nontermWeightSum I + 1)
    let ntWts : List ℕ := ((nontermList I).map fun v => I.weights.getD v 0) ++ [1]
    ∃ y3 y4, ExecWithin w (Lib.SumNums.program.rename sumBank) y2 y3
        (32 * ntWts.length + 25 * (ntWts.map (Lib.numDigits I.limbWidth)).sum + 15) ∧
      ExecWithin w finishSumCode y3 y4 2 ∧
      Lib.HoldsNum y4.mem frMid I.limbWidth (nontermWeightSum I + 1) ∧
      HoldsState y4.mem st I.limbWidth capE fr' (Algorithm.initialWState I) ∧
      y4.regs rSt = st ∧ y4.regs rFr = fr' ∧ y4.regs rK = I.terminals.length ∧
      y4.regs rPtrW = frMid := by
  intro frMid fr' ntWts
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  have hnt_le : (nontermList I).length ≤ I.n := nontermPrefix_length_le I I.n
  have hntWts_len : ntWts.length = (nontermList I).length + 1 := by
    simp only [ntWts, List.length_append, List.length_map, List.length_singleton]
  have hntWts_sum : ntWts.sum = nontermWeightSum I + 1 := by
    simp only [ntWts, List.sum_append, List.sum_singleton]; rfl
  have hsum := Lib.SumNums.exec (w := w) (xs := ntWts) (y2.comap sumBank)
    (by rw [Data.comap_regs, h2Ell]; exact hℓ) (by rw [Data.comap_regs, h2Ell]; exact hpow)
    (by rw [Data.comap_regs, h2Len, hntWts_len])
    (fun i hi => by
      simp only [Data.comap_mem, Data.comap_regs, h2ArrB, h2Ell, h2FrS]; exact hsum_arr i hi)
    (by simp only [Data.comap_regs, h2ArrB, h2FrS, hntWts_len]; omega)
    (fun a ha => by
      rw [Data.comap_mem]; rw [Data.comap_regs, h2FrS] at ha; exact h2S.zero_above a ha)
    (by simp only [Data.comap_regs, h2FrS, h2Ell, hntWts_sum]; exact hfit.of_le (by omega))
  obtain ⟨y3, h3Exec, h3Spec, h3Frame⟩ := ExecWithin.rename_post sumBank_injective hsum
  have hnotSum : ∀ r : Fin 28, 16 ≤ r.1 → ∀ j : Fin 16, sumBank j ≠ r := fun r hr j h => by
    have := congrArg Fin.val h; simp only [sumBank, Fin.val_castAdd] at this; omega
  have h3St : y3.regs rSt = st := (h3Frame rSt (hnotSum rSt (by decide))).trans h2St
  have h3K : y3.regs rK = I.terminals.length := (h3Frame rK (hnotSum rK (by decide))).trans h2K
  have h3OutA : y3.regs (sumBank Lib.SumNums.outAddr) = frMid := by
    simpa only [Data.comap_regs, h2FrS] using h3Spec.out_eq
  have h3FrS : y3.regs (sumBank Lib.SumNums.fr) = fr' := by
    have h := h3Spec.fr_eq
    simp only [Data.comap_regs, h2FrS, h2Ell, hntWts_sum] at h
    dsimp only [frMid, fr'] at h ⊢; omega
  have h3W : Lib.HoldsNum y3.mem frMid I.limbWidth (nontermWeightSum I + 1) := by
    simpa only [Data.comap_mem, Data.comap_regs, h2FrS, h2Ell, hntWts_sum] using h3Spec.holds
  have h3FrameMem : Lib.MemUnchangedOutside y2.mem y3.mem frMid fr' := by
    have h := h3Spec.frame
    simp only [Data.comap_mem, Data.comap_regs, h2FrS, h2Ell, hntWts_sum] at h; exact h
  have h3S : HoldsState y3.mem st I.limbWidth capE fr' (Algorithm.initialWState I) :=
    h2S.frame_above_fr (initialWState_wellFormed hval) (by dsimp only [frMid, fr']; omega)
      (fun p hp => h3FrameMem.eq_of_lt hp)
      (fun p hp => (h3FrameMem.eq_of_ge hp).trans
        (h2S.zero_above p (by dsimp only [frMid, fr'] at hp ⊢; omega)))
  obtain ⟨y4, h4Exec, h4Mem, h4St, h4Fr, h4K, h4PtrW⟩ : ∃ y4, ExecWithin w finishSumCode y3 y4 2 ∧
      y4.mem = y3.mem ∧ y4.regs rSt = st ∧ y4.regs rFr = fr' ∧
      y4.regs rK = I.terminals.length ∧ y4.regs rPtrW = frMid := by
    refine WP.exists_execWithin ?_; unfold finishSumCode
    wram_exec [h3St, h3K, h3OutA, h3FrS]
    exact ⟨rfl, by wram_simp [h3St], by wram_simp [h3FrS], by wram_simp [h3K],
      by wram_simp [h3OutA]⟩
  rw [Data.comap_regs, h2Ell] at h3Exec
  exact ⟨y3, y4, h3Exec, h4Exec, h4Mem ▸ h3W, h4Mem ▸ h3S, h4St, h4Fr, h4K, h4PtrW⟩

/-- End-to-end specification of `capInitCode`: from `HoldsState` for `Algorithm.initialWState I`,
computes `W + 1 = nontermWeightSum I + 1` at the frontier and clamps all capacities to
`min c_t (W + 1)`, producing `HoldsState` for `Algorithm.initialWState (lowerCapacities I)` in
`79 * I.n + 38 * (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 90`
instructions. -/
theorem capInitCode_spec {I : WeightedInstance} {w st capE fr0 : ℕ}
    (hval : I.IsValid)
    (hpow : Fits w (2 ^ I.limbWidth))
    (hfit : Fits w (fr0 + I.n + 6 + Lib.numDigits I.limbWidth (nontermWeightSum I + 1)))
    {s : Data 28} (hS : HoldsState s.mem st I.limbWidth capE fr0 (Algorithm.initialWState I))
    (hrSt : s.regs rSt = st) (hrFr : s.regs rFr = fr0) :
    ∃ y, ExecWithin w capInitCode s y
        (79 * I.n + 38 * (I.n + 1) * Lib.numDigits I.limbWidth (nontermWeightSum I + 1) + 90) ∧
      CapInitPost I st capE fr0 y := by
  let fr' := fr0 + (nontermList I).length + 6 +
    Lib.numDigits I.limbWidth (nontermWeightSum I + 1)
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have hnt_le : (nontermList I).length ≤ I.n := nontermPrefix_length_le I I.n
  have hfr_ge : stateEnd st I.n capE ≤ fr0 := by
    simpa only [Algorithm.initialWState, hnorm_len] using hS.state_end_le
  obtain ⟨y1, h1Exec, h1St, h1Fr, _, h1K, h1LW, h1Cnt, h1Arr, h1Out⟩ :=
    collectNontermWtsCode_spec (hfit.of_le (by omega)) hS hrSt hrFr
  set frMid := fr0 + (nontermList I).length + 4
  obtain ⟨y2, h2Exec, h2St, h2K, h2ArrB, h2Len, h2Ell, h2FrS,
    h2PtrOne, h2One0, h2One1, h2One2, h2Out⟩ :=
    stageSumCode_spec (hfit.of_le (by omega)) h1St h1Fr h1K h1LW h1Cnt
  have h2S : HoldsState y2.mem st I.limbWidth capE frMid (Algorithm.initialWState I) :=
    hS.frame_above_fr (initialWState_wellFormed hval) (by dsimp only [frMid]; omega)
      (fun p hp => (h2Out.eq_of_lt (by omega)).trans (h1Out.eq_of_lt hp))
      (fun p hp => (h2Out.eq_of_ge hp).trans
        ((h1Out.eq_of_ge (by dsimp only [frMid] at hp; omega)).trans (hS.zero_above p (by omega))))
  have hsum_arr := capInit_sumArr_spec hval hS h1Arr h1Out h2PtrOne h2One0 h2One1 h2One2 h2Out
  obtain ⟨y3, y4, h3Exec, h4Exec, h4W, h4S, h4St, h4Fr, h4K, h4PtrW⟩ :=
    capInit_run_sum hval hpow hfit h2S h2St h2K h2ArrB h2Len h2Ell h2FrS hsum_arr
  obtain ⟨y5, h5Exec, h5St, h5Fr, h5S⟩ :=
    clampCapsCode_spec (capE := capE) hval (hfit.of_le (by omega))
      h4W ⟨by omega, by omega⟩ h4S h4St h4Fr h4K h4PtrW
  exact ⟨y5, (h1Exec.seq (h2Exec.seq (h3Exec.seq (h4Exec.seq h5Exec)))).mono
    (capInit_time_bound hval), ⟨h5St, h5Fr, h5S⟩⟩

end Papers.arxiv_2608_30945.RAM.Weighted

end
