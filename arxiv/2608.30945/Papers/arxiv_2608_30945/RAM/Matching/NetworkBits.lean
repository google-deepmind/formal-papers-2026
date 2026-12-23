/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.NetworkMath

import CslibFrontier.Algorithms.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Computing `bitLength` and `limbWidth` of `matchingFlowInstance` in linear time

This file implements `computeMatchingBitsCode` on `Fin 20` (`MatchNetReg`), which from a CSR graph
`Weighted.HoldsCSR mem offPtr edgePtr adj`, word arrays `ps` and `ts`, and frontier `fr` computes:

1. The `0/1` membership table `inTs[u] = if u ∈ ts then 1 else 0` at `[fr, fr + n)`.
2. The binary-logarithm lookup table `logTable[u] = Nat.log 2 u` at `[fr + n, fr + 2 * n + 2)`.
3. `midEdgeCount adj ps ts`, `listLogSum ps`, `midLogSum adj ps ts`, `listLogSum ts`.
4. The exact bit length `(matchingFlowInstance adj ps ts).bitLength` and limb width
   `(matchingFlowInstance adj ps ts).limbWidth` in `O(n + psDegSum adj ps + |ps| + |ts|)` time.

All memory below `fr` and at or above `b = fr + 2 * n + 2` is untouched.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow

/-! ## Register layout (`Fin 20`) shared by `NetworkBits.lean` and `Network.lean` -/

namespace MatchNetReg

/-- Vertex count `n = adj.length` (preserved). -/
abbrev rN : Fin 20 := ⟨0, by decide⟩
/-- CSR offset array base `offPtr` (preserved). -/
abbrev rOff : Fin 20 := ⟨1, by decide⟩
/-- CSR edge array base `edgePtr` (preserved). -/
abbrev rEdge : Fin 20 := ⟨2, by decide⟩
/-- `ps` array base `psPtr` (preserved). -/
abbrev rPsPtr : Fin 20 := ⟨3, by decide⟩
/-- Length `ps.length` (preserved). -/
abbrev rPsLen : Fin 20 := ⟨4, by decide⟩
/-- `ts` array base `tsPtr` (preserved). -/
abbrev rTsPtr : Fin 20 := ⟨5, by decide⟩
/-- Length `ts.length` (preserved). -/
abbrev rTsLen : Fin 20 := ⟨6, by decide⟩
/-- Frontier `fr`, also base of `inTs` (preserved). -/
abbrev rFr : Fin 20 := ⟨7, by decide⟩
/-- Output: window base `b = fr + 2 * n + 2`. -/
abbrev rBase : Fin 20 := ⟨8, by decide⟩
/-- Output: `(matchingFlowInstance adj ps ts).limbWidth`. -/
abbrev rLimb : Fin 20 := ⟨9, by decide⟩
/-- Output: `midEdgeCount adj ps ts`. -/
abbrev rMidE : Fin 20 := ⟨10, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 20 := ⟨11, by decide⟩
/-- Outer loop index. -/
abbrev rIdx : Fin 20 := ⟨12, by decide⟩
/-- Inner loop index. -/
abbrev rInner : Fin 20 := ⟨13, by decide⟩
/-- `logTable` base `fr + n`, or inner loop bound. -/
abbrev rStop : Fin 20 := ⟨14, by decide⟩
/-- Write cursor / accumulator. -/
abbrev rDst : Fin 20 := ⟨15, by decide⟩
/-- Scratch register 1. -/
abbrev rA : Fin 20 := ⟨16, by decide⟩
/-- Scratch register 2. -/
abbrev rB : Fin 20 := ⟨17, by decide⟩
/-- Scratch register 3. -/
abbrev rC : Fin 20 := ⟨18, by decide⟩
/-- Scratch register 4. -/
abbrev rD : Fin 20 := ⟨19, by decide⟩

end MatchNetReg

open MatchNetReg

/-! ## Subprograms -/

/-- Phase 1: fill `inTs[u] = if u ∈ ts then 1 else 0` at `[fr, fr + n)`. -/
@[expose] def buildInTsCode : Code .standard 20 :=
  ram[
    rOne ← #1;
    rIdx ← #0;
    while rIdx < rTsLen do [
      rA ← rTsPtr + rIdx;
      rB ← *rA;
      rA ← rFr + rB;
      *rA ← rOne;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phase 2: compute `rStop = fr + n`, `rBase = fr + 2 * n + 2`, and `logTable[0 .. n + 1]`. -/
@[expose] def buildLogTableCode : Code .standard 20 :=
  ram[
    rStop ← rFr + rN;
    rBase ← rStop + rN;
    rA ← #2;
    rBase ← rBase + rA;
    rInner ← rN + rA;
    rIdx ← #2;
    while rIdx < rInner do [
      rA ← rIdx >>> rOne;
      rA ← rStop + rA;
      rB ← *rA;
      rB ← rB + rOne;
      rA ← rStop + rIdx;
      *rA ← rB;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Inner loop of Phase 3: scan out-neighbours of `p` from `rInner` to `rLimb`. -/
@[expose] def scanPsInnerLoop : Code .standard 20 :=
  ram[
    while rInner < rLimb do [
      rA ← rEdge + rInner;
      rA ← *rA;
      rB ← rFr + rA;
      rB ← *rB;
      if rB = rOne then [
        rMidE ← rMidE + rOne;
        rB ← rStop + rA;
        rB ← *rB;
        rC ← rC + rD;
        rC ← rC + rB
      ] else [
        rB ← rB
      ];
      rInner ← rInner + rOne
    ]
  ]

/-- Setup block of one outer iteration of Phase 3. -/
@[expose] def scanPsOuterPre : Code .standard 20 :=
  ram[
    rA ← rPsPtr + rIdx;
    rA ← *rA;
    rB ← rStop + rA;
    rD ← *rB;
    rDst ← rDst + rD;
    rB ← rOff + rA;
    rInner ← *rB;
    rB ← rB + rOne;
    rLimb ← *rB
  ]

/-- Phase 3 initialization. -/
@[expose] def scanPsInit : Code .standard 20 :=
  ram[ rMidE ← #0; rDst ← #0; rC ← #0; rIdx ← #0 ]

/-- Phase 3 outer loop body. -/
@[expose] def scanPsOuterBody : Code .standard 20 :=
  .seq scanPsOuterPre (.seq scanPsInnerLoop (.op (.bin .add rIdx rIdx rOne)))

/-- Phase 3: scan `ps` and their out-neighbours to accumulate `rMidE`, `rDst` (`listLogSum ps`),
and `rC` (`midLogSum adj ps ts`). -/
@[expose] def scanPsMidCode : Code .standard 20 :=
  .seq scanPsInit (.loop (.lt rIdx rPsLen) scanPsOuterBody)

/-- Phase 4: accumulate `rD = listLogSum ts`. -/
@[expose] def scanTsLogCode : Code .standard 20 :=
  ram[
    rD ← #0;
    rIdx ← #0;
    while rIdx < rTsLen do [
      rA ← rTsPtr + rIdx;
      rA ← *rA;
      rB ← rStop + rA;
      rB ← *rB;
      rD ← rD + rB;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phase 5a: sum the linear and table-lookup contributions to `bitLength` into `rDst`. -/
@[expose] def assembleBaseBitsCode : Code .standard 20 :=
  ram[
    rDst ← rDst + rC;
    rDst ← rDst + rD;
    rA ← #10;
    rB ← rA * rMidE;
    rDst ← rDst + rB;
    rB ← rStop + rN;
    rB ← *rB;
    rDst ← rDst + rB;
    rB ← rB + rA;
    rB ← rPsLen * rB;
    rDst ← rDst + rB;
    rB ← rStop + rN;
    rB ← rB + rOne;
    rB ← *rB;
    rDst ← rDst + rB;
    rB ← rB + rA;
    rB ← rTsLen * rB;
    rDst ← rDst + rB;
    rA ← #2;
    rB ← rN + rA;
    rB ← rA * rB;
    rDst ← rDst + rB;
    rA ← #14;
    rDst ← rDst + rA
  ]

/-- Add `Nat.log 2 rA` into `rDst` using `rB` as scratch. -/
@[expose] def addLogCode : Code .standard 20 :=
  .seq (.op (.const rB 0))
    (.seq (.loop (.lt rOne rA) ram[ rA ← rA >>> rOne; rB ← rB + rOne ])
      (.op (.bin .add rDst rDst rB)))

/-- Phase 5b step 1: add `Nat.log 2 (n + 2)` to `rDst`. -/
@[expose] def addLogN2Code : Code .standard 20 :=
  .seq ram[ rA ← #2; rA ← rN + rA ] addLogCode

/-- Phase 5b step 2: add `Nat.log 2 M_I` to `rDst`. -/
@[expose] def addLogMICode : Code .standard 20 :=
  .seq ram[ rA ← rPsLen + rMidE; rA ← rA + rTsLen; rA ← rA + rOne ] addLogCode

/-- Phase 5b step 3: add `Nat.log 2 ts.length` to `rDst`. -/
@[expose] def addLogTsCode : Code .standard 20 :=
  .seq (.op (.copy rA rTsLen)) addLogCode

/-- Phase 5b step 4: compute `rLimb = Nat.log 2 rDst + 1`. -/
@[expose] def computeLimbFromDstCode : Code .standard 20 :=
  .seq (.seq (.op (.copy rA rDst)) (.op (.const rLimb 0)))
    (.seq (.loop (.lt rOne rA) ram[ rA ← rA >>> rOne; rLimb ← rLimb + rOne ])
      (.op (.bin .add rLimb rLimb rOne)))

/-- Phase 5b: add `Nat.log 2 (n + 2) + Nat.log 2 M_I + Nat.log 2 tLen` and compute
`rLimb = Nat.log 2 bitLength + 1`. -/
@[expose] def assembleLogBitsCode : Code .standard 20 :=
  .seq addLogN2Code (.seq addLogMICode (.seq addLogTsCode computeLimbFromDstCode))

/-- Complete bit-length and limb-width preprocessing subroutine for `matchingFlowInstance`. -/
@[expose] def computeMatchingBitsCode : Code .standard 20 :=
  ram[
    ⟪buildInTsCode⟫;
    ⟪buildLogTableCode⟫;
    ⟪scanPsMidCode⟫;
    ⟪scanTsLogCode⟫;
    ⟪assembleBaseBitsCode⟫;
    ⟪assembleLogBitsCode⟫
  ]

/-- `computeMatchingBitsCode` is `rand`-free. -/
theorem isRandFree_computeMatchingBitsCode : computeMatchingBitsCode.IsRandFree := by
  decide +kernel

/-! ## Input and output predicates -/

/-- Precondition bundle for `computeMatchingBitsCode` and `writeMatchingNetworkCSRCode`. -/
structure MatchNetInput (w : ℕ) (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (x : Data 20) : Prop where
  /-- Input registers match the CSR graph, vertex arrays, and frontier. -/
  regs : x.regs rN = adj.length ∧ x.regs rOff = offPtr ∧ x.regs rEdge = edgePtr ∧
    x.regs rPsPtr = psPtr ∧ x.regs rPsLen = ps.length ∧
    x.regs rTsPtr = tsPtr ∧ x.regs rTsLen = ts.length ∧ x.regs rFr = fr
  /-- CSR adjacency lists of `adj`. -/
  csr : Weighted.HoldsCSR x.mem offPtr edgePtr adj
  /-- Array `ps` stored at `psPtr`. -/
  holds_ps : Block.HoldsList psPtr ps x.mem
  /-- Array `ts` stored at `tsPtr`. -/
  holds_ts : Block.HoldsList tsPtr ts x.mem
  /-- Every entry of `ps` is a valid vertex `< adj.length`. -/
  ps_lt : ∀ p ∈ ps, p < adj.length
  /-- Every entry of `ts` is a valid vertex `< adj.length`. -/
  ts_lt : ∀ t ∈ ts, t < adj.length
  /-- Every out-neighbour in `adj` is a valid vertex `< adj.length`. -/
  adj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length
  /-- All input arrays lie strictly below the frontier `fr`. -/
  below_fr : offPtr + adj.length + 1 ≤ fr ∧ edgePtr + edgeCount adj ≤ fr ∧
    psPtr + ps.length ≤ fr ∧ tsPtr + ts.length ≤ fr
  /-- Frontier invariant: all cells `≥ fr` hold `0`. -/
  zero_above : ∀ a, fr ≤ a → x.mem a = 0
  /-- Scratch region `[fr, fr + 2 * n + 2)` fits in `w` bits. -/
  fits_fr : fr + 2 * adj.length + 2 < 2 ^ w
  /-- `bitLength` fits in `w` bits. -/
  fits_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w

/-- Postcondition of `computeMatchingBitsCode`. -/
structure MatchBitsPost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem₀ : ℕ → ℕ) (y : Data 20) : Prop where
  /-- Preserved input registers. -/
  regs_in : y.regs rN = adj.length ∧ y.regs rOff = offPtr ∧ y.regs rEdge = edgePtr ∧
    y.regs rPsPtr = psPtr ∧ y.regs rPsLen = ps.length ∧
    y.regs rTsPtr = tsPtr ∧ y.regs rTsLen = ts.length ∧ y.regs rFr = fr
  /-- Computed outputs: window base `b`, `limbWidth`, `midEdgeCount`, and `rOne = 1`. -/
  regs_out : y.regs rBase = fr + 2 * adj.length + 2 ∧
    y.regs rLimb = (matchingFlowInstance adj ps ts).limbWidth ∧
    y.regs rMidE = midEdgeCount adj ps ts ∧ y.regs rOne = 1
  /-- Membership flags `inTs` at `[fr, fr + n)`. -/
  in_ts : ∀ u < adj.length, y.mem (fr + u) = if u ∈ ts then 1 else 0
  /-- Memory below `fr` is unchanged. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above `b = fr + 2 * n + 2` is still `0`. -/
  zero_above_base : ∀ a, fr + 2 * adj.length + 2 ≤ a → y.mem a = 0

/-! ## Pure helper lemmas -/

/-- `shiftLoop` works for all `n : ℕ` (including `n = 0`). -/
private theorem shiftLoop_exec_any {r w n : ℕ} {one rem idx : Fin r}
    (hor : one ≠ rem) (hoi : one ≠ idx) (hri : rem ≠ idx) {x : Data r}
    (hone : x.regs one = 1) (hrem : x.regs rem = n) (hidx : x.regs idx = 0)
    (hn_fit : Fits w n) (hlg_fit : Fits w (Nat.log 2 n)) :
    ∃ y, ExecWithin (B := .standard) w
        (.loop (.lt one rem) ram[rem ← rem >>> one; idx ← idx + one]) x y
        (4 * Nat.log 2 n + 2) ∧
      y.mem = x.mem ∧ y.regs idx = Nat.log 2 n ∧
      ∀ i, i ≠ rem → i ≠ idx → y.regs i = x.regs i := by
  by_cases hn : 1 ≤ n
  · exact Cslib.Algorithms.WordRAM.NatLog.shiftLoop_exec hor hoi hri hn hone hrem hidx
      hn_fit hlg_fit
  · obtain rfl : n = 0 := by omega
    have hfalse : ¬ (Cond.lt one rem).Holds x := by
      simp only [Cond.holds_lt, hone, hrem]; omega
    exact ⟨x, (ExecWithin.loop_exit hfalse).mono (by simp only [Nat.log_zero_right]; omega),
      rfl, by simp only [hidx, Nat.log_zero_right], fun _ _ _ => rfl⟩

/-- Linear upper bound on `Nat.log 2 (matchingFlowInstance adj ps ts).bitLength`. -/
private theorem log_bitLength_le {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    Nat.log 2 (matchingFlowInstance adj ps ts).bitLength ≤
      2 * (adj.length + ps.length + midEdgeCount adj ps ts + ts.length) + 12 := by
  set n := adj.length
  set em := midEdgeCount adj ps ts
  set S := n + ps.length + em + ts.length
  have hbl := matchingFlowInstance_bitLength_le hps_lt hts_lt
  have hlogS : Nat.log 2 (S + 2) ≤ S + 2 := Nat.log_le_self 2 (S + 2)
  have hlin : 2 * n + 10 * (ps.length + em + ts.length) + 18 ≤ 10 * S + 18 := by omega
  have hcoef : 2 * (ps.length + em + ts.length) + 5 ≤ 2 * S + 5 := by omega
  have hmul : (2 * (ps.length + em + ts.length) + 5) * Nat.log 2 (S + 2) ≤
      (2 * S + 5) * (S + 2) := Nat.mul_le_mul hcoef hlogS
  have hquad : (matchingFlowInstance adj ps ts).bitLength ≤ 4 * (S + 5) ^ 2 := by
    have hexp1 : (2 * S + 5) * (S + 2) = 2 * S * S + 9 * S + 10 := by ring
    have hexp2 : 4 * (S + 5) ^ 2 = 4 * S * S + 40 * S + 100 := by ring
    nlinarith
  have hpow : 4 * (S + 5) ^ 2 < 2 ^ (2 * S + 13) := by
    have h1 : S + 5 < 2 ^ (S + 5) := Nat.lt_two_pow_self
    have h2 : (S + 5) ^ 2 < (2 ^ (S + 5)) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
    have h4 : 4 * (2 ^ (S + 5)) ^ 2 = 2 ^ (2 * S + 12) := by
      rw [← Nat.pow_mul, show 4 = 2 ^ 2 by decide, ← Nat.pow_add]
      congr 1; omega
    have h5 : 2 ^ (2 * S + 12) < 2 ^ (2 * S + 13) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hne : (matchingFlowInstance adj ps ts).bitLength ≠ 0 := by
    have := matchingFlowInstance_bitLength_ge adj ps ts; omega
  have hle := Nat.log_lt_of_lt_pow hne (lt_of_le_of_lt hquad hpow)
  omega

/-- Prefix sum of `l.map f` at `i + 1` adds `f l[i]` to the prefix sum at `i`. -/
private theorem sum_map_take_succ {α : Type*} (l : List α) (f : α → ℕ) {i : ℕ} (hi : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- Extending the prefix of `ps` by one pre-terminal increases `midEdgeCount` by its edges into
`ts`. -/
private theorem midEdgeCount_take_succ (adj : List (List ℕ)) (ps ts : List ℕ)
    {i : ℕ} (hi : i < ps.length) :
    midEdgeCount adj (ps.take (i + 1)) ts =
      midEdgeCount adj (ps.take i) ts + ((adj.getD ps[i] []).filter (· ∈ ts)).length := by
  unfold midEdgeCount
  exact sum_map_take_succ ps (fun p => ((adj.getD p []).filter (· ∈ ts)).length) hi

/-- Extending the prefix of `ps` by one pre-terminal increases `midLogSum` by its arc bit-length
contribution. -/
private theorem midLogSum_take_succ (adj : List (List ℕ)) (ps ts : List ℕ)
    {i : ℕ} (hi : i < ps.length) :
    midLogSum adj (ps.take (i + 1)) ts =
      midLogSum adj (ps.take i) ts +
        (((adj.getD ps[i] []).filter (· ∈ ts)).map fun t => Nat.log 2 ps[i] + Nat.log 2 t).sum := by
  unfold midLogSum
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.sum_append,
    List.flatMap_singleton]

/-- `midEdgeCount` on a prefix of `ps` is bounded by `midEdgeCount` on all of `ps`. -/
private theorem midEdgeCount_take_le (adj : List (List ℕ)) (ps ts : List ℕ) (i : ℕ) :
    midEdgeCount adj (ps.take i) ts ≤ midEdgeCount adj ps ts := by
  unfold midEdgeCount
  have hsp : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
  conv_rhs => rw [hsp]
  rw [List.map_append, List.sum_append]
  omega

/-- `midLogSum` on a prefix of `ps` is bounded by `midLogSum` on all of `ps`. -/
private theorem midLogSum_take_le (adj : List (List ℕ)) (ps ts : List ℕ) (i : ℕ) :
    midLogSum adj (ps.take i) ts ≤ midLogSum adj ps ts := by
  unfold midLogSum
  have hsp : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
  conv_rhs => rw [hsp]
  rw [List.flatMap_append, List.sum_append]
  omega

/-- `listLogSum` on a prefix of `l` is bounded by `listLogSum` on all of `l`. -/
private theorem listLogSum_take_le (l : List ℕ) (i : ℕ) :
    listLogSum (l.take i) ≤ listLogSum l := by
  unfold listLogSum
  have hsp : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  conv_rhs => rw [hsp]
  rw [List.map_append, List.sum_append]
  omega

/-- Extending the prefix of `ps` by `ps[i]` increases `psDegSum` by the out-degree of `ps[i]`. -/
private theorem psDegSum_take_succ (adj : List (List ℕ)) (ps : List ℕ) {i : ℕ}
    (hi : i < ps.length) :
    psDegSum adj (ps.take (i + 1)) = psDegSum adj (ps.take i) + (adj.getD ps[i] []).length := by
  unfold psDegSum
  exact sum_map_take_succ ps (fun p => (adj.getD p []).length) hi

/-- `psDegSum` on a prefix of `ps` is bounded by `psDegSum` on all of `ps`. -/
private theorem psDegSum_take_le (adj : List (List ℕ)) (ps : List ℕ) (i : ℕ) :
    psDegSum adj (ps.take i) ≤ psDegSum adj ps := by
  unfold psDegSum
  have hsp : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
  conv_rhs => rw [hsp]
  rw [List.map_append, List.sum_append]
  omega

/-! ## Phase 1: `buildInTsCode` -/

/-- Shared preserved-register bundle for `computeMatchingBitsCode`. -/
private structure BaseRegs (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (d : Data 20) : Prop where
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offPtr
  rEdge_eq : d.regs rEdge = edgePtr
  rPsPtr_eq : d.regs rPsPtr = psPtr
  rPsLen_eq : d.regs rPsLen = ps.length
  rTsPtr_eq : d.regs rTsPtr = tsPtr
  rTsLen_eq : d.regs rTsLen = ts.length
  rFr_eq : d.regs rFr = fr
  rOne_eq : d.regs rOne = 1

/-- Transfer `BaseRegs` across states that agree on the nine base registers. -/
private theorem BaseRegs.of_regs {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {d d' : Data 20}
    (hb : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d)
    (h : ∀ r, r = rN ∨ r = rOff ∨ r = rEdge ∨ r = rPsPtr ∨ r = rPsLen ∨
      r = rTsPtr ∨ r = rTsLen ∨ r = rFr ∨ r = rOne → d'.regs r = d.regs r) :
    BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d' :=
  ⟨(h rN (by simp only [true_or])).trans hb.rN_eq,
   (h rOff (by simp only [true_or, or_true])).trans hb.rOff_eq,
   (h rEdge (by simp only [true_or, or_true])).trans hb.rEdge_eq,
   (h rPsPtr (by simp only [true_or, or_true])).trans hb.rPsPtr_eq,
   (h rPsLen (by simp only [true_or, or_true])).trans hb.rPsLen_eq,
   (h rTsPtr (by simp only [true_or, or_true])).trans hb.rTsPtr_eq,
   (h rTsLen (by simp only [true_or, or_true])).trans hb.rTsLen_eq,
   (h rFr (by simp only [true_or, or_true])).trans hb.rFr_eq,
   (h rOne (by simp only [or_true])).trans hb.rOne_eq⟩

/-- Loop invariant for `buildInTsCode`: populates the `inTs[0 .. n - 1]` indicator array. -/
private structure InTsInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d
  idx_le : d.regs rIdx ≤ ts.length
  in_ts : ∀ u < adj.length, d.mem (fr + u) = if u ∈ ts.take (d.regs rIdx) then 1 else 0
  frame_out : ∀ a, a < fr ∨ fr + adj.length ≤ a → d.mem a = mem₀ a

/-- Helper: one iteration of the `buildInTsCode` loop body. -/
private theorem buildInTs_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hts_mem : Block.HoldsList tsPtr ts mem₀)
    (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hts_fr : tsPtr + ts.length ≤ fr)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hI : InTsInv adj ps ts offPtr edgePtr psPtr tsPtr fr mem₀ d)
    (hc : (Cond.lt rIdx rTsLen).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rTsPtr + rIdx; rB ← *rA; rA ← rFr + rB; *rA ← rOne; rIdx ← rIdx + rOne
      ] d z 5 ∧
      InTsInv adj ps ts offPtr edgePtr psPtr tsPtr fr mem₀ z ∧
      ts.length - z.regs rIdx < ts.length - d.regs rIdx := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hI.base
  have hhi : d.regs rIdx < ts.length := by simpa only [Cond.holds_lt, hrTsLen] using hc
  set i := d.regs rIdx with hidx_eq
  have hts_val : d.mem (tsPtr + i) = ts[i] := by
    rw [hI.frame_out (tsPtr + i) (.inl (by omega))]; exact hts_mem.get i hhi
  have ht_lt : ts[i] < adj.length := hts_lt _ (List.getElem_mem hhi)
  have hf_a1 : Fits w (tsPtr + i) := fits_iff.mpr (by omega)
  have hf_a2 : Fits w (fr + ts[i]) := fits_iff.mpr (by omega)
  have hf_i1 : Fits w (i + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
    hidx_eq.symm, hts_val]
  refine ⟨⟨hI.base.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp; omega, fun u hu => ?_, fun a ha => ?_⟩, by wram_simp; omega⟩
  · by_cases hut : u = ts[i]
    · subst hut
      wram_simp [hidx_eq.symm, List.take_succ_eq_append_getElem hhi,
        List.mem_append, List.mem_singleton, or_true]
    · wram_simp [hidx_eq.symm, show fr + u ≠ fr + ts[i] by omega,
        List.take_succ_eq_append_getElem hhi, List.mem_append, List.mem_singleton, hut, or_false]
      exact hI.in_ts u hu
  · wram_simp [show a ≠ fr + ts[i] by omega, hI.frame_out a ha]

/-- Specification of `buildInTsCode`: fills `inTs[u] = 1` iff `u ∈ ts` for all `u < n`. -/
private theorem buildInTsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hin : MatchNetInput w adj ps ts offPtr edgePtr psPtr tsPtr fr x) :
    ∃ y, ExecWithin w buildInTsCode x y (7 * ts.length + 4) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      (∀ u < adj.length, y.mem (fr + u) = if u ∈ ts then 1 else 0) ∧
      (∀ a, a < fr ∨ fr + adj.length ≤ a → y.mem a = x.mem a) := by
  have h18 : 18 ≤ (matchingFlowInstance adj ps ts).bitLength := by
    have := matchingFlowInstance_bitLength_ge adj ps ts; omega
  have hf1 : Fits w 1 := fits_iff.mpr (by have := hin.fits_bits; omega)
  have hf0 : Fits w 0 := fits_iff.mpr (by have := hin.fits_bits; omega)
  obtain ⟨hN, hOff, hEdge, hPsPtr, hPsLen, hTsPtr, hTsLen, hFr⟩ := hin.regs
  obtain ⟨_, _, _, hts_fr⟩ := hin.below_fr
  unfold buildInTsCode
  wram_exec [hN, hOff, hEdge, hPsPtr, hPsLen, hTsPtr, hTsLen, hFr]
  let I := InTsInv adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem
  refine WP.of_spec (ExecWithin.loop_invariant (T := 5) I (fun d => ts.length - d.regs rIdx)
    (fun _ hI hc => buildInTs_step hin.holds_ts hin.ts_lt hts_fr hin.fits_fr hI hc) ?_) ?_
  · refine ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp⟩,
      by wram_simp; omega, fun u hu => ?_, fun a _ => by wram_simp⟩
    wram_simp [List.take_zero, List.not_mem_nil, hin.zero_above (fr + u) (by omega)]
  · rintro y ⟨hI, hnc⟩
    have hge : ts.length ≤ y.regs rIdx := by
      simpa only [Cond.holds_lt, hI.base.rTsLen_eq, not_lt] using hnc
    have heq : y.regs rIdx = ts.length := by have := hI.idx_le; omega
    refine ⟨by wram_simp; omega, hI.base, fun u hu => ?_, hI.frame_out⟩
    simpa only [heq, List.take_length] using hI.in_ts u hu

/-! ## Phase 2: `buildLogTableCode` -/

/-- Loop invariant for `buildLogTableCode`: tabulates `Nat.log 2 (v + 1)` for `v < n`. -/
private structure LogTblInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem₁ : ℕ → ℕ) (d : Data 20) : Prop where
  base : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d
  rStop_eq : d.regs rStop = fr + adj.length
  rBase_eq : d.regs rBase = fr + 2 * adj.length + 2
  rInner_eq : d.regs rInner = adj.length + 2
  two_le_idx : 2 ≤ d.regs rIdx
  idx_le : d.regs rIdx ≤ adj.length + 2
  tbl : ∀ u < d.regs rIdx, d.mem (fr + adj.length + u) = Nat.log 2 u
  frame_out : ∀ a, a < fr + adj.length ∨ fr + 2 * adj.length + 2 ≤ a → d.mem a = mem₁ a

/-- Helper: one iteration of the `buildLogTableCode` loop body. -/
private theorem buildLogTable_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {mem₁ : ℕ → ℕ} {d : Data 20}
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hI : LogTblInv adj ps ts offPtr edgePtr psPtr tsPtr fr mem₁ d)
    (hc : (Cond.lt rIdx rInner).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rIdx >>> rOne; rA ← rStop + rA; rB ← *rA; rB ← rB + rOne;
        rA ← rStop + rIdx; *rA ← rB; rIdx ← rIdx + rOne
      ] d z 7 ∧
      LogTblInv adj ps ts offPtr edgePtr psPtr tsPtr fr mem₁ z ∧
      adj.length + 2 - z.regs rIdx < adj.length + 2 - d.regs rIdx := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hI.base
  have hhi : d.regs rIdx < adj.length + 2 := by
    simpa only [Cond.holds_lt, hI.rInner_eq] using hc
  set u := d.regs rIdx with hu_eq
  have hge2 : 2 ≤ u := hI.two_le_idx
  have hshr : u >>> 1 = u / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hlog_prev : d.mem (fr + adj.length + u / 2) = Nat.log 2 (u / 2) := hI.tbl _ (by omega)
  have hlog_eq : Nat.log 2 (u / 2) + 1 = Nat.log 2 u :=
    (Nat.log_of_one_lt_of_le (by decide) hge2).symm
  have hlog_lt : Nat.log 2 u < 2 ^ w := lt_of_le_of_lt (Nat.log_le_self 2 u) (by omega)
  have hf_half : Fits w (u / 2) := fits_iff.mpr (by omega)
  have hf_a1 : Fits w (fr + adj.length + u / 2) := fits_iff.mpr (by omega)
  have hf_lv : Fits w (Nat.log 2 (u / 2) + 1) := fits_iff.mpr (by omega)
  have hf_a2 : Fits w (fr + adj.length + u) := fits_iff.mpr (by omega)
  have hf_u1 : Fits w (u + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
    hu_eq.symm, hI.rStop_eq, hI.rBase_eq, hI.rInner_eq, hshr, hlog_prev]
  refine ⟨⟨hI.base.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp [hI.rStop_eq], by wram_simp [hI.rBase_eq], by wram_simp [hI.rInner_eq],
    by wram_simp; omega, by wram_simp; omega, fun v hv => ?_, fun a ha => ?_⟩,
    by wram_simp; omega⟩
  · wram_simp [hu_eq.symm] at hv
    by_cases hvu : v = u
    · subst hvu; wram_simp [hlog_eq]
    · wram_simp [show fr + adj.length + v ≠ fr + adj.length + u by omega]
      exact hI.tbl v (by omega)
  · wram_simp [show a ≠ fr + adj.length + u by omega, hI.frame_out a ha]

/-- Specification of `buildLogTableCode`: fills `logTbl[v] = Nat.log 2 (v + 1)` for `v < n`. -/
private theorem buildLogTableCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hzero : ∀ a, fr + adj.length ≤ a → x.mem a = 0)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w) :
    ∃ y, ExecWithin w buildLogTableCode x y (9 * adj.length + 8) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rStop = fr + adj.length ∧
      y.regs rBase = fr + 2 * adj.length + 2 ∧
      (∀ u < adj.length + 2, y.mem (fr + adj.length + u) = Nat.log 2 u) ∧
      (∀ a, a < fr + adj.length ∨ fr + 2 * adj.length + 2 ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hN, hOff, hEdge, hPsPtr, hPsLen, hTsPtr, hTsLen, hFr, hOne⟩ := hbase
  have hf2 : Fits w 2 := fits_iff.mpr (by omega)
  have hf_stop : Fits w (fr + adj.length) := fits_iff.mpr (by omega)
  have hf_b0 : Fits w (fr + adj.length + adj.length) := fits_iff.mpr (by omega)
  have hf_b : Fits w (fr + adj.length + adj.length + 2) := fits_iff.mpr (by omega)
  have hf_n2 : Fits w (adj.length + 2) := fits_iff.mpr (by omega)
  unfold buildLogTableCode
  wram_exec [hN, hOff, hEdge, hPsPtr, hPsLen, hTsPtr, hTsLen, hFr, hOne]
  let I := LogTblInv adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem
  refine WP.of_spec (ExecWithin.loop_invariant (T := 7) I (fun d => adj.length + 2 - d.regs rIdx)
    (fun _ hI hc => buildLogTable_step hfit_fr hI hc) ?_) ?_
  · refine ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption⟩,
      by wram_simp, by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp,
      fun u hu => ?_, fun a _ => by wram_simp⟩
    wram_simp at hu ⊢
    rw [hzero (fr + adj.length + u) (by omega)]
    have : u = 0 ∨ u = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · rintro y ⟨hI, hnc⟩
    have hge : adj.length + 2 ≤ y.regs rIdx := by
      simpa only [Cond.holds_lt, hI.rInner_eq, not_lt] using hnc
    refine ⟨by wram_simp; omega, hI.base, hI.rStop_eq, hI.rBase_eq,
      fun u hu => hI.tbl u (by omega), hI.frame_out⟩

/-! ## Phase 3: `scanPsMidCode` -/

/-- Inner-loop invariant for `scanPsMidCode`: scans the outgoing CSR edges of one pre-terminal
`p` to accumulate `midEdgeCount` and `midLogSum`. -/
private structure ScanInnerInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr p e0 e1 : ℕ) (m0 c0 : ℕ) (mem : ℕ → ℕ)
    (d : Data 20) : Prop where
  base : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d
  rStop_eq : d.regs rStop = fr + adj.length
  rBase_eq : d.regs rBase = fr + 2 * adj.length + 2
  rLimb_eq : d.regs rLimb = e1
  rD_eq : d.regs rD = Nat.log 2 p
  mem_eq : d.mem = mem
  e_ge : e0 ≤ d.regs rInner
  e_le : d.regs rInner ≤ e1
  mid_eq : d.regs rMidE = m0 + (((adj.getD p []).take (d.regs rInner - e0)).filter (· ∈ ts)).length
  log_eq : d.regs rC = c0 +
    ((((adj.getD p []).take (d.regs rInner - e0)).filter (· ∈ ts)).map
      fun t => Nat.log 2 p + Nat.log 2 t).sum

/-- Helper: one step of `scanPsInnerLoop` when neighbour `t = adj[p][e - e0]` lies in `ts`. -/
private theorem scanPsInner_step_in {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p m0 c0 idx₀ dst₀ e t : ℕ} {mem : ℕ → ℕ} {d : Data 20}
    (hlt : e < Weighted.csrOffset adj (p + 1))
    (he_eq_r : d.regs rInner = e) (ht_mem : t ∈ ts)
    (htake : (adj.getD p []).take (e - Weighted.csrOffset adj p + 1) =
      (adj.getD p []).take (e - Weighted.csrOffset adj p) ++ [t])
    (ht_eq : d.mem (edgePtr + e) = t) (hfl1 : d.mem (fr + t) = 1)
    (hlt_eq : d.mem (fr + adj.length + t) = Nat.log 2 t)
    (hI : ScanInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p
      (Weighted.csrOffset adj p) (Weighted.csrOffset adj (p + 1)) m0 c0 mem d)
    (hidx_eq : d.regs rIdx = idx₀) (hdst_eq : d.regs rDst = dst₀)
    (hfits : Fits w (edgePtr + e) ∧ Fits w (fr + t) ∧ Fits w (fr + adj.length + t) ∧
      Fits w (d.regs rMidE + 1) ∧ Fits w (d.regs rC + Nat.log 2 p) ∧
      Fits w (d.regs rC + Nat.log 2 p + Nat.log 2 t) ∧ Fits w (e + 1)) :
    ∃ z, ExecWithin w ram[
        rA ← rEdge + rInner; rA ← *rA; rB ← rFr + rA; rB ← *rB;
        if rB = rOne then [
          rMidE ← rMidE + rOne; rB ← rStop + rA; rB ← *rB; rC ← rC + rD; rC ← rC + rB
        ] else [ rB ← rB ];
        rInner ← rInner + rOne] d z 12 ∧
      (ScanInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p
        (Weighted.csrOffset adj p) (Weighted.csrOffset adj (p + 1)) m0 c0 mem z ∧
        z.regs rIdx = idx₀ ∧ z.regs rDst = dst₀) ∧
      Weighted.csrOffset adj (p + 1) - z.regs rInner <
        Weighted.csrOffset adj (p + 1) - d.regs rInner := by
  set e0 := Weighted.csrOffset adj p; set j := e - e0
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hI.base
  obtain ⟨hf_ea, hf_fa, hf_la, hf_m1, hf_c1, hf_c2, hf_e1⟩ := hfits
  have hstep_m : (((adj.getD p []).take (j + 1)).filter (· ∈ ts)).length =
      (((adj.getD p []).take j).filter (· ∈ ts)).length + 1 := by
    simp only [htake, List.filter_append, List.length_append, List.filter_cons,
      decide_eq_true ht_mem, ↓reduceIte, List.filter_nil, List.length_singleton]
  have hstep_c : ((((adj.getD p []).take (j + 1)).filter (· ∈ ts)).map
      fun u => Nat.log 2 p + Nat.log 2 u).sum =
      ((((adj.getD p []).take j).filter (· ∈ ts)).map
        fun u => Nat.log 2 p + Nat.log 2 u).sum + (Nat.log 2 p + Nat.log 2 t) := by
    simp only [htake, List.filter_append, List.map_append, List.sum_append, List.filter_cons,
      decide_eq_true ht_mem, ↓reduceIte, List.filter_nil, List.map_singleton, List.sum_singleton]
  refine WP.exists_execWithin ?_
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
    he_eq_r, hI.rStop_eq, hI.rBase_eq, hI.rLimb_eq, hI.rD_eq, ht_eq, hfl1, hlt_eq]
  refine ⟨⟨⟨hI.base.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp [hI.rStop_eq], by wram_simp [hI.rBase_eq], by wram_simp [hI.rLimb_eq],
    by wram_simp [hI.rD_eq], by wram_simp [hI.mem_eq],
    by wram_simp; have := hI.e_ge; omega, by wram_simp; omega, ?_, ?_⟩,
    by wram_simp [hidx_eq], by wram_simp [hdst_eq]⟩, by wram_simp; omega⟩
  · wram_simp [hI.mid_eq, he_eq_r]
    rw [show e + 1 - e0 = j + 1 by have := hI.e_ge; omega, show e - e0 = j from rfl, hstep_m]
    omega
  · wram_simp [hI.log_eq, he_eq_r]
    rw [show e + 1 - e0 = j + 1 by have := hI.e_ge; omega, show e - e0 = j from rfl, hstep_c]
    omega

/-- Helper: word-size fit bundle for the `t ∈ ts` branch of `scanPsInner_step`. -/
private theorem scanPsInner_mem_fits {w p j t m0 c0 : ℕ} {l ts : List ℕ}
    (ht_mem : t ∈ ts) (htake : l.take (j + 1) = l.take j ++ [t])
    (hfit_m : m0 + (l.filter (· ∈ ts)).length < 2 ^ w)
    (hfit_c : c0 + ((l.filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum < 2 ^ w) :
    Fits w (m0 + ((l.take j).filter (· ∈ ts)).length + 1) ∧
      Fits w (c0 + (((l.take j).filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum +
        Nat.log 2 p) ∧
      Fits w (c0 + (((l.take j).filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum +
        Nat.log 2 p + Nat.log 2 t) := by
  have h1 : ((l.take (j + 1)).filter (· ∈ ts)).length ≤ (l.filter (· ∈ ts)).length := by
    conv_rhs => rw [← List.take_append_drop (j + 1) l, List.filter_append, List.length_append]
    omega
  have h2 : (((l.take (j + 1)).filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum ≤
      ((l.filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum := by
    conv_rhs => rw [← List.take_append_drop (j + 1) l, List.filter_append,
      List.map_append, List.sum_append]
    omega
  have hm : ((l.take (j + 1)).filter (· ∈ ts)).length =
      ((l.take j).filter (· ∈ ts)).length + 1 := by
    simp only [htake, List.filter_append, List.length_append, List.filter_cons,
      decide_eq_true ht_mem, ↓reduceIte, List.filter_nil, List.length_singleton]
  have hc : (((l.take (j + 1)).filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum =
      (((l.take j).filter (· ∈ ts)).map fun u => Nat.log 2 p + Nat.log 2 u).sum +
        (Nat.log 2 p + Nat.log 2 t) := by
    simp only [htake, List.filter_append, List.map_append, List.sum_append, List.filter_cons,
      decide_eq_true ht_mem, ↓reduceIte, List.filter_nil, List.map_singleton, List.sum_singleton]
  exact ⟨fits_iff.mpr (by omega), fits_iff.mpr (by omega), fits_iff.mpr (by omega)⟩

/-- Helper: one iteration of the `scanPsInnerLoop` loop body. -/
private theorem scanPsInner_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p m0 c0 idx₀ dst₀ : ℕ} {mem : ℕ → ℕ} {d : Data 20}
    (hp : p < adj.length)
    (hcsr : Weighted.HoldsCSR mem offPtr edgePtr adj)
    (hinTs : ∀ u < adj.length, mem (fr + u) = if u ∈ ts then 1 else 0)
    (hlogTbl : ∀ u < adj.length + 2, mem (fr + adj.length + u) = Nat.log 2 u)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hfit_edge : edgePtr + edgeCount adj < 2 ^ w)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_m : m0 + ((adj.getD p []).filter (· ∈ ts)).length < 2 ^ w)
    (hfit_c : c0 + (((adj.getD p []).filter (· ∈ ts)).map
      fun t => Nat.log 2 p + Nat.log 2 t).sum < 2 ^ w)
    (hI : ScanInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p
      (Weighted.csrOffset adj p) (Weighted.csrOffset adj (p + 1)) m0 c0 mem d)
    (hidx_eq : d.regs rIdx = idx₀) (hdst_eq : d.regs rDst = dst₀)
    (hc : (Cond.lt rInner rLimb).Holds d) :
    ∃ z, ExecWithin w ram[
        rA ← rEdge + rInner; rA ← *rA; rB ← rFr + rA; rB ← *rB;
        if rB = rOne then [
          rMidE ← rMidE + rOne; rB ← rStop + rA; rB ← *rB; rC ← rC + rD; rC ← rC + rB
        ] else [ rB ← rB ];
        rInner ← rInner + rOne] d z 12 ∧
      (ScanInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p
        (Weighted.csrOffset adj p) (Weighted.csrOffset adj (p + 1)) m0 c0 mem z ∧
        z.regs rIdx = idx₀ ∧ z.regs rDst = dst₀) ∧
      Weighted.csrOffset adj (p + 1) - z.regs rInner <
        Weighted.csrOffset adj (p + 1) - d.regs rInner := by
  set e0 := Weighted.csrOffset adj p; set e1 := Weighted.csrOffset adj (p + 1)
  have he1 : e1 = e0 + adj[p].length := Weighted.csrOffset_succ hp
  have hgetD : adj.getD p [] = adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have he1_le : e1 ≤ edgeCount adj := Weighted.csrOffset_le_numEdges (by omega)
  have hlt : d.regs rInner < e1 := by simpa only [Cond.holds_lt, hI.rLimb_eq] using hc
  set e := d.regs rInner with he_eq_r; have he_ge : e0 ≤ e := hI.e_ge
  set j := e - e0; have hj : j < adj[p].length := by omega
  set t := adj[p][j]
  have ht_eq : d.mem (edgePtr + e) = t := by
    rw [hI.mem_eq, show edgePtr + e = edgePtr + e0 + j by omega]; exact hcsr.edge p hp j hj
  have ht_lt : t < adj.length := hadj_lt adj[p] (List.getElem_mem hp) t (List.getElem_mem hj)
  have hfl_eq : d.mem (fr + t) = if t ∈ ts then 1 else 0 := by rw [hI.mem_eq]; exact hinTs t ht_lt
  have htake : (adj.getD p []).take (j + 1) = (adj.getD p []).take j ++ [t] := by
    rw [hgetD]; exact List.take_succ_eq_append_getElem hj
  have hf_ea : Fits w (edgePtr + e) := fits_iff.mpr (by omega)
  have hf_fa : Fits w (fr + t) := fits_iff.mpr (by omega)
  have hf_e1 : Fits w (e + 1) := fits_iff.mpr (by omega)
  by_cases ht_mem : t ∈ ts
  · obtain ⟨hfm, hfc1, hfc2⟩ := scanPsInner_mem_fits ht_mem htake hfit_m hfit_c
    have hmid_j : d.regs rMidE = m0 + (((adj.getD p []).take j).filter (· ∈ ts)).length := by
      simpa only [← he_eq_r] using hI.mid_eq
    have hlog_j : d.regs rC = c0 + ((((adj.getD p []).take j).filter (· ∈ ts)).map
        fun u => Nat.log 2 p + Nat.log 2 u).sum := by
      simpa only [← he_eq_r] using hI.log_eq
    exact scanPsInner_step_in hlt he_eq_r.symm ht_mem htake ht_eq
      (by rw [hfl_eq, ite_eq_left ht_mem]) (by rw [hI.mem_eq]; exact hlogTbl t (by omega))
      hI hidx_eq hdst_eq
      ⟨hf_ea, hf_fa, fits_iff.mpr (by omega), hmid_j ▸ hfm, hlog_j ▸ hfc1, hlog_j ▸ hfc2, hf_e1⟩
  · obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hI.base
    have hfl0 : d.mem (fr + t) = 0 := by rw [hfl_eq, ite_eq_right ht_mem]
    have hflt : ((adj.getD p []).take (j + 1)).filter (· ∈ ts) =
        ((adj.getD p []).take j).filter (· ∈ ts) := by
      simp only [htake, List.filter_append, List.filter_cons,
        decide_eq_false ht_mem, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
    refine WP.exists_execWithin ?_
    wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
      he_eq_r.symm, hI.rStop_eq, hI.rBase_eq, hI.rLimb_eq, hI.rD_eq, ht_eq, hfl0]
    refine ⟨⟨⟨hI.base.of_regs (fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp),
      by wram_simp [hI.rStop_eq], by wram_simp [hI.rBase_eq], by wram_simp [hI.rLimb_eq],
      by wram_simp [hI.rD_eq], by wram_simp [hI.mem_eq],
      by wram_simp; omega, by wram_simp; omega, ?_, ?_⟩,
      by wram_simp [hidx_eq], by wram_simp [hdst_eq]⟩, by wram_simp; omega⟩
    · wram_simp [hI.mid_eq, he_eq_r.symm]; rw [show e + 1 - e0 = j + 1 by omega, hflt]
    · wram_simp [hI.log_eq, he_eq_r.symm]; rw [show e + 1 - e0 = j + 1 by omega, hflt]

/-- Inner loop specification for `scanPsMidCode`: counts and totals bit-lengths of edges from
`ps[i]` into `ts`. -/
private theorem scanPsInnerLoop_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p m0 c0 : ℕ} {x : Data 20}
    (hp : p < adj.length)
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hStop : x.regs rStop = fr + adj.length)
    (hBase : x.regs rBase = fr + 2 * adj.length + 2)
    (hInner : x.regs rInner = Weighted.csrOffset adj p)
    (hLimb : x.regs rLimb = Weighted.csrOffset adj (p + 1))
    (hD : x.regs rD = Nat.log 2 p)
    (hMid : x.regs rMidE = m0) (hC : x.regs rC = c0)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hinTs : ∀ u < adj.length, x.mem (fr + u) = if u ∈ ts then 1 else 0)
    (hlogTbl : ∀ u < adj.length + 2, x.mem (fr + adj.length + u) = Nat.log 2 u)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hfit_edge : edgePtr + edgeCount adj < 2 ^ w)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_m : m0 + ((adj.getD p []).filter (· ∈ ts)).length < 2 ^ w)
    (hfit_c : c0 + (((adj.getD p []).filter (· ∈ ts)).map
      fun t => Nat.log 2 p + Nat.log 2 t).sum < 2 ^ w) :
    ∃ y, ExecWithin w scanPsInnerLoop x y (14 * (adj.getD p []).length + 2) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rStop = fr + adj.length ∧
      y.regs rBase = fr + 2 * adj.length + 2 ∧
      y.regs rIdx = x.regs rIdx ∧ y.regs rDst = x.regs rDst ∧
      y.regs rMidE = m0 + ((adj.getD p []).filter (· ∈ ts)).length ∧
      y.regs rC = c0 + (((adj.getD p []).filter (· ∈ ts)).map
        fun t => Nat.log 2 p + Nat.log 2 t).sum ∧
      y.mem = x.mem := by
  set e0 := Weighted.csrOffset adj p; set e1 := Weighted.csrOffset adj (p + 1)
  have he1 : e1 = e0 + adj[p].length := Weighted.csrOffset_succ hp
  have hgetD : adj.getD p [] = adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  let I (d : Data 20) : Prop :=
    ScanInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p e0 e1 m0 c0 x.mem d ∧
      d.regs rIdx = x.regs rIdx ∧ d.regs rDst = x.regs rDst
  unfold scanPsInnerLoop
  have hinit : I x := by
    refine ⟨⟨hbase, hStop, hBase, hLimb, hD, rfl, by omega, by omega, ?_, ?_⟩, rfl, rfl⟩
    · rw [hInner, Nat.sub_self, List.take_zero, List.filter_nil, List.length_nil,
        Nat.add_zero, hMid]
    · rw [hInner, Nat.sub_self, List.take_zero, List.filter_nil, List.map_nil, List.sum_nil,
        Nat.add_zero, hC]
  obtain ⟨y, hy, ⟨hI, hidx_eq, hdst_eq⟩, hnc⟩ := ExecWithin.loop_invariant (T := 12) I
    (fun d => e1 - d.regs rInner)
    (fun _ ⟨hI, hi, hd⟩ hc =>
      scanPsInner_step hp hcsr hinTs hlogTbl hadj_lt hfit_edge hfit_fr hfit_m hfit_c hI hi hd hc)
    hinit
  have hge : e1 ≤ y.regs rInner := by simpa only [Cond.holds_lt, hI.rLimb_eq, not_lt] using hnc
  have heq : y.regs rInner = e1 := by have := hI.e_le; omega
  have hdiff : y.regs rInner - e0 = (adj.getD p []).length := by rw [heq, hgetD]; omega
  refine ⟨y, hy.mono (by rw [hInner, hgetD]; omega), hI.base, hI.rStop_eq, hI.rBase_eq, hidx_eq,
    hdst_eq, by rw [hI.mid_eq, hdiff, List.take_length],
    by rw [hI.log_eq, hdiff, List.take_length], hI.mem_eq⟩

/-- Preamble of one outer iteration of `scanPsMidCode`: loads `p = ps[i]`, adds `logTbl[p]` to
the source-arc log sum, and loads the CSR range `[off[p], off[p + 1])`. -/
private theorem scanPsOuterPre_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr i : ℕ} {d : Data 20} (hi : i < ps.length)
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d)
    (hStop : d.regs rStop = fr + adj.length) (hBase : d.regs rBase = fr + 2 * adj.length + 2)
    (hIdx : d.regs rIdx = i) (hMid : d.regs rMidE = midEdgeCount adj (ps.take i) ts)
    (hDst : d.regs rDst = listLogSum (ps.take i)) (hC : d.regs rC = midLogSum adj (ps.take i) ts)
    (hps_val : d.mem (psPtr + i) = ps[i])
    (hlp_val : d.mem (fr + adj.length + ps[i]) = Nat.log 2 ps[i])
    (hoff0 : d.mem (offPtr + ps[i]) = Weighted.csrOffset adj ps[i])
    (hoff1 : d.mem (offPtr + ps[i] + 1) = Weighted.csrOffset adj (ps[i] + 1))
    (hf_pa : Fits w (psPtr + i)) (hf_la : Fits w (fr + adj.length + ps[i]))
    (hf_dst : Fits w (listLogSum (ps.take i) + Nat.log 2 ps[i]))
    (hf_o0 : Fits w (offPtr + ps[i])) (hf_o1 : Fits w (offPtr + ps[i] + 1)) :
    ∃ d₁, ExecWithin w scanPsOuterPre d d₁ 9 ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d₁ ∧
      d₁.regs rStop = fr + adj.length ∧ d₁.regs rBase = fr + 2 * adj.length + 2 ∧
      d₁.regs rIdx = i ∧ d₁.regs rInner = Weighted.csrOffset adj ps[i] ∧
      d₁.regs rLimb = Weighted.csrOffset adj (ps[i] + 1) ∧ d₁.regs rD = Nat.log 2 ps[i] ∧
      d₁.regs rMidE = midEdgeCount adj (ps.take i) ts ∧
      d₁.regs rDst = listLogSum (ps.take (i + 1)) ∧
      d₁.regs rC = midLogSum adj (ps.take i) ts ∧ d₁.mem = d.mem := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hbase
  have hdst_succ : listLogSum (ps.take (i + 1)) = listLogSum (ps.take i) + Nat.log 2 ps[i] :=
    sum_map_take_succ ps (Nat.log 2) hi
  unfold scanPsOuterPre
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
    hStop, hBase, hIdx, hMid, hDst, hC, hps_val, hlp_val, hoff0, hoff1]
  exact ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption⟩,
    by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp; assumption,
    by wram_simp [hdst_succ], by wram_simp; assumption, by wram_simp⟩

/-- Helper: one outer iteration of `scanPsOuterBody`. -/
private theorem scanPsOuterBody_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr i : ℕ} {d : Data 20} (hi : i < ps.length)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hfit_off : offPtr + adj.length + 1 < 2 ^ w) (hfit_edge : edgePtr + edgeCount adj < 2 ^ w)
    (hfit_ps : psPtr + ps.length < 2 ^ w) (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w)
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d)
    (hStop : d.regs rStop = fr + adj.length) (hBase : d.regs rBase = fr + 2 * adj.length + 2)
    (hIdx : d.regs rIdx = i) (hMid : d.regs rMidE = midEdgeCount adj (ps.take i) ts)
    (hDst : d.regs rDst = listLogSum (ps.take i)) (hC : d.regs rC = midLogSum adj (ps.take i) ts)
    (hcsr : Weighted.HoldsCSR d.mem offPtr edgePtr adj) (hps_mem : Block.HoldsList psPtr ps d.mem)
    (hinTs : ∀ u < adj.length, d.mem (fr + u) = if u ∈ ts then 1 else 0)
    (hlogTbl : ∀ u < adj.length + 2, d.mem (fr + adj.length + u) = Nat.log 2 u) :
    ∃ d₃, ExecWithin w scanPsOuterBody d d₃ (14 * (adj.getD ps[i] []).length + 12) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d₃ ∧
      d₃.regs rStop = fr + adj.length ∧ d₃.regs rBase = fr + 2 * adj.length + 2 ∧
      d₃.regs rIdx = i + 1 ∧ d₃.regs rMidE = midEdgeCount adj (ps.take (i + 1)) ts ∧
      d₃.regs rDst = listLogSum (ps.take (i + 1)) ∧
      d₃.regs rC = midLogSum adj (ps.take (i + 1)) ts ∧ d₃.mem = d.mem := by
  have hp_lt : ps[i] < adj.length := hps_lt ps[i] (List.getElem_mem hi)
  have hbl := matchingFlowInstance_bitLength adj ps ts
  have hdst_le := listLogSum_take_le ps (i + 1)
  have hdst_succ : listLogSum (ps.take (i + 1)) = listLogSum (ps.take i) + Nat.log 2 ps[i] :=
    sum_map_take_succ ps (Nat.log 2) hi
  have hmid_le := midEdgeCount_take_le adj ps ts (i + 1)
  have hmid_succ := midEdgeCount_take_succ adj ps ts hi
  have hlog_le := midLogSum_take_le adj ps ts (i + 1)
  have hlog_succ := midLogSum_take_succ adj ps ts hi
  obtain ⟨d₁, h1, h1b, h1Stop, h1Base, h1Idx, h1In, h1Li, h1D, h1Mid, h1Dst, h1C, h1Mem⟩ :=
    scanPsOuterPre_spec (w := w) hi hbase hStop hBase hIdx hMid hDst hC
      (hps_mem.get i hi) (hlogTbl ps[i] (by omega)) (hcsr.off ps[i] (by omega))
      (by rw [show offPtr + ps[i] + 1 = offPtr + (ps[i] + 1) by omega]; exact hcsr.off _ (by omega))
      ((fits_iff (w := w)).mpr (by omega)) ((fits_iff (w := w)).mpr (by omega))
      ((fits_iff (w := w)).mpr (by omega)) ((fits_iff (w := w)).mpr (by omega))
      ((fits_iff (w := w)).mpr (by omega))
  obtain ⟨d₂, h2, h2b, h2Stop, h2Base, h2Idx, h2Dst, h2Mid, h2C, h2Mem⟩ :=
    scanPsInnerLoop_spec hp_lt h1b h1Stop h1Base h1In h1Li h1D h1Mid h1C
      (h1Mem ▸ hcsr) (h1Mem ▸ hinTs) (h1Mem ▸ hlogTbl) hadj_lt hfit_edge hfit_fr
      (by omega) (by omega)
  let d₃ := d₂.set rIdx (i + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rIdx rIdx rOne)) d₂ d₃ 1 := by
    have hf_i1 : Fits w (i + 1) := fits_iff.mpr (by omega)
    have hi2 : d₂.regs rIdx = i := h2Idx.trans h1Idx
    simpa only [d₃, BinOp.eval, hi2, h2b.rOne_eq] using
      ExecWithin.bin (w := w) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := d₂)
        (by simpa only [BinOp.eval, hi2, h2b.rOne_eq] using hf_i1)
  have hset : ∀ r, r ≠ rIdx → d₃.regs r = d₂.regs r := fun r hr => by
    simp only [d₃, Data.set_regs, Function.update_of_ne hr]
  have h3b : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d₃ :=
    h2b.of_regs fun r hr => hset r (by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  exact ⟨d₃, (h1.seq (h2.seq h3)).mono (by omega), h3b,
    (hset rStop (by decide)).trans h2Stop, (hset rBase (by decide)).trans h2Base,
    by simp only [d₃, Data.set_regs, Function.update_self],
    (hset rMidE (by decide)).trans (h2Mid.trans hmid_succ.symm),
    (hset rDst (by decide)).trans (h2Dst.trans h1Dst),
    (hset rC (by decide)).trans (h2C.trans hlog_succ.symm), h2Mem.trans h1Mem⟩

/-- Outer loop of `scanPsMidCode` proved by induction on `k = ps.length - i`. -/
private theorem scanPsOuter_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hfit_off : offPtr + adj.length + 1 < 2 ^ w)
    (hfit_edge : edgePtr + edgeCount adj < 2 ^ w)
    (hfit_ps : psPtr + ps.length < 2 ^ w)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w) :
    ∀ k i (d : Data 20), i + k = ps.length →
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d →
      d.regs rStop = fr + adj.length → d.regs rBase = fr + 2 * adj.length + 2 →
      d.regs rIdx = i →
      d.regs rMidE = midEdgeCount adj (ps.take i) ts →
      d.regs rDst = listLogSum (ps.take i) →
      d.regs rC = midLogSum adj (ps.take i) ts →
      Weighted.HoldsCSR d.mem offPtr edgePtr adj →
      Block.HoldsList psPtr ps d.mem →
      (∀ u < adj.length, d.mem (fr + u) = if u ∈ ts then 1 else 0) →
      (∀ u < adj.length + 2, d.mem (fr + adj.length + u) = Nat.log 2 u) →
      ∃ y, ExecWithin w (.loop (.lt rIdx rPsLen) scanPsOuterBody)
          d y (14 * k + 14 * (psDegSum adj ps - psDegSum adj (ps.take i)) + 2) ∧
        BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
        y.regs rStop = fr + adj.length ∧ y.regs rBase = fr + 2 * adj.length + 2 ∧
        y.regs rMidE = midEdgeCount adj ps ts ∧
        y.regs rDst = listLogSum ps ∧
        y.regs rC = midLogSum adj ps ts ∧
        y.mem = d.mem := by
  intro k
  induction k with
  | zero =>
    intro i d hik hbase hStop hBase hIdx hMid hDst hC _ _ _ _
    have hi : i = ps.length := by omega
    subst hi
    have hnc : ¬ (Cond.lt rIdx rPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hbase.rPsLen_eq]; omega
    exact ⟨d, (ExecWithin.loop_exit hnc).mono (by omega), hbase, hStop, hBase,
      by rw [hMid, List.take_length], by rw [hDst, List.take_length],
      by rw [hC, List.take_length], rfl⟩
  | succ k ih =>
    intro i d hik hbase hStop hBase hIdx hMid hDst hC hcsr hps_mem hinTs hlogTbl
    have hi : i < ps.length := by omega
    have hc : (Cond.lt rIdx rPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hbase.rPsLen_eq]; exact hi
    have hdeg_succ := psDegSum_take_succ adj ps hi
    have hdeg_le := psDegSum_take_le adj ps (i + 1)
    obtain ⟨d₃, h123, h3b, h3Stop, h3Base, h3Idx, h3Mid, h3Dst, h3C, h3Mem⟩ :=
      scanPsOuterBody_step hi hps_lt hadj_lt hfit_off hfit_edge hfit_ps hfit_fr hfit_bits
        hbase hStop hBase hIdx hMid hDst hC hcsr hps_mem hinTs hlogTbl
    obtain ⟨y, hy, hyb, hyStop, hyBase, hyMid, hyDst, hyC, hyMem⟩ :=
      ih (i + 1) d₃ (by omega) h3b h3Stop h3Base h3Idx h3Mid h3Dst h3C
        (h3Mem ▸ hcsr) (h3Mem ▸ hps_mem) (h3Mem ▸ hinTs) (h3Mem ▸ hlogTbl)
    exact ⟨y, (ExecWithin.loop_iter hc h123 hy).mono (by omega),
      hyb, hyStop, hyBase, hyMid, hyDst, hyC, hyMem.trans h3Mem⟩

/-- Specification of `scanPsMidCode`: computes `midEdgeCount`, `listLogSum ps`, and `midLogSum`
in a single CSR pass over `ps`. -/
private theorem scanPsMidCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hStop : x.regs rStop = fr + adj.length)
    (hBase : x.regs rBase = fr + 2 * adj.length + 2)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem)
    (hinTs : ∀ u < adj.length, x.mem (fr + u) = if u ∈ ts then 1 else 0)
    (hlogTbl : ∀ u < adj.length + 2, x.mem (fr + adj.length + u) = Nat.log 2 u)
    (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hfit_off : offPtr + adj.length + 1 < 2 ^ w)
    (hfit_edge : edgePtr + edgeCount adj < 2 ^ w)
    (hfit_ps : psPtr + ps.length < 2 ^ w)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w) :
    ∃ y, ExecWithin w scanPsMidCode x y (14 * ps.length + 14 * psDegSum adj ps + 6) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rStop = fr + adj.length ∧ y.regs rBase = fr + 2 * adj.length + 2 ∧
      y.regs rMidE = midEdgeCount adj ps ts ∧
      y.regs rDst = listLogSum ps ∧
      y.regs rC = midLogSum adj ps ts ∧
      y.mem = x.mem := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hbase
  have hf0 : Fits w 0 := fits_iff.mpr (by omega)
  have hpre : ∃ d₀, ExecWithin w scanPsInit x d₀ 4 ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d₀ ∧
      d₀.regs rStop = fr + adj.length ∧ d₀.regs rBase = fr + 2 * adj.length + 2 ∧
      d₀.regs rIdx = 0 ∧ d₀.regs rMidE = 0 ∧ d₀.regs rDst = 0 ∧ d₀.regs rC = 0 ∧
      d₀.mem = x.mem := by
    unfold scanPsInit
    wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne, hStop, hBase]
    exact ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption⟩,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨d₀, h0, h0b, h0Stop, h0Base, h0Idx, h0Mid, h0Dst, h0C, h0Mem⟩ := hpre
  obtain ⟨y, hy, hyb, hyStop, hyBase, hyMid, hyDst, hyC, hyMem⟩ :=
    scanPsOuter_spec hps_lt hadj_lt hfit_off hfit_edge hfit_ps hfit_fr
      hfit_bits ps.length 0 d₀ (zero_add _) h0b h0Stop h0Base h0Idx
      (by simpa only [List.take_zero, midEdgeCount, List.map_nil, List.sum_nil] using h0Mid)
      (by simpa only [List.take_zero, listLogSum, List.map_nil, List.sum_nil] using h0Dst)
      (by simpa only [List.take_zero, midLogSum, List.flatMap_nil, List.sum_nil] using h0C)
      (h0Mem ▸ hcsr) (h0Mem ▸ hps_mem) (h0Mem ▸ hinTs) (h0Mem ▸ hlogTbl)
  have hdeg0 : psDegSum adj (ps.take 0) = 0 := rfl
  rw [hdeg0, Nat.sub_zero] at hy
  exact ⟨y, (h0.seq hy).mono (by omega), hyb, hyStop, hyBase, hyMid, hyDst, hyC, hyMem.trans h0Mem⟩

/-! ## Phase 4: `scanTsLogCode` -/

/-- Loop invariant for `scanTsLogCode`: sums `logTbl[t]` over `t ∈ ts`. -/
private structure TsLogInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem : ℕ → ℕ) (d : Data 20) : Prop where
  base : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr d
  rStop_eq : d.regs rStop = fr + adj.length
  rBase_eq : d.regs rBase = fr + 2 * adj.length + 2
  rMidE_eq : d.regs rMidE = midEdgeCount adj ps ts
  rDst_eq : d.regs rDst = listLogSum ps
  rC_eq : d.regs rC = midLogSum adj ps ts
  idx_le : d.regs rIdx ≤ ts.length
  rD_eq : d.regs rD = listLogSum (ts.take (d.regs rIdx))
  mem_eq : d.mem = mem

/-- Specification of `scanTsLogCode`: accumulates `listLogSum ts` into `rD`. -/
private theorem scanTsLogCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hStop : x.regs rStop = fr + adj.length)
    (hBase : x.regs rBase = fr + 2 * adj.length + 2)
    (hMid : x.regs rMidE = midEdgeCount adj ps ts)
    (hDst : x.regs rDst = listLogSum ps)
    (hC : x.regs rC = midLogSum adj ps ts)
    (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hlogTbl : ∀ u < adj.length + 2, x.mem (fr + adj.length + u) = Nat.log 2 u)
    (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hfit_ts : tsPtr + ts.length < 2 ^ w)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w) :
    ∃ y, ExecWithin w scanTsLogCode x y (8 * ts.length + 4) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rStop = fr + adj.length ∧ y.regs rBase = fr + 2 * adj.length + 2 ∧
      y.regs rMidE = midEdgeCount adj ps ts ∧
      y.regs rDst = listLogSum ps ∧ y.regs rC = midLogSum adj ps ts ∧
      y.regs rD = listLogSum ts ∧ y.mem = x.mem := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hbase
  have hf0 : Fits w 0 := fits_iff.mpr (by omega)
  have hbl := matchingFlowInstance_bitLength adj ps ts
  unfold scanTsLogCode
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
    hStop, hBase, hMid, hDst, hC]
  let I := TsLogInv adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem
  refine WP.of_spec (ExecWithin.loop_invariant (T := 6) I (fun d => ts.length - d.regs rIdx)
    ?_ ?_) ?_
  · intro d hI hc
    obtain ⟨dN, dOff, dEdge, dPsPtr, dPsLen, dTsPtr, dTsLen, dFr, dOne⟩ := hI.base
    have hi : d.regs rIdx < ts.length := by simpa only [Cond.holds_lt, dTsLen] using hc
    set i := d.regs rIdx with hidx_eq
    have ht_val : d.mem (tsPtr + i) = ts[i] := by rw [hI.mem_eq]; exact hts_mem.get i hi
    have ht_lt : ts[i] < adj.length := hts_lt _ (List.getElem_mem hi)
    have hlt_val : d.mem (fr + adj.length + ts[i]) = Nat.log 2 ts[i] := by
      rw [hI.mem_eq]; exact hlogTbl _ (by omega)
    have hsucc : listLogSum (ts.take (i + 1)) = listLogSum (ts.take i) + Nat.log 2 ts[i] :=
      sum_map_take_succ ts (Nat.log 2) hi
    have hle : listLogSum (ts.take (i + 1)) ≤ listLogSum ts := listLogSum_take_le ts (i + 1)
    have hf_a1 : Fits w (tsPtr + i) := fits_iff.mpr (by omega)
    have hf_a2 : Fits w (fr + adj.length + ts[i]) := fits_iff.mpr (by omega)
    have hf_d : Fits w (listLogSum (ts.take i) + Nat.log 2 ts[i]) := fits_iff.mpr (by omega)
    have hf_i1 : Fits w (i + 1) := fits_iff.mpr (by omega)
    wram_exec [dN, dOff, dEdge, dPsPtr, dPsLen, dTsPtr, dTsLen, dFr, dOne, hidx_eq.symm,
      hI.rStop_eq, hI.rBase_eq, hI.rMidE_eq, hI.rDst_eq, hI.rC_eq, hI.rD_eq, ht_val, hlt_val]
    refine ⟨⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption⟩,
      by wram_simp [hI.rStop_eq], by wram_simp [hI.rBase_eq], by wram_simp [hI.rMidE_eq],
      by wram_simp [hI.rDst_eq], by wram_simp [hI.rC_eq],
      by wram_simp; omega, by wram_simp [hidx_eq.symm, hsucc], by wram_simp [hI.mem_eq]⟩,
      by wram_simp; omega⟩
  · exact ⟨⟨by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
        by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption⟩,
      by wram_simp; assumption, by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; assumption, by wram_simp; assumption,
      by wram_simp; omega, by wram_simp [listLogSum, List.take_zero, List.map_nil, List.sum_nil],
      by wram_simp⟩
  · rintro y ⟨hI, hnc⟩
    have hge : ts.length ≤ y.regs rIdx := by
      simpa only [Cond.holds_lt, hI.base.rTsLen_eq, not_lt] using hnc
    have heq : y.regs rIdx = ts.length := by have := hI.idx_le; omega
    exact ⟨by wram_simp; omega, hI.base, hI.rStop_eq, hI.rBase_eq, hI.rMidE_eq,
      hI.rDst_eq, hI.rC_eq, by rw [hI.rD_eq, heq, List.take_length], hI.mem_eq⟩

/-! ## Phase 5: `assembleBaseBitsCode` and `assembleLogBitsCode` -/

/-- Exact value accumulated by `assembleBaseBitsCode`. -/
private def baseBitsVal (adj : List (List ℕ)) (ps ts : List ℕ) : ℕ :=
  listLogSum ps + midLogSum adj ps ts + listLogSum ts +
    10 * midEdgeCount adj ps ts +
    Nat.log 2 adj.length + ps.length * (Nat.log 2 adj.length + 10) +
    Nat.log 2 (adj.length + 1) + ts.length * (Nat.log 2 (adj.length + 1) + 10) +
    2 * (adj.length + 2) + 14

/-- Decomposes `(matchingFlowInstance adj ps ts).bitLength` into its linear base term plus the
four logarithmic bit-length contributions. -/
private theorem bitLength_eq_baseBitsVal_add (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).bitLength =
      baseBitsVal adj ps ts +
        Nat.log 2 (adj.length + 2) +
        Nat.log 2 (ps.length + midEdgeCount adj ps ts + ts.length + 1) +
        Nat.log 2 ts.length := by
  rw [matchingFlowInstance_bitLength, baseBitsVal]
  omega

/-- Specification of `assembleBaseBitsCode`: computes the linear part of `bitLength` without
using multiplication. -/
private theorem assembleBaseBitsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hStop : x.regs rStop = fr + adj.length)
    (hBase : x.regs rBase = fr + 2 * adj.length + 2)
    (hMid : x.regs rMidE = midEdgeCount adj ps ts)
    (hDst : x.regs rDst = listLogSum ps)
    (hC : x.regs rC = midLogSum adj ps ts)
    (hD : x.regs rD = listLogSum ts)
    (hlogTbl : ∀ u < adj.length + 2, x.mem (fr + adj.length + u) = Nat.log 2 u)
    (hfit_fr : fr + 2 * adj.length + 2 < 2 ^ w)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w) :
    ∃ y, ExecWithin w assembleBaseBitsCode x y 24 ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rBase = fr + 2 * adj.length + 2 ∧
      y.regs rMidE = midEdgeCount adj ps ts ∧
      y.regs rDst = baseBitsVal adj ps ts ∧
      y.mem = x.mem := by
  obtain ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩ := hbase
  have hbl := bitLength_eq_baseBitsVal_add adj ps ts
  have hbase_lt : baseBitsVal adj ps ts < 2 ^ w := by omega
  have hln : x.mem (fr + adj.length + adj.length) = Nat.log 2 adj.length := hlogTbl _ (by omega)
  have hln1 : x.mem (fr + adj.length + adj.length + 1) = Nat.log 2 (adj.length + 1) := by
    rw [show fr + adj.length + adj.length + 1 = fr + adj.length + (adj.length + 1) by omega]
    exact hlogTbl _ (by omega)
  have hbase_def : baseBitsVal adj ps ts =
      listLogSum ps + midLogSum adj ps ts + listLogSum ts +
      10 * midEdgeCount adj ps ts +
      Nat.log 2 adj.length + ps.length * (Nat.log 2 adj.length + 10) +
      Nat.log 2 (adj.length + 1) + ts.length * (Nat.log 2 (adj.length + 1) + 10) +
      2 * (adj.length + 2) + 14 := rfl
  have hf_all : ∀ v, v ≤ baseBitsVal adj ps ts → Fits w v := fun v hv => fits_iff.mpr (by omega)
  have hf_fr2 : ∀ v, v ≤ fr + 2 * adj.length + 2 → Fits w v := fun v hv => fits_iff.mpr (by omega)
  have h10 : Fits w 10 := hf_all 10 (by omega)
  have h14 : Fits w 14 := hf_all 14 (by omega)
  have h2 : Fits w 2 := hf_all 2 (by omega)
  have hf_ln10 : Fits w (Nat.log 2 adj.length + 10) := hf_all _ (by omega)
  have hf_ln1_10 : Fits w (Nat.log 2 (adj.length + 1) + 10) := hf_all _ (by omega)
  have hf_n2 : Fits w (adj.length + 2) := hf_all _ (by omega)
  have hf_a0 : Fits w (fr + adj.length + adj.length) := hf_fr2 _ (by omega)
  have hf_a1 : Fits w (fr + adj.length + adj.length + 1) := hf_fr2 _ (by omega)
  have hf_10m : Fits w (10 * midEdgeCount adj ps ts) := hf_all _ (by omega)
  have hf_pm : Fits w (ps.length * (Nat.log 2 adj.length + 10)) := hf_all _ (by omega)
  have hf_tm : Fits w (ts.length * (Nat.log 2 (adj.length + 1) + 10)) := hf_all _ (by omega)
  have hf_2n2 : Fits w (2 * (adj.length + 2)) := hf_all _ (by omega)
  have hf_s9 : Fits w (listLogSum ps + midLogSum adj ps ts + listLogSum ts +
      10 * midEdgeCount adj ps ts + Nat.log 2 adj.length +
      ps.length * (Nat.log 2 adj.length + 10) + Nat.log 2 (adj.length + 1) +
      ts.length * (Nat.log 2 (adj.length + 1) + 10) + 2 * (adj.length + 2) + 14) :=
    hf_all _ (by omega)
  unfold assembleBaseBitsCode
  wram_exec [hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne,
    hStop, hBase, hMid, hDst, hC, hD, hln, hln1]
  exact ⟨BaseRegs.of_regs ⟨hrN, hrOff, hrEdge, hrPsPtr, hrPsLen, hrTsPtr, hrTsLen, hrFr, hrOne⟩
      (fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp; assumption, by wram_simp; assumption, by wram_simp [hbase_def], by wram_simp⟩

/-- Helper executing `addLogCode`: adds `Nat.log 2 v` to `rDst`. -/
private theorem exec_addLogCode {w v acc : ℕ} {x : Data 20}
    (hOne : x.regs rOne = 1) (hA : x.regs rA = v) (hDst : x.regs rDst = acc)
    (hv_fit : Fits w v) (hacc_fit : Fits w (acc + Nat.log 2 v)) :
    ∃ y, ExecWithin w addLogCode x y (4 * Nat.log 2 v + 4) ∧
      y.mem = x.mem ∧ y.regs rDst = acc + Nat.log 2 v ∧
      ∀ i, i ≠ rA → i ≠ rB → i ≠ rDst → y.regs i = x.regs i := by
  have hf0 : Fits w 0 := fits_iff.mpr (by have := fits_iff.mp hv_fit; omega)
  have hf_lg : Fits w (Nat.log 2 v) := hacc_fit.of_le (Nat.le_add_left _ _)
  let x₁ := x.set rB 0
  have h1 : ExecWithin (B := .standard) w (.op (.const rB 0)) x x₁ 1 := ExecWithin.const hf0
  have hx1_one : x₁.regs rOne = 1 := by
    simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rB), hOne]
  have hx1_A : x₁.regs rA = v := by
    simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rA ≠ rB), hA]
  have hx1_B : x₁.regs rB = 0 := by simp only [x₁, Data.set_regs, Function.update_self]
  obtain ⟨x₂, h2, hm2, h2B, h2frame⟩ := shiftLoop_exec_any
    (by decide : rOne ≠ rA) (by decide : rOne ≠ rB) (by decide : rA ≠ rB)
    hx1_one hx1_A hx1_B hv_fit hf_lg
  have hx2_dst : x₂.regs rDst = acc := by
    rw [h2frame rDst (by decide) (by decide)]
    simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rDst ≠ rB), hDst]
  let y := x₂.set rDst (acc + Nat.log 2 v)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rDst rDst rB)) x₂ y 1 := by
    simpa only [y, BinOp.eval, hx2_dst, h2B] using
      ExecWithin.bin (w := w) (f := .add) (d := rDst) (i := rDst) (j := rB) (x := x₂)
        (by simpa only [BinOp.eval, hx2_dst, h2B] using hacc_fit)
  refine ⟨y, (h1.seq (h2.seq h3)).mono (by omega), hm2, by simp only [y, Data.set_regs,
    Function.update_self], fun i hiA hiB hiD => ?_⟩
  simp only [y, Data.set_regs, Function.update_of_ne hiD, h2frame i hiA hiB, x₁,
    Function.update_of_ne hiB]

/-- Helper executing `addLogN2Code`: adds `Nat.log 2 (n + 2)` to `rDst`. -/
private theorem exec_addLogN2Code {w n acc : ℕ} {x : Data 20}
    (hN : x.regs rN = n) (hOne : x.regs rOne = 1) (hDst : x.regs rDst = acc)
    (hfn2 : Fits w (n + 2)) (hacc : Fits w (acc + Nat.log 2 (n + 2))) :
    ∃ y, ExecWithin w addLogN2Code x y (4 * Nat.log 2 (n + 2) + 6) ∧
      y.mem = x.mem ∧ y.regs rDst = acc + Nat.log 2 (n + 2) ∧
      ∀ i, i ≠ rA → i ≠ rB → i ≠ rDst → y.regs i = x.regs i := by
  have hf2 : Fits w 2 := hfn2.of_le (by omega)
  have h1p : ∃ x₁, ExecWithin w ram[rA ← #2; rA ← rN + rA] x x₁ 2 ∧
      x₁.regs rA = n + 2 ∧ x₁.regs rDst = acc ∧ x₁.mem = x.mem ∧
      ∀ i, i ≠ rA → x₁.regs i = x.regs i := by
    refine WP.exists_execWithin ?_; wram_exec [hN, hDst]
    exact ⟨by wram_simp, by wram_simp; exact hDst, by wram_simp, fun i hi => by wram_simp [hi]⟩
  obtain ⟨x₁, h1, hx1A, hx1D, hx1M, hx1F⟩ := h1p
  obtain ⟨y, h2, hyM, hyD, hyF⟩ :=
    exec_addLogCode (hx1F rOne (by decide) ▸ hOne) hx1A hx1D hfn2 hacc
  exact ⟨y, (h1.seq h2).mono (by omega), hyM.trans hx1M, hyD,
    fun i hiA hiB hiD => (hyF i hiA hiB hiD).trans (hx1F i hiA)⟩

/-- Helper executing `addLogMICode`: adds `Nat.log 2 (psLen + midE + tsLen + 1)` to `rDst`. -/
private theorem exec_addLogMICode {w psLen midE tsLen acc : ℕ} {x : Data 20}
    (hPs : x.regs rPsLen = psLen) (hMid : x.regs rMidE = midE) (hTs : x.regs rTsLen = tsLen)
    (hOne : x.regs rOne = 1) (hDst : x.regs rDst = acc)
    (hfM : Fits w (psLen + midE + tsLen + 1))
    (hacc : Fits w (acc + Nat.log 2 (psLen + midE + tsLen + 1))) :
    ∃ y, ExecWithin w addLogMICode x y (4 * Nat.log 2 (psLen + midE + tsLen + 1) + 7) ∧
      y.mem = x.mem ∧ y.regs rDst = acc + Nat.log 2 (psLen + midE + tsLen + 1) ∧
      ∀ i, i ≠ rA → i ≠ rB → i ≠ rDst → y.regs i = x.regs i := by
  have h1p : ∃ x₁, ExecWithin w ram[rA ← rPsLen + rMidE; rA ← rA + rTsLen; rA ← rA + rOne]
      x x₁ 3 ∧ x₁.regs rA = psLen + midE + tsLen + 1 ∧ x₁.regs rDst = acc ∧ x₁.mem = x.mem ∧
      ∀ i, i ≠ rA → x₁.regs i = x.regs i := by
    refine WP.exists_execWithin ?_; wram_exec [hPs, hMid, hTs, hOne, hDst]
    exact ⟨by wram_simp, by wram_simp; exact hDst, by wram_simp, fun i hi => by wram_simp [hi]⟩
  obtain ⟨x₁, h1, hx1A, hx1D, hx1M, hx1F⟩ := h1p
  obtain ⟨y, h2, hyM, hyD, hyF⟩ := exec_addLogCode (hx1F rOne (by decide) ▸ hOne) hx1A hx1D hfM hacc
  exact ⟨y, (h1.seq h2).mono (by omega), hyM.trans hx1M, hyD,
    fun i hiA hiB hiD => (hyF i hiA hiB hiD).trans (hx1F i hiA)⟩

/-- Helper executing `addLogTsCode`: adds `Nat.log 2 tsLen` to `rDst`. -/
private theorem exec_addLogTsCode {w tsLen acc : ℕ} {x : Data 20}
    (hTs : x.regs rTsLen = tsLen) (hOne : x.regs rOne = 1) (hDst : x.regs rDst = acc)
    (hfTs : Fits w tsLen) (hacc : Fits w (acc + Nat.log 2 tsLen)) :
    ∃ y, ExecWithin w addLogTsCode x y (4 * Nat.log 2 tsLen + 5) ∧
      y.mem = x.mem ∧ y.regs rDst = acc + Nat.log 2 tsLen ∧
      ∀ i, i ≠ rA → i ≠ rB → i ≠ rDst → y.regs i = x.regs i := by
  let x₁ := x.set rA tsLen
  have h1 : ExecWithin (B := .standard) w (.op (.copy rA rTsLen)) x x₁ 1 := by
    simpa only [x₁, hTs] using ExecWithin.copy (w := w) (B := .standard) (d := rA) (s := rTsLen)
      (x := x)
  obtain ⟨y, h2, hyM, hyD, hyF⟩ := exec_addLogCode (x := x₁)
    (by simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rA), hOne])
    (by simp only [x₁, Data.set_regs, Function.update_self])
    (by simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rDst ≠ rA), hDst])
    hfTs hacc
  exact ⟨y, (h1.seq h2).mono (by omega), hyM, hyD, fun i hiA hiB hiD => by
    rw [hyF i hiA hiB hiD]; simp only [x₁, Data.set_regs, Function.update_of_ne hiA]⟩

/-- Helper executing `computeLimbFromDstCode`: sets `rLimb = Nat.log 2 bl + 1`. -/
private theorem exec_computeLimbFromDstCode {w bl : ℕ} {x : Data 20}
    (hOne : x.regs rOne = 1) (hDst : x.regs rDst = bl) (hbl_pos : 2 ≤ bl)
    (hfbl : Fits w bl) :
    ∃ y, ExecWithin w computeLimbFromDstCode x y (4 * Nat.log 2 bl + 5) ∧
      y.mem = x.mem ∧ y.regs rLimb = Nat.log 2 bl + 1 ∧
      ∀ i, i ≠ rA → i ≠ rLimb → y.regs i = x.regs i := by
  let x₁ := (x.set rA bl).set rLimb 0
  have h1 : ExecWithin (B := .standard) w (.seq (.op (.copy rA rDst)) (.op (.const rLimb 0)))
      x x₁ 2 := by
    have ha : ExecWithin (B := .standard) w (.op (.copy rA rDst)) x (x.set rA bl) 1 := by
      simpa only [hDst] using
        ExecWithin.copy (w := w) (B := .standard) (d := rA) (s := rDst) (x := x)
    exact ha.seq (ExecWithin.const (hfbl.of_le (Nat.zero_le _)))
  have hlg_bl : Nat.log 2 bl + 1 ≤ bl := by
    have hlt : Nat.log 2 bl < bl := Nat.log_lt_self 2 (by omega); omega
  obtain ⟨x₂, h2, hx2M, hx2L, hx2F⟩ := shiftLoop_exec_any (x := x₁)
    (by decide : rOne ≠ rA) (by decide : rOne ≠ rLimb) (by decide : rA ≠ rLimb)
    (by simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rLimb),
      Function.update_of_ne (by decide : rOne ≠ rA), hOne])
    (by simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rA ≠ rLimb),
      Function.update_self])
    (by simp only [x₁, Data.set_regs, Function.update_self])
    hfbl (hfbl.of_le (by omega))
  have hx2_one : x₂.regs rOne = 1 := (hx2F rOne (by decide) (by decide)).trans (by
    simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rLimb),
      Function.update_of_ne (by decide : rOne ≠ rA), hOne])
  let y := x₂.set rLimb (Nat.log 2 bl + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rLimb rLimb rOne)) x₂ y 1 := by
    simpa only [y, BinOp.eval, hx2L, hx2_one] using
      ExecWithin.bin (w := w) (f := .add) (d := rLimb) (i := rLimb) (j := rOne) (x := x₂)
        (by simpa only [BinOp.eval, hx2L, hx2_one] using hfbl.of_le hlg_bl)
  exact ⟨y, (h1.seq (h2.seq h3)).mono (by omega), hx2M,
    by simp only [y, Data.set_regs, Function.update_self], fun i hiA hiL => by
      simp only [y, Data.set_regs, Function.update_of_ne hiL, hx2F i hiA hiL, x₁,
        Function.update_of_ne hiA]⟩

/-- Specification of `assembleLogBitsCode`: adds the remaining logarithmic terms to obtain the
exact `bitLength` of `matchingFlowInstance adj ps ts`. -/
private theorem assembleLogBitsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hbase : BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hBase : x.regs rBase = fr + 2 * adj.length + 2)
    (hMid : x.regs rMidE = midEdgeCount adj ps ts)
    (hDst : x.regs rDst = baseBitsVal adj ps ts)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w) :
    ∃ y, ExecWithin w assembleLogBitsCode x y
        (4 * (Nat.log 2 (adj.length + 2) +
          Nat.log 2 (ps.length + midEdgeCount adj ps ts + ts.length + 1) +
          Nat.log 2 ts.length +
          Nat.log 2 (matchingFlowInstance adj ps ts).bitLength) + 23) ∧
      BaseRegs adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rBase = fr + 2 * adj.length + 2 ∧
      y.regs rMidE = midEdgeCount adj ps ts ∧
      y.regs rLimb = (matchingFlowInstance adj ps ts).limbWidth ∧
      y.mem = x.mem := by
  set I := matchingFlowInstance adj ps ts
  set M := ps.length + midEdgeCount adj ps ts + ts.length + 1
  have hbl : I.bitLength = baseBitsVal adj ps ts + Nat.log 2 (adj.length + 2) +
      Nat.log 2 M + Nat.log 2 ts.length := bitLength_eq_baseBitsVal_add adj ps ts
  have h18 : 18 ≤ I.bitLength := by
    have h := matchingFlowInstance_bitLength_ge adj ps ts; dsimp only [I]; omega
  have hM_le : M < I.bitLength := by
    have hlt := matchingFlowInstance_encode_length_lt_bitLength adj ps ts
    rw [matchingFlowInstance_encode_length] at hlt; dsimp only [I, M]; split_ifs at hlt <;> omega
  have hn2_le : adj.length + 2 < I.bitLength := by
    have h := matchingFlowInstance_bitLength adj ps ts; dsimp only [I]; omega
  have hf_bl : ∀ v, v ≤ I.bitLength → Fits w v := fun v hv => fits_iff.mpr (by omega)
  obtain ⟨x₁, h1, hx1M, hx1D, hx1F⟩ := exec_addLogN2Code hbase.rN_eq hbase.rOne_eq hDst
    (hf_bl _ (by omega)) (hf_bl _ (by omega))
  obtain ⟨x₂, h2, hx2M, hx2D, hx2F⟩ := exec_addLogMICode
    ((hx1F rPsLen (by decide) (by decide) (by decide)).trans hbase.rPsLen_eq)
    ((hx1F rMidE (by decide) (by decide) (by decide)).trans hMid)
    ((hx1F rTsLen (by decide) (by decide) (by decide)).trans hbase.rTsLen_eq)
    ((hx1F rOne (by decide) (by decide) (by decide)).trans hbase.rOne_eq)
    hx1D (hf_bl _ (by omega)) (hf_bl _ (by dsimp only [M] at hbl; omega))
  obtain ⟨x₃, h3, hx3M, hx3D, hx3F⟩ := exec_addLogTsCode
    ((hx2F rTsLen (by decide) (by decide) (by decide)).trans
      ((hx1F rTsLen (by decide) (by decide) (by decide)).trans hbase.rTsLen_eq))
    ((hx2F rOne (by decide) (by decide) (by decide)).trans
      ((hx1F rOne (by decide) (by decide) (by decide)).trans hbase.rOne_eq))
    hx2D (hf_bl _ (by omega)) (hf_bl _ (by dsimp only [M] at hbl; omega))
  obtain ⟨y, h4, hyM, hyL, hyF⟩ := exec_computeLimbFromDstCode
    ((hx3F rOne (by decide) (by decide) (by decide)).trans
      ((hx2F rOne (by decide) (by decide) (by decide)).trans
        ((hx1F rOne (by decide) (by decide) (by decide)).trans hbase.rOne_eq)))
    (hx3D.trans hbl.symm) (by omega) (hf_bl _ le_rfl)
  have hpres : ∀ i, i ≠ rA → i ≠ rB → i ≠ rDst → i ≠ rLimb → y.regs i = x.regs i :=
    fun i hiA hiB hiD hiL =>
      (hyF i hiA hiL).trans ((hx3F i hiA hiB hiD).trans
        ((hx2F i hiA hiB hiD).trans (hx1F i hiA hiB hiD)))
  exact ⟨y, (h1.seq (h2.seq (h3.seq h4))).mono (by dsimp only [M]; omega),
    hbase.of_regs (fun r hr => hpres r
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
    (hpres rBase (by decide) (by decide) (by decide) (by decide)).trans hBase,
    (hpres rMidE (by decide) (by decide) (by decide) (by decide)).trans hMid,
    by simpa only [Instance.limbWidth] using hyL, hyM.trans (hx3M.trans (hx2M.trans hx1M))⟩

/-! ## Main theorem for `computeMatchingBitsCode` -/

/-- Specification of `computeMatchingBitsCode`: computes `inTs`, `limbWidth`, `midEdgeCount`, and
`b = fr + 2 * n + 2` in linear time `21 * n + 26 * |ps| + 26 * psDegSum + 31 * |ts| + 130`. -/
theorem computeMatchingBitsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hin : MatchNetInput w adj ps ts offPtr edgePtr psPtr tsPtr fr x) :
    ∃ y, ExecWithin w computeMatchingBitsCode x y
        (21 * adj.length + 26 * ps.length + 26 * psDegSum adj ps + 31 * ts.length + 130) ∧
      MatchBitsPost adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem y := by
  obtain ⟨hoff_fr, hedge_fr, hps_fr, hts_fr⟩ := hin.below_fr
  have hfit_off : offPtr + adj.length + 1 < 2 ^ w := lt_of_le_of_lt (by omega) hin.fits_fr
  have hfit_edge : edgePtr + edgeCount adj < 2 ^ w := lt_of_le_of_lt (by omega) hin.fits_fr
  have hfit_ps : psPtr + ps.length < 2 ^ w := lt_of_le_of_lt (by omega) hin.fits_fr
  have hfit_ts : tsPtr + ts.length < 2 ^ w := lt_of_le_of_lt (by omega) hin.fits_fr
  obtain ⟨y₁, h1, h1b, h1_inTs, h1_fr⟩ := buildInTsCode_spec hin
  have h1_zero : ∀ a, fr + adj.length ≤ a → y₁.mem a = 0 := fun a ha =>
    (h1_fr a (.inr ha)).trans (hin.zero_above a (by omega))
  obtain ⟨y₂, h2, h2b, h2Stop, h2Base, h2Tbl, h2_fr⟩ :=
    buildLogTableCode_spec h1b h1_zero hin.fits_fr
  have h2_below : ∀ a < fr, y₂.mem a = x.mem a := fun a ha =>
    (h2_fr a (.inl (by omega))).trans (h1_fr a (.inl ha))
  have h2_inTs : ∀ u < adj.length, y₂.mem (fr + u) = if u ∈ ts then 1 else 0 := fun u hu =>
    (h2_fr (fr + u) (.inl (by omega))).trans (h1_inTs u hu)
  have h2_csr : Weighted.HoldsCSR y₂.mem offPtr edgePtr adj :=
    hin.csr.frame (fun u hu => h2_below _ (by omega))
      (fun p hp => h2_below _ (by rw [numEdges_eq_edgeCount] at hp; omega))
  have h2_ps : Block.HoldsList psPtr ps y₂.mem :=
    hin.holds_ps.frame fun p _ hp => h2_below p (by omega)
  have h2_ts : Block.HoldsList tsPtr ts y₂.mem :=
    hin.holds_ts.frame fun p _ hp => h2_below p (by omega)
  obtain ⟨y₃, h3, h3b, h3Stop, h3Base, h3Mid, h3Dst, h3C, h3Mem⟩ :=
    scanPsMidCode_spec h2b h2Stop h2Base h2_csr h2_ps h2_inTs h2Tbl hin.ps_lt hin.adj_lt
      hfit_off hfit_edge hfit_ps hin.fits_fr hin.fits_bits
  obtain ⟨y₄, h4, h4b, h4Stop, h4Base, h4Mid, h4Dst, h4C, h4D, h4Mem⟩ :=
    scanTsLogCode_spec h3b h3Stop h3Base h3Mid h3Dst h3C (h3Mem ▸ h2_ts) (h3Mem ▸ h2Tbl)
      hin.ts_lt hfit_ts hin.fits_fr hin.fits_bits
  obtain ⟨y₅, h5, h5b, h5Base, h5Mid, h5Dst, h5Mem⟩ :=
    assembleBaseBitsCode_spec h4b h4Stop h4Base h4Mid h4Dst h4C h4D
      (h4Mem ▸ h3Mem ▸ h2Tbl) hin.fits_fr hin.fits_bits
  obtain ⟨y₆, h6, h6b, h6Base, h6Mid, h6Limb, h6Mem⟩ :=
    assembleLogBitsCode_spec h5b h5Base h5Mid h5Dst hin.fits_bits
  have hy6_mem : y₆.mem = y₂.mem := h6Mem.trans (h5Mem.trans (h4Mem.trans h3Mem))
  have hlog1 : Nat.log 2 (adj.length + 2) ≤ adj.length + 2 := Nat.log_le_self _ _
  have hlog2 : Nat.log 2 (ps.length + midEdgeCount adj ps ts + ts.length + 1) ≤
      ps.length + midEdgeCount adj ps ts + ts.length + 1 := Nat.log_le_self _ _
  have hlog3 : Nat.log 2 ts.length ≤ ts.length := Nat.log_le_self _ _
  have hlog4 := log_bitLength_le hin.ps_lt hin.ts_lt
  have hmid_le := midEdgeCount_le_psDegSum adj ps ts
  refine ⟨y₆, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).mono (by omega),
    ⟨⟨h6b.rN_eq, h6b.rOff_eq, h6b.rEdge_eq, h6b.rPsPtr_eq, h6b.rPsLen_eq,
      h6b.rTsPtr_eq, h6b.rTsLen_eq, h6b.rFr_eq⟩,
     ⟨h6Base, h6Limb, h6Mid, h6b.rOne_eq⟩,
     fun u hu => by rw [hy6_mem]; exact h2_inTs u hu,
     fun a ha => by rw [hy6_mem]; exact h2_below a ha,
     fun a ha => by rw [hy6_mem, h2_fr a (.inr ha)]; exact h1_zero a (by omega)⟩⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
