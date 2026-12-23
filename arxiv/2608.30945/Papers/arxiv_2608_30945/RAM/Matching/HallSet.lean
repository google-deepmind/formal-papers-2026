/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.HallLoop
public import Papers.arxiv_2608_30945.RAM.Step.Dispatch

import Papers.arxiv_2608_30945.RAM.Weighted.InstanceMath

/-!
# `HallSetCallee` interface for `hallDeficientSetCode`

Packages `hallDeficientSetCode F` (`RAM/Matching/HallLoop.lean`) into the `RAM.Step.HallSetCallee`
interface of `RAM/Step/Dispatch.lean` and proves `Step.HallSetCalleeSpec F (hallSetCallee F)` for
every flow oracle `F`:

* `hallSetCallee F`: the `Step.HallSetCallee` bundle with `cCalls = 1`, `cFr = 5`,
  `dFr = 7 * F.c + 3`, and `cTime = 330 + 27 * flowCallConst F`.
* `hallSetCallee_spec F`: derives the `Step.HallSetPost` frontier, matching-call count,
  `MatchingFlowSize`, and real-valued running-time bounds from `hallDeficientSetCode_spec F`
  together with `RAM/Weighted/InstanceMath.lean`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow Papers.arxiv_2608_30945.RAM.Weighted

/-! ## `Step.HallSetCallee` bundle -/

/-- `Step.HallSetCallee` bundle delivering `hallDeficientSetCode F` to `RAM/Step/Dispatch.lean`. -/
@[expose] def hallSetCallee (F : FlowOracle) : Step.HallSetCallee where
  regs := hallRegs F
  rSt := HallReg.hSt F
  rFr := HallReg.hFr F
  rOutPtr := HallReg.hOutPtr F
  rOutLen := HallReg.hOutLen F
  code := hallDeficientSetCode F
  cTime := 330 + 27 * flowCallConst F
  cCalls := 1
  cFr := 5
  dFr := 7 * F.c + 3

/-! ## Private size, frontier, and time-bound helpers -/

/-- For any duplicate-free subset `D'` of `S.terminals`, `D'.length ≤ I.terminals.length`. -/
private theorem subset_terminals_length_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {D' : List ℕ} (hInv : GLWInv I S) (hnd : D'.Nodup) (hsub : ∀ t ∈ D', t ∈ S.terminals) :
    D'.length ≤ I.terminals.length :=
  (hnd.subperm fun t ht => hInv.terminals_sub_orig (hsub t ht)).length_le

/-- Every matching instance queried during `hallDeficientSetCode` satisfies the quadratic encode
size bound `64 * L ^ 2`, giving `2 ^ wordSize F.c inst.encode ≤ (L + 1) ^ (7 * F.c)`. -/
private theorem hallCall_wordSize_le (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {D' : List ℕ} {L : ℕ}
    (hVal : I.IsValid) (hInv : GLWInv I S) (hEdges : Algorithm.numEdges S.adj ≤ I.m)
    (hL : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hnd : D'.Nodup) (hsub : ∀ t ∈ D', t ∈ S.terminals) :
    let inst := matchingFlowInstance S.adj S.nonterminals D'
    2 ^ wordSize F.c inst.encode ≤ (L + 1) ^ (7 * F.c) := by
  intro inst
  have hwf : StateWellFormed S := Weighted.GLWInv.toStateWellFormed hVal hInv
  have hps_lt : ∀ p ∈ S.nonterminals, p < S.adj.length := nonterminals_lt hwf
  have hts_lt : ∀ t ∈ D', t < S.adj.length := fun t ht => hwf.terminals_lt t (hsub t ht)
  have hinst_val : inst.IsValid := matchingFlowInstance_isValid hps_lt hts_lt
  have hps_le : S.nonterminals.length ≤ I.n := hInv.adj_len ▸ nonterminals_length_le hwf
  have hD'_le : D'.length ≤ I.terminals.length := subset_terminals_length_le hInv hnd hsub
  have hm_le : inst.m ≤ L := by
    have hm1 := matchingFlowInstance_m_le (adj := S.adj) (ts := D') (nonterminals_nodup hwf) hps_lt
    have hsum : (S.adj.map List.length).sum = Algorithm.numEdges S.adj := rfl
    dsimp only [inst]; omega
  have hcap_le : inst.maxCapacity ≤ L := by
    have hc := matchingFlowInstance_maxCapacity_le S.adj S.nonterminals D'
    dsimp only [inst]; omega
  have hcost_le : inst.maxCost ≤ L := by
    have hc := matchingFlowInstance_maxCost_le S.adj S.nonterminals D'
    dsimp only [inst]; omega
  have hdem0 : ∀ d ∈ inst.demand, d = 0 := by
    intro d hd
    exact List.eq_of_mem_replicate hd
  have henc := zeroDemand_encode_size_le_sq hinst_val (by omega)
    (by simp only [inst, matchingFlowInstance, hInv.adj_len]; omega)
    hm_le hcap_le hcost_le hdem0
  have hpow := two_pow_wordSize_le_pow (c := F.c) (d := 2) (by omega) henc
  simpa only [Nat.mul_comm F.c 7] using hpow

/-- Uniform frontier-delta bound `matchingFrontierDelta ≤ 3 * (L + 1) ^ (7 * F.c + 1)`. -/
private theorem hallCall_frontierDelta_le (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {D' : List ℕ} {L : ℕ}
    (hVal : I.IsValid) (hInv : GLWInv I S) (hEdges : Algorithm.numEdges S.adj ≤ I.m)
    (hL : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hnd : D'.Nodup) (hsub : ∀ t ∈ D', t ∈ S.terminals) :
    matchingFrontierDelta F S.adj S.nonterminals D' ≤ 3 * (L + 1) ^ (7 * F.c + 1) := by
  have hwf : StateWellFormed S := Weighted.GLWInv.toStateWellFormed hVal hInv
  have hws := hallCall_wordSize_le F hVal hInv hEdges hL hnd hsub
  have hps_le : S.nonterminals.length ≤ I.n := hInv.adj_len ▸ nonterminals_length_le hwf
  have hD'_le : D'.length ≤ I.terminals.length := subset_terminals_length_le hInv hnd hsub
  have hm_le : (matchingFlowInstance S.adj S.nonterminals D').m ≤ L := by
    have hm1 := matchingFlowInstance_m_le (adj := S.adj) (ts := D') (nonterminals_nodup hwf)
      (nonterminals_lt hwf)
    have hsum : (S.adj.map List.length).sum = Algorithm.numEdges S.adj := rfl
    omega
  have hpow1 : (L + 1) ^ (7 * F.c) ≤ (L + 1) ^ (7 * F.c + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hpowL : L + 1 ≤ (L + 1) ^ (7 * F.c + 1) := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega : 1 ≤ 7 * F.c + 1)
  have hlin : 2 * S.adj.length + 2 + (matchingFlowInstance S.adj S.nonterminals D').m +
      S.adj.length + 2 * D'.length ≤ 2 * (L + 1) := by
    have := hInv.adj_len; omega
  unfold matchingFrontierDelta
  omega

/-- Uniform bit-length bound `(matchingFlowInstance ...).bitLength < 5 * (L + 1) ^ (7 * F.c + 3)`.
-/
private theorem hallCall_bitLength_lt (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {D' : List ℕ} {L : ℕ}
    (hVal : I.IsValid) (hInv : GLWInv I S) (hEdges : Algorithm.numEdges S.adj ≤ I.m)
    (hL : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hnd : D'.Nodup) (hsub : ∀ t ∈ D', t ∈ S.terminals) :
    (matchingFlowInstance S.adj S.nonterminals D').bitLength < 5 * (L + 1) ^ (7 * F.c + 3) := by
  have hwf : StateWellFormed S := Weighted.GLWInv.toStateWellFormed hVal hInv
  have hps_le : S.nonterminals.length ≤ I.n := hInv.adj_len ▸ nonterminals_length_le hwf
  have hD'_le : D'.length ≤ I.terminals.length := subset_terminals_length_le hInv hnd hsub
  have hem_le : midEdgeCount S.adj S.nonterminals D' ≤ I.m := by
    have h1 := midEdgeCount_le_psDegSum S.adj S.nonterminals D'
    have h2 := psDegSum_nonterminals_le hwf
    rw [← numEdges_eq_edgeCount] at h2
    omega
  have hbl := matchingFlowInstance_bitLength_le (nonterminals_lt hwf)
    (fun t ht => hwf.terminals_lt t (hsub t ht))
  have harg_le : S.adj.length + S.nonterminals.length + midEdgeCount S.adj S.nonterminals D' +
      D'.length + 2 ≤ L := by
    have := hInv.adj_len; omega
  have hlog_le : Nat.log 2 (S.adj.length + S.nonterminals.length +
      midEdgeCount S.adj S.nonterminals D' + D'.length + 2) ≤ L :=
    le_trans (Nat.log_le_self 2 _) harg_le
  have hmul_le : (2 * (S.nonterminals.length + midEdgeCount S.adj S.nonterminals D' +
      D'.length) + 5) *
      Nat.log 2 (S.adj.length + S.nonterminals.length + midEdgeCount S.adj S.nonterminals D' +
        D'.length + 2) ≤ (2 * L + 5) * L :=
    Nat.mul_le_mul (by omega) hlog_le
  have hbl_quad : (matchingFlowInstance S.adj S.nonterminals D').bitLength ≤
      2 * L ^ 2 + 17 * L + 18 := by
    have h1 : (2 * L + 5) * L = 2 * L ^ 2 + 5 * L := by ring
    have := hInv.adj_len
    omega
  have hcube : 2 * L ^ 2 + 17 * L + 18 < 5 * (L + 1) ^ 3 := by
    have h4 : 4 ≤ L + 1 := by omega
    have hmul : 4 * (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
      calc 4 * (L + 1) ^ 2 ≤ (L + 1) * (L + 1) ^ 2 := Nat.mul_le_mul_right _ h4
        _ = (L + 1) ^ 3 := by ring
    have hexp : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
    omega
  have hpow : (L + 1) ^ 3 ≤ (L + 1) ^ (7 * F.c + 3) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left 3 _)
  omega

/-- Per-call encode-length bound `inst.encode.length + 1 ≤ 27 * (I.n + I.m + 1)` for every
matching instance in `calls`. -/
private theorem hallCall_encode_length_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {D' : List ℕ} (hVal : I.IsValid) (hPos : HasPositiveWeights I) (hInv : GLWInv I S)
    (hEdges : Algorithm.numEdges S.adj ≤ I.m) (hD'_m : D'.length ≤ edgeCount S.adj) :
    (matchingFlowInstance S.adj S.nonterminals D').encode.length + 1 ≤ 27 * (I.n + I.m + 1) := by
  have hwf : StateWellFormed S := Weighted.GLWInv.toStateWellFormed hVal hInv
  have hps_m : S.nonterminals.length ≤ I.m :=
    le_trans (glwInv_nonterminals_le_edges hPos hInv) hEdges
  have hem_m : midEdgeCount S.adj S.nonterminals D' ≤ I.m := by
    have h1 := midEdgeCount_le_psDegSum S.adj S.nonterminals D'
    have h2 := psDegSum_nonterminals_le hwf
    rw [← numEdges_eq_edgeCount] at h2
    omega
  have hD'_le : D'.length ≤ I.m := by rw [← numEdges_eq_edgeCount] at hD'_m; omega
  have hel := matchingFlowInstance_encode_length S.adj S.nonterminals D'
  have hif : (if D'.length = 0 then 16 else 17) ≤ 17 := by split_ifs <;> omega
  have := hInv.adj_len
  omega

/-- Splits the flow-call sum `(calls.map (fun inst => C * (timeBound + |enc| + 1))).sum` into
`C * (calls.map timeBound).sum` plus a linear-in-`calls.length` term. -/
private theorem flowCost_sum_le (F : FlowOracle) {B : ℕ} (calls : List MinCostFlow.Instance)
    (hEnc : ∀ inst ∈ calls, inst.encode.length + 1 ≤ B) :
    (calls.map fun inst =>
      (flowCallConst F : ℝ) * (timeBound F.K F.ε inst + inst.encode.length + 1)).sum ≤
      (flowCallConst F : ℝ) * (calls.map (timeBound F.K F.ε)).sum +
        (flowCallConst F : ℝ) * (calls.length : ℝ) * (B : ℝ) := by
  induction calls with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, mul_zero,
      zero_mul, add_zero, le_refl]
  | cons inst rest ih =>
    have hhd : (inst.encode.length : ℝ) + 1 ≤ (B : ℝ) := by
      exact_mod_cast hEnc inst List.mem_cons_self
    have htl := ih fun j hj => hEnc j (List.mem_cons_of_mem inst hj)
    have hC : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
    have hmul : (flowCallConst F : ℝ) * ((inst.encode.length : ℝ) + 1) ≤
        (flowCallConst F : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hhd hC
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Sum of `timeBound F.K F.ε` over valid instances is nonnegative. -/
private theorem timeBound_sum_nonneg (F : FlowOracle) (calls : List MinCostFlow.Instance)
    (hVal : ∀ inst ∈ calls, inst.IsValid) :
    (0 : ℝ) ≤ (calls.map (timeBound F.K F.ε)).sum := by
  induction calls with
  | nil => simp only [List.map_nil, List.sum_nil, le_refl]
  | cons inst rest ih =>
    obtain ⟨_, time, _, _, htb⟩ := F.run_spec inst (hVal inst List.mem_cons_self)
    have h0 : (0 : ℝ) ≤ timeBound F.K F.ε inst := le_trans (Nat.cast_nonneg time) htb
    have h1 := ih fun j hj => hVal j (List.mem_cons_of_mem inst hj)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Derives `Step.HallSetPost.time_le` from the instruction bound of `hallDeficientSetCode_spec`. -/
private theorem hallSet_timeLe (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {T : ℕ} {calls : List MinCostFlow.Instance}
    (hVal : I.IsValid) (hPos : HasPositiveWeights I) (hInv : GLWInv I S)
    (hEdges : Algorithm.numEdges S.adj ≤ I.m)
    (hShape : ∀ inst ∈ calls, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
      D'.length ≤ edgeCount S.adj ∧ inst = matchingFlowInstance S.adj S.nonterminals D')
    (hLen : calls.length ≤ (min I.terminals.length I.m) ^ 2)
    (hTime : (T : ℝ) ≤ (42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) +
      (calls.length : ℝ) * (215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) +
      (calls.map fun inst =>
        (flowCallConst F : ℝ) * (timeBound F.K F.ε inst + inst.encode.length + 1)).sum) :
    (T : ℝ) ≤ ((330 + 27 * flowCallConst F : ℕ) : ℝ) *
      ((calls.map (timeBound F.K F.ε)).sum +
        ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1)) := by
  have hwf : StateWellFormed S := Weighted.GLWInv.toStateWellFormed hVal hInv
  have hnm : edgeCount S.adj ≤ I.m := by rw [← numEdges_eq_edgeCount]; exact hEdges
  have hSumNonneg : (0 : ℝ) ≤ (calls.map (timeBound F.K F.ε)).sum :=
    timeBound_sum_nonneg F calls fun inst hinst => by
      obtain ⟨D', _, hsub, _, rfl⟩ := hShape inst hinst
      exact matchingFlowInstance_isValid (nonterminals_lt hwf)
        (fun t ht => hwf.terminals_lt t (hsub t ht))
  have hEncSum := flowCost_sum_le F (B := 27 * (I.n + I.m + 1)) calls fun inst hinst => by
    obtain ⟨D', _, _, hDm, rfl⟩ := hShape inst hinst
    exact hallCall_encode_length_le hVal hPos hInv hEdges hDm
  have hBaseR : ((42 * S.adj.length + 7 * edgeCount S.adj + 80 : ℕ) : ℝ) ≤
      80 * ((I.n : ℝ) + I.m + 1) := by
    exact_mod_cast (show 42 * S.adj.length + 7 * edgeCount S.adj + 80 ≤ 80 * (I.n + I.m + 1) by
      have := hInv.adj_len; omega)
  have hPerR : ((215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) : ℝ) ≤
      330 * ((I.n : ℝ) + I.m + 1) := by
    exact_mod_cast (show 215 * S.adj.length + 90 * edgeCount S.adj + 330 ≤ 330 * (I.n + I.m + 1) by
      have := hInv.adj_len; omega)
  have hLenR : (calls.length : ℝ) ≤ ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hLen
  have hLinNonneg : (0 : ℝ) ≤ (I.n : ℝ) + I.m + 1 := by positivity
  have hTerm1 : (calls.length : ℝ) * ((215 * S.adj.length + 90 * edgeCount S.adj + 330 : ℕ) : ℝ) ≤
      330 * ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hPerR (Nat.cast_nonneg calls.length)
    have h2 := mul_le_mul_of_nonneg_right hLenR (show (0 : ℝ) ≤ 330 * ((I.n : ℝ) + I.m + 1) by
      positivity)
    linarith
  have hTerm2 : (flowCallConst F : ℝ) * (calls.length : ℝ) * ((27 * (I.n + I.m + 1) : ℕ) : ℝ) ≤
      (27 * (flowCallConst F : ℝ)) *
        ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) := by
    have hmul : (calls.length : ℝ) * ((27 * (I.n + I.m + 1) : ℕ) : ℝ) ≤
        ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * (27 * ((I.n : ℝ) + I.m + 1)) := by
      rw [show ((27 * (I.n + I.m + 1) : ℕ) : ℝ) = 27 * ((I.n : ℝ) + I.m + 1) by push_cast; rfl]
      exact mul_le_mul_of_nonneg_right hLenR (by positivity)
    have := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (flowCallConst F))
    linarith
  have hCnonneg : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hBaseExtra : 80 * ((I.n : ℝ) + I.m + 1) ≤
      (330 + 27 * (flowCallConst F : ℝ)) * ((I.n : ℝ) + I.m + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hLinNonneg
  have hFlowExtra : (flowCallConst F : ℝ) * (calls.map (timeBound F.K F.ε)).sum ≤
      (330 + 27 * (flowCallConst F : ℝ)) * (calls.map (timeBound F.K F.ε)).sum :=
    mul_le_mul_of_nonneg_right (by linarith) hSumNonneg
  rw [show ((330 + 27 * flowCallConst F : ℕ) : ℝ) = 330 + 27 * (flowCallConst F : ℝ) by
    push_cast; rfl]
  linarith

/-! ## Main specification: `Step.HallSetCalleeSpec F (hallSetCallee F)` -/

/-- Helper: bounds total Hall-set frontier growth by `5 * (L + 1) ^ (7 * F.c + 3)`. -/
private theorem hallSet_frontier_budget (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {L : ℕ}
    (hInv : GLWInv I S) (hEdges : Algorithm.numEdges S.adj ≤ I.m)
    (hL : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L) :
    min S.terminals.length (edgeCount S.adj) ≤ min I.terminals.length I.m ∧
    4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * (3 * (L + 1) ^ (7 * F.c + 1)) ≤
      5 * (L + 1) ^ (7 * F.c + 3) := by
  have hmin_le_I : min S.terminals.length (edgeCount S.adj) ≤ min I.terminals.length I.m := by
    have hk := subset_terminals_length_le hInv hInv.terminals_nodup fun _ ht => ht
    have hm : edgeCount S.adj ≤ I.m := by rw [← numEdges_eq_edgeCount]; exact hEdges
    exact Nat.le_min.mpr ⟨le_trans (Nat.min_le_left _ _) hk, le_trans (Nat.min_le_right _ _) hm⟩
  refine ⟨hmin_le_I, ?_⟩
  have hmin_sq_le : (min S.terminals.length (edgeCount S.adj)) ^ 2 ≤ (L + 1) ^ 2 :=
    Nat.pow_le_pow_left (le_trans hmin_le_I (le_trans (Nat.min_le_left _ _) (by omega))) 2
  have h1 : 4 * S.adj.length + 2 ≤ 2 * (L + 1) := by have := hInv.adj_len; omega
  have h2 : L + 1 ≤ (L + 1) ^ (7 * F.c + 3) := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega : 1 ≤ 7 * F.c + 3)
  have h3 : (min S.terminals.length (edgeCount S.adj)) ^ 2 * (3 * (L + 1) ^ (7 * F.c + 1)) ≤
      3 * (L + 1) ^ (7 * F.c + 3) := by
    calc (min S.terminals.length (edgeCount S.adj)) ^ 2 * (3 * (L + 1) ^ (7 * F.c + 1))
        ≤ (L + 1) ^ 2 * (3 * (L + 1) ^ (7 * F.c + 1)) := Nat.mul_le_mul_right _ hmin_sq_le
      _ = 3 * ((L + 1) ^ 2 * (L + 1) ^ (7 * F.c + 1)) := by ring
      _ = 3 * (L + 1) ^ (2 + (7 * F.c + 1)) := by rw [← Nat.pow_add]
      _ = 3 * (L + 1) ^ (7 * F.c + 3) := by congr 2; omega
  omega

/-- `hallSetCallee F` satisfies `Step.HallSetCalleeSpec F` for every flow oracle `F`. -/
theorem hallSetCallee_spec (F : FlowOracle) : Step.HallSetCalleeSpec F (hallSetCallee F) where
  rSt_ne_rFr := by
    intro h; have := congrArg Fin.val h; dsimp only [hallSetCallee] at this; omega
  isRandFree := isRandFree_hallDeficientSetCode F
  exec := by
    intro I w st ℓ fr L S x hVal hPos hInv _ hEdges hL hHolds hxSt hxFr hFit
    have hwf : StateWellFormed S := Weighted.GLWInv.toStateWellFormed hVal hInv
    set winMax := 3 * (L + 1) ^ (7 * F.c + 1)
    obtain ⟨hmin_le_I, hfr_budget⟩ := hallSet_frontier_budget F hInv hEdges hL
    have hfit_mem : fr + 4 * S.adj.length + 2 +
        (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ w := by
      dsimp only [hallSetCallee] at hFit; dsimp only [winMax]; omega
    obtain ⟨y, T, calls, hex, hpost, hTime⟩ := hallDeficientSetCode_spec F hxSt hxFr hwf hHolds
      (fun D' hnd hsub => hallCall_frontierDelta_le F hVal hInv hEdges hL hnd hsub)
      hfit_mem
      (fun D' hnd hsub =>
        lt_of_lt_of_le (hallCall_bitLength_lt F hVal hInv hEdges hL hnd hsub)
          (by dsimp only [hallSetCallee] at hFit; omega))
    have hCallsLen : calls.length ≤ (min I.terminals.length I.m) ^ 2 :=
      le_trans hpost.calls_length_le (Nat.pow_le_pow_left hmin_le_I 2)
    have hfrLe : y.regs (HallReg.hFr F) ≤ fr + 5 * (L + 1) ^ (7 * F.c + 3) := by
      have hmul := Nat.mul_le_mul_right winMax hpost.calls_length_le
      have hle := hpost.fr_le; dsimp only [winMax] at hmul hfr_budget; omega
    have hps_m : S.nonterminals.length ≤ I.m :=
      le_trans (glwInv_nonterminals_le_edges hPos hInv) hEdges
    have hCallsSize : ∀ inst ∈ calls, MatchingFlowSize inst I.n I.m I.terminals.length :=
      hpost.calls_matchingFlowSize hwf (by rw [hInv.adj_len])
        (by rw [← numEdges_eq_edgeCount]; exact hEdges)
        (subset_terminals_length_le hInv hInv.terminals_nodup fun _ ht => ht) hps_m
    refine ⟨y, y.regs (HallReg.hFr F), T, calls, hex,
      { regs_rSt_eq := hpost.st_eq, regs_rFr_eq := rfl, regs_rOutLen_eq := hpost.outLen_eq,
        outPtr_ge := hpost.outPtr_ge, outPtr_end := hpost.outEnd_le, holds_D := hpost.holds_out,
        fr_ge := hpost.fr_ge, fr_le := hfrLe, frame_below := hpost.frame_below,
        zero_above := hpost.zero_above,
        calls_len := by dsimp only [hallSetCallee]; simpa only [one_mul] using hCallsLen,
        calls_size := hCallsSize,
        time_le := hallSet_timeLe F hVal hPos hInv hEdges hpost.calls_shape hCallsLen hTime }⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
