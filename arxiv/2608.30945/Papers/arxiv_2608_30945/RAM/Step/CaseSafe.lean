/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Step.CaseAlive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_30945.GLW.Correct
import Papers.arxiv_2608_30945.RAM.Bridge.Matching
import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
import Papers.arxiv_2608_30945.RAM.Matching.HallSetMath

/-!
# Top-level matching test and Operation (iii) (`removeSafeEdgeWith`)

Proves:
* `matchingFrontierDelta_le_pow` and `matchingEncode_size_le_sq`: polynomial frontier and linear
  encoding bounds for any matching flow call whose `ps` and `ts` have length at most `I.m`.
* `topMatchCode_spec`: verifies `topMatchCode F C`, which checks `numEdges S.adj < k` in `O(1)`
  (returning `rFound = 0` with `topM = []` when no saturating matching can exist) and otherwise
  builds `S.nonterminals` via `SafeEdge.BuildIndexArrays.program` and calls
  `Matching.matchingRoutineCSR F` (`topM = [matchingFlowInstance ...]`). Shared with `CaseRound`.
* `stepCode_case_safeEdge`: verifies `stepCode F C` for Operation (iii) with
  `StepAccountSafeEdge`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM MinCostFlow
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Weighted
open StepReg Matching.MatchRoutineReg

/-! ## Pure matching-call bounds (shared with `CaseRound`) -/

/-- Converts `Matching.HoldsMatching` into `SafeEdge.HoldsPairs` (identical interleaved layout). -/
theorem holdsPairs_of_holdsMatching {mem : ℕ → ℕ} {ptr : ℕ} {M : List (ℕ × ℕ)}
    (h : Matching.HoldsMatching mem ptr M) : SafeEdge.HoldsPairs mem ptr M where
  fst i hi := h.get_fst i hi
  snd i hi := h.get_snd i hi

/-- When `Algorithm.numEdges S.adj < S.terminals.length`, no matching saturates `S.terminals`, so
any oracle satisfying `IsMatchingOracle` returns `none`. -/
theorem matching_eq_none_of_edges_lt_k {I : WeightedInstance} {S : Algorithm.GLWState}
    {M : Algorithm.MatchingOracle} (hM : IsMatchingOracle M)
    (hval : I.IsValid) (hinv : GLWInv I S)
    (hlt : Algorithm.numEdges S.adj < S.terminals.length) :
    M S.adj S.nonterminals S.terminals = none := by
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  cases hres : M S.adj S.nonterminals S.terminals with
  | none => rfl
  | some pairs =>
    have hdisj : List.Disjoint S.nonterminals S.terminals := fun x hx => by
      have hmem := (List.mem_filter.mp hx).right
      simpa only [decide_eq_true_eq] using hmem
    have hspec := hM.some_spec hinv.isNormalized (Matching.nonterminals_nodup hwf)
      hwf.terminals_nodup hdisj (Matching.nonterminals_lt hwf) hwf.terminals_lt hres
    have hle := terminals_le_numEdges_of_matching (Matching.nonterminals_nodup hwf)
      (Matching.nonterminals_lt hwf) hwf.terminals_nodup hspec
    omega

/-- Upper bound on `(matchingFlowInstance adj ps ts).bitLength` and encode size in terms of `L`. -/
theorem matchingEncode_size_le_sq {I : WeightedInstance} {adj : List (List ℕ)} {ps ts : List ℕ}
    {L : ℕ} (hn : adj.length ≤ I.n) (hm : edgeCount adj ≤ I.m)
    (hps_nd : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hps_m : ps.length ≤ I.m) (hts_m : ts.length ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L) :
    let inst := matchingFlowInstance adj ps ts
    inst.bitLength ≤ 48 * L ^ 2 ∧
      inst.encode.length + inst.encode.foldr max 0 + 2 ≤ 64 * L ^ 2 ∧
      inst.encode.length + 1 ≤ 28 * (I.n + I.m + 1) := by
  intro inst
  have hL3 : 3 ≤ L := by omega
  have hLsq : 3 * L ≤ L ^ 2 := by nlinarith only [hL3]
  have hmid : Matching.midEdgeCount adj ps ts ≤ I.m :=
    (Matching.midEdgeCount_le_edgeCount hps_nd hps_lt).trans hm
  have hm_eq : inst.m = ps.length + Matching.midEdgeCount adj ps ts + ts.length + 1 :=
    Matching.matchingFlowInstance_m adj ps ts
  have henc_eq : inst.encode.length = 2 * adj.length +
      9 * (ps.length + Matching.midEdgeCount adj ps ts + ts.length) +
      (if ts.length = 0 then 16 else 17) := Matching.matchingFlowInstance_encode_length adj ps ts
  have henc_lin : inst.encode.length + 1 ≤ 28 * (I.n + I.m + 1) := by
    rw [henc_eq]; split_ifs <;> omega
  have hbl_raw : inst.bitLength ≤ 2 * adj.length +
      10 * (ps.length + Matching.midEdgeCount adj ps ts + ts.length) + 18 +
      (2 * (ps.length + Matching.midEdgeCount adj ps ts + ts.length) + 5) *
        Nat.log 2 (adj.length + ps.length + Matching.midEdgeCount adj ps ts + ts.length + 2) :=
    Matching.matchingFlowInstance_bitLength_le hps_lt hts_lt
  have hsum_le : adj.length + ps.length + Matching.midEdgeCount adj ps ts + ts.length + 2 ≤ 3 * L :=
    by omega
  have hlog_le : Nat.log 2 (adj.length + ps.length + Matching.midEdgeCount adj ps ts +
      ts.length + 2) ≤ 3 * L := (Nat.log_le_self 2 _).trans hsum_le
  have hbl_le : inst.bitLength ≤ 48 * L ^ 2 := by
    have hmul : (2 * (ps.length + Matching.midEdgeCount adj ps ts + ts.length) + 5) *
        Nat.log 2 (adj.length + ps.length + Matching.midEdgeCount adj ps ts + ts.length + 2) ≤
        (6 * L) * (3 * L) := Nat.mul_le_mul (by omega) hlog_le
    have h1 : 6 * L * (3 * L) = 18 * L ^ 2 := by ring
    have h2 : 2 * adj.length + 10 * (ps.length + Matching.midEdgeCount adj ps ts + ts.length) +
        18 ≤ 10 * L ^ 2 := by
      have hlin : 2 * adj.length + 10 * (ps.length + Matching.midEdgeCount adj ps ts + ts.length) +
          18 ≤ 30 * L := by omega
      omega
    exact le_trans hbl_raw (by omega)
  have hlw_le : inst.limbWidth ≤ 48 * L ^ 2 := by
    unfold MinCostFlow.Instance.limbWidth
    have hlog := Nat.log_le_self 2 inst.bitLength
    have hsq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    by_cases hbl0 : inst.bitLength = 0
    · rw [hbl0, Nat.log_zero_right]; omega
    · have hlt := Nat.log_lt_self 2 hbl0; omega
  have hmax_le : inst.encode.foldr max 0 ≤ 48 * L ^ 2 := by
    have h1 := Matching.matchingFlowInstance_encode_foldr_max_le hps_lt hts_lt
    have h2 : max (adj.length + 2) inst.m ≤ 48 * L ^ 2 := max_le (by omega) (by omega)
    exact h1.trans (max_le hlw_le h2)
  have henc_L : inst.encode.length + 2 ≤ 16 * L ^ 2 := by
    have hlin : inst.encode.length + 2 ≤ 48 * L := by omega
    omega
  exact ⟨hbl_le, by omega, henc_lin⟩

/-- Polynomial bound on `matchingFrontierDelta F adj ps ts` in terms of `L + 1`. -/
theorem matchingFrontierDelta_le_pow (F : FlowOracle) {I : WeightedInstance}
    {adj : List (List ℕ)} {ps ts : List ℕ} {L : ℕ}
    (hn : adj.length ≤ I.n) (hm : edgeCount adj ≤ I.m)
    (hps_nd : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hps_m : ps.length ≤ I.m) (hts_m : ts.length ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L) :
    Matching.matchingFrontierDelta F adj ps ts ≤ 2 * (L + 1) ^ (F.c * 7) := by
  have hL3 : 3 ≤ L := by omega
  obtain ⟨_, henc_sq, _⟩ := matchingEncode_size_le_sq hn hm hps_nd hps_lt hts_lt hps_m hts_m hL_ge
  have hpow : 2 ^ wordSize F.c (matchingFlowInstance adj ps ts).encode ≤ (L + 1) ^ (F.c * 7) :=
    two_pow_wordSize_le_pow (c := F.c) (d := 2) hL3 henc_sq
  have hmid : Matching.midEdgeCount adj ps ts ≤ I.m :=
    (Matching.midEdgeCount_le_edgeCount hps_nd hps_lt).trans hm
  have hm_eq := Matching.matchingFlowInstance_m adj ps ts
  have hfc : 1 ≤ F.c := F.c_pos
  have hsq : (L + 1) ^ 2 ≤ (L + 1) ^ (F.c * 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : 2 * adj.length + 2 + (matchingFlowInstance adj ps ts).m + adj.length + 2 * ts.length ≤
      (L + 1) ^ 2 := by
    have h1 : 5 * L ≤ (L + 1) ^ 2 := by nlinarith only [hL3]
    have h2 : 2 * adj.length + 2 + (matchingFlowInstance adj ps ts).m + adj.length +
        2 * ts.length ≤ 5 * L := by omega
    exact h2.trans h1
  unfold Matching.matchingFrontierDelta
  omega

/-- Every state produced by `removeSafeEdgeWith` keeps `alive` and `terminals` unchanged. -/
theorem removeSafeEdgeWith_alive_terms {S S' : Algorithm.GLWState}
    {A : Algorithm.SplitAssignmentOracle} {M : List (ℕ × ℕ)}
    (h : S.removeSafeEdgeWith A M = some S') :
    S'.alive = S.alive ∧ S'.terminals = S.terminals := by
  unfold Algorithm.GLWState.removeSafeEdgeWith at h
  simp only [bind, Option.bind] at h
  cases hE : Algorithm.secondaryEdges S.adj M with
  | none => rw [hE] at h; cases h
  | some E =>
    rw [hE] at h; dsimp only at h
    cases hA : A S (S.criticalityCost E) with
    | none => rw [hA] at h; cases h
    | some α =>
      rw [hA] at h; dsimp only at h
      cases hF : E.find? _ with
      | none => rw [hF] at h; cases h
      | some e =>
        rw [hF] at h; dsimp only at h
        have hEq := Option.some.inj h
        rw [← hEq]; exact ⟨rfl, rfl⟩

/-- For every `FlowOracle`, the linear vertex-reading constant `F.K` is nonnegative (otherwise
taking a large edgeless instance `⟨n, [], replicate n 0⟩` makes `timeBound F.K F.ε` negative). -/
theorem flowOracle_K_nonneg (F : FlowOracle) : 0 ≤ F.K := by
  by_contra hlt
  push Not at hlt
  set C : ℝ := (2 : ℝ) ^ (1 + F.ε 0) * Real.log 2 * Real.log 2
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (-F.K))
  let inst : MinCostFlow.Instance := ⟨n, [], List.replicate n 0⟩
  have hval : inst.IsValid := ⟨(fun _ he => by cases he), List.length_replicate⟩
  obtain ⟨time, hspec⟩ := F.answer_spec hval
  have hfold0 : ∀ k, (List.replicate k (0 : ℕ)).foldr max 0 = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, List.foldr_cons, ih, Nat.max_self]
  have hcap0 : inst.maxCapacity = 0 := by
    simp only [inst, MinCostFlow.Instance.maxCapacity, List.map_nil, List.nil_append,
      List.map_replicate, Int.natAbs_zero, hfold0]
  have htb : timeBound F.K F.ε inst = F.K * (n : ℝ) + C := by
    simp only [timeBound, hcap0, inst, MinCostFlow.Instance.m, MinCostFlow.Instance.maxCost,
      List.length_nil, List.map_nil, List.foldr_nil, Nat.cast_zero, zero_add, C]
  have hneg : F.K * (n : ℝ) + C < 0 := by
    have hpos : 0 < -F.K := by linarith
    have hmul : C < (-F.K) * (n : ℝ) := by
      have := (div_lt_iff₀ hpos).mp hn
      linarith
    linarith
  have hnn : (0 : ℝ) ≤ (time : ℝ) := Nat.cast_nonneg _
  linarith [hspec.time_le]

/-- `MinCostFlow.timeBound F.K F.ε inst` is nonnegative for every `FlowOracle` and flow instance. -/
theorem timeBound_nonneg (F : FlowOracle) (inst : MinCostFlow.Instance) :
    0 ≤ timeBound F.K F.ε inst := by
  unfold MinCostFlow.timeBound
  have hK : 0 ≤ F.K := flowOracle_K_nonneg F
  have h1 : (1 : ℝ) ≤ (inst.maxCapacity : ℝ) + 2 := by
    have : (0 : ℝ) ≤ inst.maxCapacity := Nat.cast_nonneg _; linarith
  have h2 : (1 : ℝ) ≤ (inst.maxCost : ℝ) + 2 := by
    have : (0 : ℝ) ≤ inst.maxCost := Nat.cast_nonneg _; linarith
  have h3 : (0 : ℝ) ≤ ((inst.m : ℝ) + 2) ^ (1 + F.ε inst.m) :=
    Real.rpow_nonneg (by positivity) _
  have h4 : 0 ≤ Real.log ((inst.maxCapacity : ℝ) + 2) := Real.log_nonneg h1
  have h5 : 0 ≤ Real.log ((inst.maxCost : ℝ) + 2) := Real.log_nonneg h2
  positivity

/-- Helper: `48 * L ^ 2 < 2 ^ w` whenever `3 ≤ L`, `1 ≤ F.c`, and
`fr + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w`. -/
theorem bitLength_lt_of_match_window {F : FlowOracle} {w fr L b : ℕ}
    (hL3 : 3 ≤ L) (hb : b ≤ 48 * L ^ 2) (hwin : fr + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w) :
    b < 2 ^ w := by
  have hfc : 1 ≤ F.c := F.c_pos
  have h16 : 16 ≤ (L + 1) ^ 2 := by nlinarith only [hL3]
  have hsqL : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h48 : 48 * L ^ 2 ≤ 3 * (L + 1) ^ 4 := by
    have h4 : (L + 1) ^ 4 = (L + 1) ^ 2 * (L + 1) ^ 2 := by ring
    nlinarith only [h16, hsqL, h4]
  have hpow4 : (L + 1) ^ 4 ≤ (L + 1) ^ (F.c * 7) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (hb.trans (h48.trans (by omega))) hwin

/-! ## Verification of `topMatchCode` -/

/-- Postcondition of `topMatchCode F C`: either `m_cur < k` (`topM = []`, `rFound = 0`) or one
matching flow call was performed (`topM = [matchingFlowInstance ...]`), preserving `HoldsState` and
writing `M` at `rMPtr` whenever `flowMatchingOracle F` returns `some M`. -/
structure TopMatchPost (F : FlowOracle) (C : StepCallees) (I : WeightedInstance)
    (st ℓ fr L : ℕ) (S : Algorithm.GLWState) (y : Data (stepRegs F C))
    (fr1 T : ℕ) (topM : List MinCostFlow.Instance) : Prop where
  /-- State `S` remains held at `st` with updated frontier `fr1`. -/
  holdsState : HoldsState y.mem st ℓ I.m fr1 S
  /-- `rSt` is preserved. -/
  regs_rSt_eq : y.regs (rSt F C) = st
  /-- `rFr` holds `fr1`. -/
  regs_rFr_eq : y.regs (rFr F C) = fr1
  /-- `rZero` holds `0`. -/
  regs_rZero_eq : y.regs (rZero F C) = 0
  /-- `rOne` holds `1`. -/
  regs_rOne_eq : y.regs (rOne F C) = 1
  /-- Frontier does not decrease. -/
  fr_ge : fr ≤ fr1
  /-- Frontier advances by at most `3 * (L + 1) ^ (F.c * 7)`. -/
  fr_le : fr1 ≤ fr + 3 * (L + 1) ^ (F.c * 7)
  /-- At most one top-level matching flow call is made. -/
  topM_len : topM.length ≤ 1
  /-- Every top-level matching flow call satisfies `MatchingFlowSize`. -/
  topM_size : ∀ inst ∈ topM, MatchingFlowSize inst I.n I.m I.terminals.length
  /-- `rFound = 1` iff `flowMatchingOracle F` returns `some _`. -/
  regs_rFound_eq : y.regs (rFound F C) =
    if (flowMatchingOracle F S.adj S.nonterminals S.terminals).isSome then 1 else 0
  /-- When `flowMatchingOracle F` returns `some M`, `rMPtr` holds `M` below `fr1`. -/
  holds_some : ∀ M, flowMatchingOracle F S.adj S.nonterminals S.terminals = some M →
    SafeEdge.HoldsPairs y.mem (y.regs (rMPtr F C)) M ∧ y.regs (rMPtr F C) + 2 * M.length ≤ fr1
  /-- Real instruction bound for `topMatchCode`. -/
  time_le : (T : ℝ) ≤ (29 * flowCallConst F + 350 : ℕ) *
    ((topM.map (timeBound F.K F.ε)).sum + ((I.n : ℝ) + I.m + 1))

/-- Helper: writes to a register with index `≥ 16` leave caller registers `< 16` unchanged. -/
private theorem set_regs_cal {F : FlowOracle} {C : StepCallees} (d : Data (stepRegs F C))
    (t : Fin (stepRegs F C)) (ht : 16 ≤ t.1) (v : ℕ)
    (r : Fin (stepRegs F C)) (hr : r.1 < 16) : (d.set t v).regs r = d.regs r :=
  set_regs_ne (by omega) d v

/-- Helper: executes the first 6 instructions of `topMatchCode` loading `rTmp1 = numEdges S.adj`
before continuation `rest`. -/
private theorem exec_topMatchLoadM_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : x.regs (rSt F C) = st) :
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (rTmp1 F C) (rSt F C))) <|
           Code.seq (.op (.const (rTmp2 F C) 11)) <|
           Code.seq (.op (.bin .add (rTmp2 F C) (rSt F C) (rTmp2 F C))) <|
           Code.seq (.op (.load (rTmp2 F C) (rTmp2 F C))) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rTmp2 F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (rTmp1 F C) (rTmp1 F C))) <| rest) x y (T + 6)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      z.regs (rTmp1 F C) = Algorithm.numEdges S.adj := by
  have hse := hS.state_end_le
  have hf11 : Fits w 11 := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfa11 : Fits w (st + 11) := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfOffN : Fits w (offBase st S.adj.length + S.adj.length) :=
    hfit.of_le (by dsimp only [offBase, stateEnd] at hse ⊢; omega)
  have hN : x.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq
  have hM : x.mem (offBase st S.adj.length + S.adj.length) = Algorithm.numEdges S.adj :=
    (hS.csr.off S.adj.length le_rfl).trans (csrOffset_length S.adj)
  let z1 := x.set (rTmp1 F C) (x.mem (x.regs (rSt F C)))
  let z2 := z1.set (rTmp2 F C) 11
  let z3 := z2.set (rTmp2 F C) (z2.regs (rSt F C) + z2.regs (rTmp2 F C))
  let z4 := z3.set (rTmp2 F C) (z3.mem (z3.regs (rTmp2 F C)))
  let z5 := z4.set (rTmp1 F C) (z4.regs (rTmp2 F C) + z4.regs (rTmp1 F C))
  let z6 := z5.set (rTmp1 F C) (z5.mem (z5.regs (rTmp1 F C)))
  have hz2St : z2.regs (rSt F C) = st := by
    dsimp only [z2, z1]
    repeat rw [set_regs_cal _ _ (by dsimp only; omega) _ _ (by dsimp only; omega)]
    exact hrSt
  have hz3T2 : z3.regs (rTmp2 F C) = st + 11 := by
    dsimp only [z3]; rw [set_regs_self, hz2St]; exact congrArg (st + ·) (set_regs_self _ _ _)
  have hz4T2 : z4.regs (rTmp2 F C) = offBase st S.adj.length := by
    dsimp only [z4]; rw [set_regs_self, hz3T2]; exact hS.header.off_ptr_eq
  have hz4T1 : z4.regs (rTmp1 F C) = S.adj.length := by
    dsimp only [z4, z3, z2, z1]
    rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
      set_regs_ne (by dsimp only; omega), set_regs_self, hrSt]; exact hN
  have hz5T1 : z5.regs (rTmp1 F C) = offBase st S.adj.length + S.adj.length := by
    dsimp only [z5]; rw [set_regs_self, hz4T2, hz4T1]
  refine ⟨z6, fun y T hR => (ExecWithin.load.seq ((ExecWithin.const hf11).seq
      ((ExecWithin.bin (f := .add) (by
        dsimp only [BinOp.eval]; rw [hz2St, show z2.regs (rTmp2 F C) = 11 from set_regs_self _ _ _]
        exact hfa11)).seq
      (ExecWithin.load.seq ((ExecWithin.bin (f := .add) (by
        dsimp only [BinOp.eval]; rw [hz4T2, hz4T1]; exact hfOffN)).seq
      (ExecWithin.load.seq hR)))))).mono (by omega), rfl, fun r hr => by
    dsimp only [z6, z5, z4, z3, z2, z1]
    repeat rw [set_regs_cal _ _ (by dsimp only; omega) _ _ hr],
    by dsimp only [z6]; rw [set_regs_self, hz5T1]; exact hM⟩

/-- Helper: execute the 9-instruction header load of `topMatchCode` (`rTmp1 = numEdges S.adj`,
`rTmp2 = S.terminals.length`) before continuation `rest`. -/
private theorem exec_topMatchSetup_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1) :
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (rTmp1 F C) (rSt F C))) <|
           Code.seq (.op (.const (rTmp2 F C) 11)) <|
           Code.seq (.op (.bin .add (rTmp2 F C) (rSt F C) (rTmp2 F C))) <|
           Code.seq (.op (.load (rTmp2 F C) (rTmp2 F C))) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rTmp2 F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (rTmp1 F C) (rTmp1 F C))) <|
           Code.seq (.op (.const (rTmp2 F C) 5)) <|
           Code.seq (.op (.bin .add (rTmp2 F C) (rSt F C) (rTmp2 F C))) <|
           Code.seq (.op (.load (rTmp2 F C) (rTmp2 F C))) <| rest) x y (T + 9)) ∧
      z.mem = x.mem ∧ z.regs (rSt F C) = st ∧ z.regs (rFr F C) = fr ∧
      z.regs (rZero F C) = 0 ∧ z.regs (rOne F C) = 1 ∧
      z.regs (rTmp1 F C) = Algorithm.numEdges S.adj ∧
      z.regs (rTmp2 F C) = S.terminals.length := by
  let tail : Code .standard (stepRegs F C) :=
    Code.seq (.op (.const (rTmp2 F C) 5)) <|
    Code.seq (.op (.bin .add (rTmp2 F C) (rSt F C) (rTmp2 F C))) <|
    Code.seq (.op (.load (rTmp2 F C) (rTmp2 F C))) <| rest
  obtain ⟨z6, hz6Wrap, hz6Mem, hz6Cal, hz6M⟩ := exec_topMatchLoadM_seq F C tail hS hfit hrSt
  have hse := hS.state_end_le
  have hf5 : Fits w 5 := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfa5 : Fits w (st + 5) := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  let z7 := z6.set (rTmp2 F C) 5
  let z8 := z7.set (rTmp2 F C) (z7.regs (rSt F C) + z7.regs (rTmp2 F C))
  let z9 := z8.set (rTmp2 F C) (z8.mem (z8.regs (rTmp2 F C)))
  have hz7St : z7.regs (rSt F C) = st :=
    (set_regs_cal _ _ (by dsimp only; omega) _ _ (by dsimp only; omega)).trans
      ((hz6Cal _ (by dsimp only; omega)).trans hrSt)
  have hz8T2 : z8.regs (rTmp2 F C) = st + 5 := by
    dsimp only [z8]; rw [set_regs_self, hz7St]; exact congrArg (st + ·) (set_regs_self _ _ _)
  have hz9Cal : ∀ r : Fin (stepRegs F C), r.1 < 16 → z9.regs r = x.regs r := fun r hr => by
    dsimp only [z9, z8, z7]
    repeat rw [set_regs_cal _ _ (by dsimp only; omega) _ _ hr]
    exact hz6Cal r hr
  refine ⟨z9, fun y T hR => (hz6Wrap y (T + 3) (((ExecWithin.const hf5).seq
      ((ExecWithin.bin (f := .add) (by
        dsimp only [BinOp.eval]; rw [hz7St, show z7.regs (rTmp2 F C) = 5 from set_regs_self _ _ _]
        exact hfa5)).seq
      (ExecWithin.load.seq hR))).mono (by omega))).mono (by omega),
    hz6Mem, (hz9Cal _ (by dsimp only; omega)).trans hrSt,
    (hz9Cal _ (by dsimp only; omega)).trans hrFr,
    (hz9Cal _ (by dsimp only; omega)).trans hrZero,
    (hz9Cal _ (by dsimp only; omega)).trans hrOne, ?_, ?_⟩
  · dsimp only [z9, z8, z7]
    rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
      set_regs_ne (by dsimp only; omega), hz6M]
  · dsimp only [z9]; rw [set_regs_self, hz8T2]
    dsimp only [z8, z7, Data.set_mem]; rw [hz6Mem]; exact hS.header.k_eq

/-- Helper: loads header word `x.mem (st + c)` into `matchBank F C dst` via `rTmp1` before
continuation `rest`, preserving memory, caller registers `< 16`, and all other `matchBank` slots. -/
private theorem exec_loadHdrToMatchBank_seq (F : FlowOracle) (C : StepCallees)
    {w st c v : ℕ} {x : Data (stepRegs F C)} (dst : Fin (Matching.matchRoutineRegs F))
    (rest : Code .standard (stepRegs F C))
    (hrSt : x.regs (rSt F C) = st) (hfitC : Fits w c) (hfitSt : Fits w (st + c))
    (hmem : x.mem (st + c) = v) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.const (rTmp1 F C) c)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb dst) (rTmp1 F C))) <| rest) x y (T + 3)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      (∀ i : Fin (Matching.matchRoutineRegs F), i ≠ dst → z.regs (mb i) = x.regs (mb i)) ∧
      z.regs (mb dst) = v := by
  intro mb
  have hmb : ∀ (i : Fin (Matching.matchRoutineRegs F)), 16 ≤ (mb i).1 := fun i => by
    simp only [mb, matchBank]; omega
  let d1 := x.set (rTmp1 F C) c
  let d2 := d1.set (rTmp1 F C) (d1.regs (rSt F C) + d1.regs (rTmp1 F C))
  let d3 := d2.set (mb dst) (d2.mem (d2.regs (rTmp1 F C)))
  have hst1 : d1.regs (rSt F C) = st :=
    (set_regs_cal _ _ (by dsimp only; omega) _ _ (by dsimp only; omega)).trans hrSt
  have hd2T : d2.regs (rTmp1 F C) = st + c := by
    dsimp only [d2]; rw [set_regs_self, hst1]; exact congrArg (st + ·) (set_regs_self _ _ _)
  refine ⟨d3, fun y T hR => ((ExecWithin.const hfitC).seq ((ExecWithin.bin (f := .add) (by
      dsimp only [BinOp.eval]; rw [hst1, set_regs_self]; exact hfitSt)).seq
    (ExecWithin.load.seq hR))).mono (by omega), rfl, fun r hr => ?_, fun i hi => ?_, ?_⟩
  · exact (set_regs_cal _ _ (hmb dst) _ _ hr).trans
      ((set_regs_cal _ _ (by dsimp only; omega) _ _ hr).trans
        (set_regs_cal _ _ (by dsimp only; omega) _ _ hr))
  · dsimp only [d3, d2, d1]
    rw [set_regs_ne (fun h => hi (matchBank_inj F C (Fin.ext h.symm))),
      set_regs_ne (by simp only [matchBank]; omega),
      set_regs_ne (by simp only [matchBank]; omega)]
  · dsimp only [d3]; rw [set_regs_self, hd2T]; exact hmem

/-- Helper: first 7 instructions of `exec_stageTopMatchArgs_seq`, staging `(mrN, mrOff, mrEdge)` in
`matchBank F C`. -/
private theorem exec_stageTopMatchHdr_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr1 S) (hfit : Fits w fr1)
    (hrSt : x.regs (rSt F C) = st) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 11)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrOff F)) (rTmp1 F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 12)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <| rest) x y (T + 7)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      z.regs (mb (mrN F)) = S.adj.length ∧ z.regs (mb (mrOff F)) = offBase st S.adj.length ∧
      z.regs (mb (mrEdge F)) = edgeBase st S.adj.length := by
  intro mb
  have hse := hS.state_end_le
  have hfitSt : ∀ c ≤ 12, Fits w (st + c) := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfitC : ∀ c ≤ 12, Fits w c := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hN : x.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq
  let d1 := x.set (mb (mrN F)) (x.mem (x.regs (rSt F C)))
  have hd1Cal : ∀ r : Fin (stepRegs F C), r.1 < 16 → d1.regs r = x.regs r :=
    fun r hr => set_regs_cal _ _ (by simp only [mb, matchBank]; omega) _ _ hr
  let restEdge : Code .standard (stepRegs F C) :=
    Code.seq (.op (.const (rTmp1 F C) 12)) <|
    Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
    Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <| rest
  obtain ⟨d4, hd4Wrap, hd4Mem, hd4Cal, hd4Mb, hd4Off⟩ := exec_loadHdrToMatchBank_seq F C (mrOff F)
    restEdge ((hd1Cal _ (by dsimp only; omega)).trans hrSt)
    (hfitC 11 (by decide)) (hfitSt 11 (by decide)) hS.header.off_ptr_eq
  obtain ⟨d7, hd7Wrap, hd7Mem, hd7Cal, hd7Mb, hd7Edge⟩ := exec_loadHdrToMatchBank_seq F C (mrEdge F)
    rest ((hd4Cal _ (by dsimp only; omega)).trans ((hd1Cal _ (by dsimp only; omega)).trans hrSt))
    (hfitC 12 (by decide)) (hfitSt 12 (by decide)) (hd4Mem ▸ hS.header.edge_ptr_eq)
  have hne : ∀ a b : Fin (Matching.matchRoutineRegs F), a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h heq => h (congrArg Fin.val heq)
  exact ⟨d7, fun y T hR => (ExecWithin.load.seq (hd4Wrap y (T + 3) (hd7Wrap y T hR))).mono
      (by omega), hd7Mem.trans hd4Mem,
    fun r hr => (hd7Cal r hr).trans ((hd4Cal r hr).trans (hd1Cal r hr)),
    by rw [hd7Mb _ (hne _ _ (by dsimp only; omega)), hd4Mb _ (hne _ _ (by dsimp only; omega)),
      set_regs_self, hrSt]; exact hN,
    by rw [hd7Mb _ (hne _ _ (by dsimp only; omega)), hd4Off], hd7Edge⟩

/-- Helper: first 9 instructions of `exec_stageTopMatchArgs_seq`, staging `(mrN, mrOff, mrEdge,
mrPsPtr, mrPsLen)` in `matchBank F C`. -/
private theorem exec_stageTopMatchArgs1_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 ntBase ntLen : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr1 S) (hfit : Fits w fr1)
    (hrSt : x.regs (rSt F C) = st) (hrA1 : x.regs (rArg1 F C) = ntBase)
    (hrA2 : x.regs (rArg2 F C) = ntLen) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 11)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrOff F)) (rTmp1 F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 12)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <|
           Code.seq (.op (.copy (mb (mrPsPtr F)) (rArg1 F C))) <|
           Code.seq (.op (.copy (mb (mrPsLen F)) (rArg2 F C))) <| rest) x y (T + 9)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      z.regs (mb (mrN F)) = S.adj.length ∧ z.regs (mb (mrOff F)) = offBase st S.adj.length ∧
      z.regs (mb (mrEdge F)) = edgeBase st S.adj.length ∧ z.regs (mb (mrPsPtr F)) = ntBase ∧
      z.regs (mb (mrPsLen F)) = ntLen := by
  intro mb
  let restCopy : Code .standard (stepRegs F C) :=
    Code.seq (.op (.copy (mb (mrPsPtr F)) (rArg1 F C))) <|
    Code.seq (.op (.copy (mb (mrPsLen F)) (rArg2 F C))) <| rest
  obtain ⟨d7, hd7Wrap, hd7Mem, hd7Cal, hd7N, hd7Off, hd7Edge⟩ :=
    exec_stageTopMatchHdr_seq F C restCopy hS hfit hrSt
  let d8 := d7.set (mb (mrPsPtr F)) (d7.regs (rArg1 F C))
  let d9 := d8.set (mb (mrPsLen F)) (d8.regs (rArg2 F C))
  have hmb : ∀ (i : Fin (Matching.matchRoutineRegs F)), 16 ≤ (mb i).1 := fun i => by
    simp only [mb, matchBank]; omega
  refine ⟨d9, fun y T hR => (hd7Wrap y (1 + (1 + T))
      (ExecWithin.copy.seq (ExecWithin.copy.seq hR))).mono (by omega), hd7Mem,
    fun r hr => (set_regs_cal _ _ (hmb _) _ _ hr).trans
      ((set_regs_cal _ _ (hmb _) _ _ hr).trans (hd7Cal r hr)),
    by dsimp only [d9, d8]
       rw [set_regs_ne (by simp only [mb, matchBank]; omega),
         set_regs_ne (by simp only [mb, matchBank]; omega), hd7N],
    by dsimp only [d9, d8]
       rw [set_regs_ne (by simp only [mb, matchBank]; omega),
         set_regs_ne (by simp only [mb, matchBank]; omega), hd7Off],
    by dsimp only [d9, d8]
       rw [set_regs_ne (by simp only [mb, matchBank]; omega),
         set_regs_ne (by simp only [mb, matchBank]; omega), hd7Edge],
    by dsimp only [d9, d8]
       rw [set_regs_ne (by simp only [mb, matchBank]; omega), set_regs_self]
       exact (hd7Cal _ (by dsimp only; omega)).trans hrA1,
    by dsimp only [d9]; rw [set_regs_self]
       exact (set_regs_cal _ _ (hmb _) _ _ (by dsimp only; omega)).trans
         ((hd7Cal _ (by dsimp only; omega)).trans hrA2)⟩

/-- Helper: final 7 instructions of `exec_stageTopMatchArgs_seq`, staging `(mrTsPtr, mrTsLen, mrFr)`
in `matchBank F C` while preserving all earlier `matchBank` slots and caller registers `< 16`. -/
private theorem exec_stageTopMatchArgs2_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 : ℕ} {S : Algorithm.GLWState} {d9 : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState d9.mem st ℓ capE fr1 S) (hfit : Fits w fr1)
    (hrSt : d9.regs (rSt F C) = st) (hrFr : d9.regs (rFr F C) = fr1) :
    let mb := matchBank F C
    ∃ d16 : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest d16 y T →
        ExecWithin w
          (Code.seq (.op (.const (rTmp1 F C) 6)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrTsPtr F)) (rTmp1 F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 5)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrTsLen F)) (rTmp1 F C))) <|
           Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest) d9 y (T + 7)) ∧
      d16.mem = d9.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → d16.regs r = d9.regs r) ∧
      (∀ i : Fin (Matching.matchRoutineRegs F),
        i ≠ mrTsPtr F → i ≠ mrTsLen F → i ≠ mrFr F → d16.regs (mb i) = d9.regs (mb i)) ∧
      d16.regs (mb (mrTsPtr F)) = termBase st S.adj.length ∧
      d16.regs (mb (mrTsLen F)) = S.terminals.length ∧ d16.regs (mb (mrFr F)) = fr1 := by
  intro mb
  have hse := hS.state_end_le
  have hfitSt : ∀ c ≤ 12, Fits w (st + c) := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfitC : ∀ c ≤ 12, Fits w c := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hmb : ∀ (i : Fin (Matching.matchRoutineRegs F)), 16 ≤ (mb i).1 := fun i => by
    simp only [mb, matchBank]; omega
  let restFr : Code .standard (stepRegs F C) :=
    Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest
  let restTsLen : Code .standard (stepRegs F C) :=
    Code.seq (.op (.const (rTmp1 F C) 5)) <|
    Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
    Code.seq (.op (.load (mb (mrTsLen F)) (rTmp1 F C))) <| restFr
  obtain ⟨d12, hd12Wrap, hd12Mem, hd12Cal, hd12Mb, hd12TsP⟩ := exec_loadHdrToMatchBank_seq F C
    (mrTsPtr F) restTsLen hrSt (hfitC 6 (by decide)) (hfitSt 6 (by decide)) hS.header.term_ptr_eq
  obtain ⟨d15, hd15Wrap, hd15Mem, hd15Cal, hd15Mb, hd15TsL⟩ := exec_loadHdrToMatchBank_seq F C
    (mrTsLen F) restFr ((hd12Cal _ (by dsimp only; omega)).trans hrSt)
    (hfitC 5 (by decide)) (hfitSt 5 (by decide)) (hd12Mem ▸ hS.header.k_eq)
  let d16 := d15.set (mb (mrFr F)) (d15.regs (rFr F C))
  have hne : ∀ a b : Fin (Matching.matchRoutineRegs F), a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h heq => h (congrArg Fin.val heq)
  refine ⟨d16, fun y T hR => (hd12Wrap y (1 + T + 3) (hd15Wrap y (1 + T)
      (ExecWithin.copy.seq hR))).mono (by omega),
    hd15Mem.trans hd12Mem,
    fun r hr => (set_regs_cal _ _ (hmb _) _ _ hr).trans ((hd15Cal r hr).trans (hd12Cal r hr)),
    fun i h1 h2 h3 => by
      dsimp only [d16]
      rw [set_regs_ne (fun h => h3 (matchBank_inj F C (Fin.ext h.symm))), hd15Mb i h2, hd12Mb i h1],
    by dsimp only [d16]
       rw [set_regs_ne (by simp only [mb, matchBank]; omega),
         hd15Mb _ (hne _ _ (by dsimp only; omega)), hd12TsP],
    by dsimp only [d16]; rw [set_regs_ne (by simp only [mb, matchBank]; omega), hd15TsL],
    by dsimp only [d16]; rw [set_regs_self]
       exact (hd15Cal _ (by dsimp only; omega)).trans
         ((hd12Cal _ (by dsimp only; omega)).trans hrFr)⟩

/-- Helper: execute the 16-instruction matching-bank argument setup inside `runTopMatchingCode`
before continuation `rest`. -/
private theorem exec_stageTopMatchArgs_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 ntBase ntLen : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr1 S) (hfit : Fits w fr1)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr1)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1)
    (hrA1 : x.regs (rArg1 F C) = ntBase) (hrA2 : x.regs (rArg2 F C) = ntLen) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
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
           Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest) x y (T + 16)) ∧
      z.mem = x.mem ∧ z.regs (rSt F C) = st ∧ z.regs (rZero F C) = 0 ∧ z.regs (rOne F C) = 1 ∧
      z.regs (mb (mrN F)) = S.adj.length ∧ z.regs (mb (mrOff F)) = offBase st S.adj.length ∧
      z.regs (mb (mrEdge F)) = edgeBase st S.adj.length ∧ z.regs (mb (mrPsPtr F)) = ntBase ∧
      z.regs (mb (mrPsLen F)) = ntLen ∧ z.regs (mb (mrTsPtr F)) = termBase st S.adj.length ∧
      z.regs (mb (mrTsLen F)) = S.terminals.length ∧ z.regs (mb (mrFr F)) = fr1 := by
  intro mb
  let tail : Code .standard (stepRegs F C) :=
    Code.seq (.op (.const (rTmp1 F C) 6)) <|
    Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
    Code.seq (.op (.load (mb (mrTsPtr F)) (rTmp1 F C))) <|
    Code.seq (.op (.const (rTmp1 F C) 5)) <|
    Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
    Code.seq (.op (.load (mb (mrTsLen F)) (rTmp1 F C))) <|
    Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest
  obtain ⟨d9, hd9Wrap, hd9Mem, hd9Cal, hd9N, hd9Off, hd9Edge, hd9PsP, hd9PsL⟩ :=
    exec_stageTopMatchArgs1_seq F C tail hS hfit hrSt hrA1 hrA2
  obtain ⟨d16, hd16Wrap, hd16Mem, hd16Cal, hmbKeep, hd16TsP, hd16TsL, hd16Fr⟩ :=
    exec_stageTopMatchArgs2_seq F C rest (hd9Mem ▸ hS) hfit
      ((hd9Cal _ (by dsimp only; omega)).trans hrSt) ((hd9Cal _ (by dsimp only; omega)).trans hrFr)
  have hmrNe : ∀ (a b : Fin (Matching.matchRoutineRegs F)), a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h heq => h (congrArg Fin.val heq)
  exact ⟨d16, fun y T hR => (hd9Wrap y (T + 7) (hd16Wrap y T hR)).mono (by omega),
    hd16Mem.trans hd9Mem,
    ((hd16Cal _ (by dsimp only; omega)).trans (hd9Cal _ (by dsimp only; omega))).trans hrSt,
    ((hd16Cal _ (by dsimp only; omega)).trans (hd9Cal _ (by dsimp only; omega))).trans hrZero,
    ((hd16Cal _ (by dsimp only; omega)).trans (hd9Cal _ (by dsimp only; omega))).trans hrOne,
    (hmbKeep _ (hmrNe _ _ (by dsimp only; omega))
      (hmrNe _ _ (by dsimp only; omega)) (hmrNe _ _ (by dsimp only; omega))).trans hd9N,
    (hmbKeep _ (hmrNe _ _ (by dsimp only; omega))
      (hmrNe _ _ (by dsimp only; omega)) (hmrNe _ _ (by dsimp only; omega))).trans hd9Off,
    (hmbKeep _ (hmrNe _ _ (by dsimp only; omega))
      (hmrNe _ _ (by dsimp only; omega)) (hmrNe _ _ (by dsimp only; omega))).trans hd9Edge,
    (hmbKeep _ (hmrNe _ _ (by dsimp only; omega))
      (hmrNe _ _ (by dsimp only; omega)) (hmrNe _ _ (by dsimp only; omega))).trans hd9PsP,
    (hmbKeep _ (hmrNe _ _ (by dsimp only; omega))
      (hmrNe _ _ (by dsimp only; omega)) (hmrNe _ _ (by dsimp only; omega))).trans hd9PsL,
    hd16TsP, hd16TsL, hd16Fr⟩

/-- Helper: copies `(rNtBase, rNtLen, rFr)` out of `smallBank` after `BuildIndexArrays`. -/
private theorem exec_copyNontermsOut_seq (F : FlowOracle) (C : StepCallees)
    {w st fr frMid : ℕ} {S : Algorithm.GLWState} {a3 : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (ha3St : a3.regs (rSt F C) = st) (ha3Zero : a3.regs (rZero F C) = 0)
    (ha3One : a3.regs (rOne F C) = 1)
    (ha3FrSb : a3.regs (smallBank F C (by decide : 16 ≤ 23) SafeEdge.BuildIndexArrays.rFr) = frMid)
    (ha3NtB : a3.regs (smallBank F C (by decide : 16 ≤ 23) SafeEdge.BuildIndexArrays.rNtBase) =
      fr + 2 * S.adj.length)
    (ha3NtL : a3.regs (smallBank F C (by decide : 16 ≤ 23) SafeEdge.BuildIndexArrays.rNtLen) =
      S.nonterminals.length) :
    let sb := smallBank F C (by decide : 16 ≤ 23)
    ∃ b3, (∀ y T, ExecWithin w rest b3 y T →
      ExecWithin w
        (Code.seq (.op (.copy (rArg1 F C) (sb SafeEdge.BuildIndexArrays.rNtBase))) <|
         Code.seq (.op (.copy (rArg2 F C) (sb SafeEdge.BuildIndexArrays.rNtLen))) <|
         Code.seq (.op (.copy (rFr F C) (sb SafeEdge.BuildIndexArrays.rFr))) <| rest)
        a3 y (T + 3)) ∧
      b3.mem = a3.mem ∧
      b3.regs (rSt F C) = st ∧ b3.regs (rFr F C) = frMid ∧
      b3.regs (rZero F C) = 0 ∧ b3.regs (rOne F C) = 1 ∧
      b3.regs (rArg1 F C) = fr + 2 * S.adj.length ∧
      b3.regs (rArg2 F C) = S.nonterminals.length := by
  intro sb
  let b1 := a3.set (rArg1 F C) (a3.regs (sb SafeEdge.BuildIndexArrays.rNtBase))
  let b2 := b1.set (rArg2 F C) (b1.regs (sb SafeEdge.BuildIndexArrays.rNtLen))
  let b3 := b2.set (rFr F C) (b2.regs (sb SafeEdge.BuildIndexArrays.rFr))
  have hkeep : ∀ r : Fin (stepRegs F C), r = rSt F C ∨ r = rZero F C ∨ r = rOne F C →
      b3.regs r = a3.regs r := fun r hr => by
    dsimp only [b3, b2, b1]
    rcases hr with rfl | rfl | rfl <;>
      rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
        set_regs_ne (by dsimp only; omega)]
  refine ⟨b3, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq hR))).mono (by omega), rfl,
    (hkeep _ (Or.inl rfl)).trans ha3St,
    by dsimp only [b3, b2, b1]
       rw [set_regs_self, set_regs_ne (by simp only [sb, smallBank]; omega),
         set_regs_ne (by simp only [sb, smallBank]; omega), ha3FrSb],
    (hkeep _ (Or.inr (Or.inl rfl))).trans ha3Zero,
    (hkeep _ (Or.inr (Or.inr rfl))).trans ha3One,
    by dsimp only [b3, b2, b1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
         set_regs_self, ha3NtB],
    by dsimp only [b3, b2, b1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [sb, smallBank]; omega), ha3NtL]⟩

/-- Helper: execute the `BuildIndexArrays` prefix of `runTopMatchingCode` before `rest`. -/
private theorem exec_buildNonterms_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1)
    (hfitIdx : Fits w (fr + 2 * S.adj.length + S.nonterminals.length)) :
    let sb := smallBank F C (by decide : 16 ≤ 23)
    ∃ b3, (∀ y T, ExecWithin w rest b3 y T →
      ExecWithin w
        (Code.seq (.op (.copy (sb SafeEdge.BuildIndexArrays.rSt) (rSt F C))) <|
         Code.seq (.op (.copy (sb SafeEdge.BuildIndexArrays.rFr) (rFr F C))) <|
         Code.seq (SafeEdge.BuildIndexArrays.program.rename sb) <|
         Code.seq (.op (.copy (rArg1 F C) (sb SafeEdge.BuildIndexArrays.rNtBase))) <|
         Code.seq (.op (.copy (rArg2 F C) (sb SafeEdge.BuildIndexArrays.rNtLen))) <|
         Code.seq (.op (.copy (rFr F C) (sb SafeEdge.BuildIndexArrays.rFr))) <| rest)
        x y (14 * S.alive.length + 7 * S.terminals.length + 34 + T)) ∧
      let frMid := fr + 2 * S.adj.length + S.nonterminals.length
      HoldsState b3.mem st ℓ capE frMid S ∧
      Block.HoldsList (fr + 2 * S.adj.length) S.nonterminals b3.mem ∧
      (∀ q, frMid ≤ q → b3.mem q = 0) ∧
      b3.regs (rSt F C) = st ∧ b3.regs (rFr F C) = frMid ∧
      b3.regs (rZero F C) = 0 ∧ b3.regs (rOne F C) = 1 ∧
      b3.regs (rArg1 F C) = fr + 2 * S.adj.length ∧
      b3.regs (rArg2 F C) = S.nonterminals.length := by
  intro sb
  let a1 := x.set (sb SafeEdge.BuildIndexArrays.rSt) (x.regs (rSt F C))
  let a2 := a1.set (sb SafeEdge.BuildIndexArrays.rFr) (a1.regs (rFr F C))
  have ha2St : a2.regs (sb SafeEdge.BuildIndexArrays.rSt) = st := by
    dsimp only [a2, a1]
    rw [set_regs_ne (by
      simp only [sb, smallBank, SafeEdge.BuildIndexArrays.rSt, SafeEdge.BuildIndexArrays.rFr]
      omega), set_regs_self, hrSt]
  have ha2Fr : a2.regs (sb SafeEdge.BuildIndexArrays.rFr) = fr := by
    dsimp only [a2, a1]
    rw [set_regs_self, set_regs_ne (by
      simp only [sb, smallBank, SafeEdge.BuildIndexArrays.rSt]
      omega), hrFr]
  obtain ⟨a3, ha3Exec, hIdxP, ha3Frame⟩ :=
    ExecWithin.rename_post (smallBank_inj F C (by decide : 16 ≤ 23))
      (SafeEdge.BuildIndexArrays.exec (a2.comap sb) hwf
        (by rw [Data.comap_mem, Data.comap_regs, ha2Fr]; exact hS) ha2St
        (by rw [Data.comap_regs, ha2Fr]; exact hfitIdx))
  set frMid := fr + 2 * S.adj.length + S.nonterminals.length
  have ha3FrSb : a3.regs (sb SafeEdge.BuildIndexArrays.rFr) = frMid := by
    have := hIdxP.fr_eq; rw [Data.comap_regs, Data.comap_regs, ha2Fr] at this; exact this
  have ha3NtB : a3.regs (sb SafeEdge.BuildIndexArrays.rNtBase) = fr + 2 * S.adj.length := by
    have := hIdxP.nt_base_eq; rw [Data.comap_regs, Data.comap_regs, ha2Fr] at this; exact this
  have ha3HoldNt : Block.HoldsList (fr + 2 * S.adj.length) S.nonterminals a3.mem := by
    have := hIdxP.nonterms; rw [Data.comap_mem, Data.comap_regs, ha3NtB] at this; exact this
  have ha3Zero : ∀ q, frMid ≤ q → a3.mem q = 0 := fun q hq =>
    hIdxP.zero_above q (by rw [Data.comap_regs, ha3FrSb]; exact hq)
  have hS3 : HoldsState a3.mem st ℓ capE frMid S :=
    hS.frame_above_fr hwf (by dsimp only [frMid]; omega)
      (fun q hq => hIdxP.frame.eq_of_lt (by rw [Data.comap_regs, ha2Fr]; exact hq)) ha3Zero
  have ha3Cal : ∀ r : Fin (stepRegs F C), r.1 < 18 → a3.regs r = x.regs r := fun r hr => by
    rw [ha3Frame r fun j => smallBank_ne_caller F C _ j hr]
    dsimp only [a2, a1]
    rw [set_regs_ne (by simp only [sb, smallBank]; omega),
      set_regs_ne (by simp only [sb, smallBank]; omega)]
  obtain ⟨b3, hb3Wrap, hb3Mem, hb3St, hb3Fr, hb3Zero, hb3One, hb3A1, hb3A2⟩ :=
    exec_copyNontermsOut_seq F C rest ((ha3Cal _ (by dsimp only; omega)).trans hrSt)
      ((ha3Cal _ (by dsimp only; omega)).trans hrZero)
      ((ha3Cal _ (by dsimp only; omega)).trans hrOne) ha3FrSb ha3NtB hIdxP.nt_len_eq
  exact ⟨b3, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ha3Exec.seq (hb3Wrap y T hR)))).mono (by omega),
    hb3Mem ▸ hS3, hb3Mem ▸ ha3HoldNt, hb3Mem ▸ ha3Zero,
    hb3St, hb3Fr, hb3Zero, hb3One, hb3A1, hb3A2⟩

/-- Helper: real-arithmetic time bound for `exec_matchTail`. -/
private theorem topMatch_time_le (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {Tmatch : ℕ} (hwf : StateWellFormed S) (hinv : GLWInv I S)
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hnt_m : S.nonterminals.length ≤ I.m) (hts_m : S.terminals.length ≤ I.m)
    (henc_lin : (matchingFlowInstance S.adj S.nonterminals S.terminals).encode.length + 1 ≤
      28 * (I.n + I.m + 1))
    (hTmatch : (Tmatch : ℝ) ≤
        ((21 * S.adj.length + 87 * S.nonterminals.length +
          90 * Matching.psDegSum S.adj S.nonterminals + 85 * S.terminals.length + 275 : ℕ) : ℝ) +
        (flowCallConst F : ℝ) *
          (timeBound F.K F.ε (matchingFlowInstance S.adj S.nonterminals S.terminals) +
            ((matchingFlowInstance S.adj S.nonterminals S.terminals).encode.length : ℝ) + 1)) :
    ((14 * S.alive.length + 7 * S.terminals.length + 34 + (Tmatch + 3 + 16) + 11 : ℕ) : ℝ) ≤
      (29 * flowCallConst F + 350 : ℕ) *
        (([matchingFlowInstance S.adj S.nonterminals S.terminals].map (timeBound F.K F.ε)).sum +
          ((I.n : ℝ) + I.m + 1)) := by
  have hdeg : Matching.psDegSum S.adj S.nonterminals ≤ I.m :=
    (Matching.psDegSum_nonterminals_le hwf).trans hedges
  have hal_n : S.alive.length ≤ I.n := hinv.adj_len ▸ hwf.alive_length_le
  have htb_nn : (0 : ℝ) ≤ timeBound F.K F.ε
      (matchingFlowInstance S.adj S.nonterminals S.terminals) := timeBound_nonneg F _
  have hT_nat : 14 * S.alive.length + 7 * S.terminals.length + 34 + 3 + 16 + 11 +
      (21 * S.adj.length + 87 * S.nonterminals.length +
        90 * Matching.psDegSum S.adj S.nonterminals + 85 * S.terminals.length + 275) ≤
      350 * (I.n + I.m + 1) := by
    have := hinv.adj_len; have := hwf.terminals_length_le; omega
  have hT_nat_r : ((14 * S.alive.length + 7 * S.terminals.length + 34 + 3 + 16 + 11 +
      (21 * S.adj.length + 87 * S.nonterminals.length +
        90 * Matching.psDegSum S.adj S.nonterminals + 85 * S.terminals.length + 275) : ℕ) : ℝ) ≤
      (350 : ℝ) * ((I.n : ℝ) + I.m + 1) := by exact_mod_cast hT_nat
  have henc_r : (((matchingFlowInstance S.adj S.nonterminals S.terminals).encode.length +
      1 : ℕ) : ℝ) ≤ (28 : ℝ) * ((I.n : ℝ) + I.m + 1) := by exact_mod_cast henc_lin
  have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hnm_nn : (0 : ℝ) ≤ (I.n : ℝ) + I.m + 1 := by positivity
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast at hTmatch hT_nat_r henc_r ⊢
  nlinarith only [hTmatch, hT_nat_r, henc_r, htb_nn, hfc_nn, hnm_nn]

/-- Helper: copies `(mrFr, mrFound, mrOutPtr)` out of `matchBank F C` into `(rFr, rFound, rMPtr)`
while preserving `(rSt, rZero, rOne)` and memory. -/
private theorem exec_copyMatchOutputs (F : FlowOracle) (C : StepCallees)
    {w st : ℕ} {c2 : Data (stepRegs F C)}
    (hc2St : c2.regs (rSt F C) = st) (hc2Zero : c2.regs (rZero F C) = 0)
    (hc2One : c2.regs (rOne F C) = 1) :
    let mb := matchBank F C
    ∃ y, ExecWithin (B := .standard) w
        (Code.seq (.op (.copy (rFr F C) (mb (mrFr F)))) <|
         Code.seq (.op (.copy (rFound F C) (mb (mrFound F)))) <|
         .op (.copy (rMPtr F C) (mb (mrOutPtr F)))) c2 y 3 ∧
      y.mem = c2.mem ∧ y.regs (rSt F C) = st ∧
      y.regs (rFr F C) = c2.regs (mb (mrFr F)) ∧
      y.regs (rZero F C) = 0 ∧ y.regs (rOne F C) = 1 ∧
      y.regs (rFound F C) = c2.regs (mb (mrFound F)) ∧
      y.regs (rMPtr F C) = c2.regs (mb (mrOutPtr F)) := by
  intro mb
  let y1 := c2.set (rFr F C) (c2.regs (mb (mrFr F)))
  let y2 := y1.set (rFound F C) (y1.regs (mb (mrFound F)))
  let y := y2.set (rMPtr F C) (y2.regs (mb (mrOutPtr F)))
  have hkeep : ∀ r : Fin (stepRegs F C), r = rSt F C ∨ r = rZero F C ∨ r = rOne F C →
      y.regs r = c2.regs r := fun r hr => by
    dsimp only [y, y2, y1]
    rcases hr with rfl | rfl | rfl <;>
      rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
        set_regs_ne (by dsimp only; omega)]
  exact ⟨y, ExecWithin.copy.seq (ExecWithin.copy.seq ExecWithin.copy), rfl,
    (hkeep _ (Or.inl rfl)).trans hc2St,
    by dsimp only [y, y2, y1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), set_regs_self],
    (hkeep _ (Or.inr (Or.inl rfl))).trans hc2Zero,
    (hkeep _ (Or.inr (Or.inr rfl))).trans hc2One,
    by dsimp only [y, y2, y1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [mb, matchBank]; omega)],
    by dsimp only [y, y2, y1]
       rw [set_regs_self, set_regs_ne (by simp only [mb, matchBank]; omega),
         set_regs_ne (by simp only [mb, matchBank]; omega)]⟩

/-- Helper: bounds needed to invoke `Matching.matchingRoutineCSR_spec` inside `exec_matchTail`. -/
private theorem exec_matchTail_prep (F : FlowOracle) {I : WeightedInstance}
    {st ℓ fr frMid L : ℕ} {S : Algorithm.GLWState} {mem : ℕ → ℕ}
    (hwf : StateWellFormed S) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hnt_m : S.nonterminals.length ≤ I.m) (hts_m : S.terminals.length ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hS3 : HoldsState mem st ℓ I.m frMid S)
    (hfrMid_def : frMid = fr + 2 * S.adj.length + S.nonterminals.length) :
    2 * S.adj.length + S.nonterminals.length ≤ (L + 1) ^ (F.c * 7) ∧
      (offBase st S.adj.length + S.adj.length + 1 ≤ frMid ∧
       edgeBase st S.adj.length + edgeCount S.adj ≤ frMid ∧
       (fr + 2 * S.adj.length) + S.nonterminals.length ≤ frMid ∧
       termBase st S.adj.length + S.terminals.length ≤ frMid) ∧
      (matchingFlowInstance S.adj S.nonterminals S.terminals).bitLength ≤ 48 * L ^ 2 ∧
      (matchingFlowInstance S.adj S.nonterminals S.terminals).encode.length + 1 ≤
        28 * (I.n + I.m + 1) ∧
      Matching.matchingFrontierDelta F S.adj S.nonterminals S.terminals ≤
        2 * (L + 1) ^ (F.c * 7) := by
  have hL3 : 3 ≤ L := by omega
  have hfc : 1 ≤ F.c := F.c_pos
  have h3n_le : 2 * S.adj.length + S.nonterminals.length ≤ (L + 1) ^ (F.c * 7) := by
    have := Matching.nonterminals_length_le hwf; have := hinv.adj_len
    have : 4 * (L + 1) ≤ (L + 1) ^ 2 := by nlinarith only [hL3]
    have : (L + 1) ^ 2 ≤ (L + 1) ^ (F.c * 7) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨hbl_sq, _, henc_lin⟩ := matchingEncode_size_le_sq (I := I) (le_of_eq hinv.adj_len) hedges
    (Matching.nonterminals_nodup hwf) (Matching.nonterminals_lt hwf) hwf.terminals_lt
    hnt_m hts_m hL_ge
  have hdelta := matchingFrontierDelta_le_pow F (I := I) (le_of_eq hinv.adj_len) hedges
    (Matching.nonterminals_nodup hwf) (Matching.nonterminals_lt hwf) hwf.terminals_lt
    hnt_m hts_m hL_ge
  have hbelow : offBase st S.adj.length + S.adj.length + 1 ≤ frMid ∧
      edgeBase st S.adj.length + edgeCount S.adj ≤ frMid ∧
      (fr + 2 * S.adj.length) + S.nonterminals.length ≤ frMid ∧
      termBase st S.adj.length + S.terminals.length ≤ frMid := by
    have hse3 := hS3.state_end_le; have hcapE := hS3.edges_le_cap; have hTLen :=
      hwf.terminals_length_le
    have hec : edgeCount S.adj = Algorithm.numEdges S.adj := rfl
    dsimp only [offBase, edgeBase, termBase, stateEnd] at hse3 ⊢; omega
  exact ⟨h3n_le, hbelow, hbl_sq, henc_lin, hdelta⟩

/-- Helper: execute `matchingRoutineCSR F` in `matchBank` and copy `(mrFr, mrFound, mrOutPtr)` back
to caller registers. -/
private theorem exec_matchTail (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr frMid L : ℕ} {S : Algorithm.GLWState}
    {c1 : Data (stepRegs F C)}
    (hval : I.IsValid) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hnt_m : S.nonterminals.length ≤ I.m) (hts_m : S.terminals.length ≤ I.m)
    (hts_k : S.terminals.length ≤ I.terminals.length)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hS3 : HoldsState c1.mem st ℓ I.m frMid S)
    (hHoldNt : Block.HoldsList (fr + 2 * S.adj.length) S.nonterminals c1.mem)
    (hZero : ∀ q, frMid ≤ q → c1.mem q = 0)
    (hfrMid_def : frMid = fr + 2 * S.adj.length + S.nonterminals.length)
    (hc1St : c1.regs (rSt F C) = st) (hc1Zero : c1.regs (rZero F C) = 0)
    (hc1One : c1.regs (rOne F C) = 1)
    (hMbRegs : c1.regs (matchBank F C (mrN F)) = S.adj.length ∧
      c1.regs (matchBank F C (mrOff F)) = offBase st S.adj.length ∧
      c1.regs (matchBank F C (mrEdge F)) = edgeBase st S.adj.length ∧
      c1.regs (matchBank F C (mrPsPtr F)) = fr + 2 * S.adj.length ∧
      c1.regs (matchBank F C (mrPsLen F)) = S.nonterminals.length ∧
      c1.regs (matchBank F C (mrTsPtr F)) = termBase st S.adj.length ∧
      c1.regs (matchBank F C (mrTsLen F)) = S.terminals.length ∧
      c1.regs (matchBank F C (mrFr F)) = frMid)
    (hwin : fr + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w) :
    let mb := matchBank F C
    ∃ y fr1 Tmatch,
      ExecWithin w
        (Code.seq ((Matching.matchingRoutineCSR F).rename mb) <|
         Code.seq (.op (.copy (rFr F C) (mb (mrFr F)))) <|
         Code.seq (.op (.copy (rFound F C) (mb (mrFound F)))) <|
         .op (.copy (rMPtr F C) (mb (mrOutPtr F)))) c1 y (Tmatch + 3) ∧
      TopMatchPost F C I st ℓ fr L S y fr1
        (14 * S.alive.length + 7 * S.terminals.length + 34 + (Tmatch + 3 + 16) + 11)
        [matchingFlowInstance S.adj S.nonterminals S.terminals] := by
  intro mb
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  have hL3 : 3 ≤ L := by omega
  obtain ⟨h3n_le, hbelow, hbl_sq, henc_lin, hdelta⟩ :=
    exec_matchTail_prep F hwf hinv hedges hnt_m hts_m hL_ge hS3 hfrMid_def
  obtain ⟨c2₀, Tmatch, hc2₀, hMP₀, hTmatch⟩ :=
    Matching.matchingRoutineCSR_spec F (x := c1.comap mb) hMbRegs hS3.csr hHoldNt hS3.terms
      (Matching.nonterminals_nodup hwf) (Matching.nonterminals_lt hwf) hwf.terminals_lt
      hwf.adj_lt hbelow hZero (by omega) (bitLength_lt_of_match_window hL3 hbl_sq hwin)
  obtain ⟨c2, hc2Exec, hMP, hc2Frame⟩ :=
    ExecWithin.rename_post (matchBank_inj F C) ⟨c2₀, hc2₀, hMP₀⟩
  have hmb_ne_cal : ∀ (r : Fin (stepRegs F C)), r.1 < 18 → c2.regs r = c1.regs r :=
    fun r hr => hc2Frame r fun j => matchBank_ne_caller F C j hr
  obtain ⟨y, hyCopy, hyMem, hySt, hyFr, hyZero, hyOne, hyF, hyMPtr⟩ :=
    exec_copyMatchOutputs F C ((hmb_ne_cal _ (by dsimp only; omega)).trans hc1St)
      ((hmb_ne_cal _ (by dsimp only; omega)).trans hc1Zero)
      ((hmb_ne_cal _ (by dsimp only; omega)).trans hc1One)
  set fr1 := c2.regs (mb (mrFr F))
  have hOrEq := hC.matchingOracle_eq S.adj S.nonterminals S.terminals
  have hSy : HoldsState y.mem st ℓ I.m fr1 S := hyMem ▸
    hS3.frame_above_fr hwf hMP.fr_ge (fun q hq => hMP.frame_below q hq)
      (fun q hq => hMP.zero_above q hq)
  have hMFS : MatchingFlowSize (matchingFlowInstance S.adj S.nonterminals S.terminals)
      I.n I.m I.terminals.length :=
    Matching.matchingFlowSize_of_hallCall hwf (le_of_eq hinv.adj_len) hedges hts_k hnt_m
      (fun t ht => ht) hwf.terminals_nodup hts_m
  refine ⟨y, fr1, Tmatch, (hc2Exec.seq hyCopy).mono (by omega),
    ⟨hSy, hySt, hyFr, hyZero, hyOne,
      by have := hMP.fr_ge; dsimp only [Data.comap, Function.comp_apply, fr1, mb] at this ⊢; omega,
      by have := hMP.fr_le; dsimp only [Data.comap, Function.comp_apply, fr1, mb] at this ⊢; omega,
      le_rfl, fun inst hinst => by simp only [List.mem_singleton] at hinst; rw [hinst]; exact hMFS,
      by rw [hyF, ← hOrEq]; exact hMP.found_eq, fun M hM => ?_,
      topMatch_time_le F hwf hinv hedges hnt_m hts_m henc_lin hTmatch⟩⟩
  rw [← hOrEq] at hM; obtain ⟨_, hEnd, hHM⟩ := hMP.holds_some M hM
  exact ⟨hyMem ▸ hyMPtr ▸ holdsPairs_of_holdsMatching hHM, hyMPtr ▸ hEnd⟩

/-- Helper: execute `runTopMatchingCode` when `S.terminals.length ≤ Algorithm.numEdges S.adj`. -/
private theorem exec_runTopMatching (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr L : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hk_le_m : S.terminals.length ≤ Algorithm.numEdges S.adj)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1)
    (hwin : fr + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w) :
    ∃ y fr1 T,
      ExecWithin w (runTopMatchingCode F C) x y T ∧
      TopMatchPost F C I st ℓ fr L S y fr1 (T + 11)
        [matchingFlowInstance S.adj S.nonterminals S.terminals] := by
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  have hnt_m : S.nonterminals.length ≤ I.m := (glwInv_nonterminals_le_edges hpos hinv).trans hedges
  have hts_m : S.terminals.length ≤ I.m := hk_le_m.trans hedges
  have hts_k : S.terminals.length ≤ I.terminals.length :=
    (hwf.terminals_nodup.subperm fun _ ht => hinv.terminals_sub_orig ht).length_le
  have hL3 : 3 ≤ L := by omega
  have hfc : 1 ≤ F.c := F.c_pos
  have h3n_le : 2 * S.adj.length + S.nonterminals.length ≤ (L + 1) ^ (F.c * 7) := by
    have := Matching.nonterminals_length_le hwf; have := hinv.adj_len
    have : 4 * (L + 1) ≤ (L + 1) ^ 2 := by nlinarith only [hL3]
    have : (L + 1) ^ 2 ≤ (L + 1) ^ (F.c * 7) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hfitIdx : Fits w (fr + 2 * S.adj.length + S.nonterminals.length) := fits_iff.mpr (by omega)
  let mb := matchBank F C
  let tailCode : Code .standard (stepRegs F C) :=
    Code.seq ((Matching.matchingRoutineCSR F).rename mb) <|
    Code.seq (.op (.copy (rFr F C) (mb (mrFr F)))) <|
    Code.seq (.op (.copy (rFound F C) (mb (mrFound F)))) <|
    .op (.copy (rMPtr F C) (mb (mrOutPtr F)))
  let stageCode : Code .standard (stepRegs F C) :=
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
    Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| tailCode
  obtain ⟨b3, hb3Wrap, hS3, hHoldNt, hZero, hb3St, hb3Fr, hb3Zero, hb3One, hb3A1, hb3A2⟩ :=
    exec_buildNonterms_seq F C stageCode hwf hS hrSt hrFr hrZero hrOne hfitIdx
  obtain ⟨c1, hc1Wrap, hc1Mem, hc1St, hc1Zero, hc1One, hc1N, hc1Off, hc1Edge, hc1PsP, hc1PsL,
      hc1TsP, hc1TsL, hc1Fr⟩ :=
    exec_stageTopMatchArgs_seq F C tailCode hS3 hfitIdx hb3St hb3Fr hb3Zero hb3One hb3A1 hb3A2
  obtain ⟨y, fr1, Tmatch, hyTail, hPost⟩ :=
    exec_matchTail F C hC hval hinv hedges hnt_m hts_m hts_k hL_ge (hc1Mem ▸ hS3)
      (hc1Mem ▸ hHoldNt) (hc1Mem ▸ hZero) rfl hc1St hc1Zero hc1One
      ⟨hc1N, hc1Off, hc1Edge, hc1PsP, hc1PsL, hc1TsP, hc1TsL, hc1Fr⟩ hwin
  exact ⟨y, fr1, 14 * S.alive.length + 7 * S.terminals.length + 34 + (Tmatch + 3 + 16),
    hb3Wrap y _ (hc1Wrap y _ hyTail), hPost⟩

/-- Specification of `topMatchCode F C`: tests whether a saturating matching exists between
`S.nonterminals` and `S.terminals`, making `0` flow calls when `numEdges S.adj < S.terminals.length`
and `1` flow call otherwise. -/
theorem topMatchCode_spec (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr L : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1)
    (hwin : fr + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w) :
    ∃ y fr1 T topM,
      ExecWithin w (topMatchCode F C) x y T ∧
      TopMatchPost F C I st ℓ fr L S y fr1 T topM := by
  have hfitFr : Fits w fr := fits_iff.mpr (by omega)
  let brCode : Code .standard (stepRegs F C) :=
    Code.branch (.lt (rTmp1 F C) (rTmp2 F C))
      (.op (.const (rFound F C) 0)) (runTopMatchingCode F C)
  obtain ⟨z, hzWrap, hzMem, hzSt, hzFr, hzZero, hzOne, hzM, hzK⟩ :=
    exec_topMatchSetup_seq F C brCode hS hfitFr hrSt hrFr hrZero hrOne
  by_cases hlt : Algorithm.numEdges S.adj < S.terminals.length
  · have hnone : flowMatchingOracle F S.adj S.nonterminals S.terminals = none :=
      matching_eq_none_of_edges_lt_k (flowMatchingOracle_isMatchingOracle F) hval hinv hlt
    let y := z.set (rFound F C) 0
    have hyBr : ExecWithin (B := .standard) w brCode z y 2 :=
      ExecWithin.branch_pos (by dsimp only [Cond.Holds]; rw [hzM, hzK]; exact hlt)
        (ExecWithin.const (hfitFr.of_le (Nat.zero_le _)))
    refine ⟨y, fr, 11, [], (hzWrap y 2 hyBr).mono (by omega),
      ⟨hzMem ▸ hS, ?_, ?_, ?_, ?_, le_rfl, Nat.le_add_right _ _, Nat.zero_le _,
        fun _ h => absurd h List.not_mem_nil, ?_, ?_, ?_⟩⟩
    · dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hzSt]
    · dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hzFr]
    · dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hzZero]
    · dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hzOne]
    · dsimp only [y]; rw [set_regs_self, hnone]; rfl
    · intro M hM; rw [hnone] at hM; cases hM
    · simp only [List.map_nil, List.sum_nil, zero_add]
      have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
      have hnm : (0 : ℝ) ≤ (I.n : ℝ) + I.m := by positivity
      push_cast; nlinarith only [hfc_nn, hnm]
  · have hle : S.terminals.length ≤ Algorithm.numEdges S.adj := Nat.le_of_not_lt hlt
    obtain ⟨y, fr1, Trun, hRun, hP⟩ := exec_runTopMatching F C hC hval hpos hinv hedges hle hL_ge
      (hzMem ▸ hS) hzSt hzFr hzZero hzOne hwin
    have hBr : ExecWithin (B := .standard) w brCode z y (Trun + 2) :=
      ExecWithin.branch_neg (by dsimp only [Cond.Holds]; rw [hzM, hzK]; omega) hRun
    exact ⟨y, fr1, Trun + 11, [matchingFlowInstance S.adj S.nonterminals S.terminals],
      (hzWrap y (Trun + 2) hBr).mono (by omega), hP⟩

/-! ## Operation (iii): `safeEdgeBranchCode` and `stepCode_case_safeEdge` -/

/-- Helper: execute `safeEdgeBranchCode F C` on `(rSt, rFr, rMPtr)` holding `(st, fr1, mPtr)`. -/
private theorem exec_safeEdgeBranch (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr1 L mPtr : ℕ} {S : Algorithm.GLWState} {M : List (ℕ × ℕ)}
    {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight)
    (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcaps : ∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hbits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = some M)
    (hS : HoldsState x.mem st ℓ I.m fr1 S)
    (hMP : SafeEdge.HoldsPairs x.mem mPtr M) (hmPtr_le : mPtr + 2 * M.length ≤ fr1)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr1)
    (hrMPtr : x.regs (rMPtr F C) = mPtr)
    (hfitL : Fits w (2 ^ ℓ))
    (hwin : fr1 + C.safeEdge.cFr * (L + 1) ^ C.safeEdge.dFr < 2 ^ w) :
    ∃ y S' fr' T ess split,
      ExecWithin w (safeEdgeBranchCode F C) x y (T + 4) ∧
      SafeEdgePost F C.safeEdge I st ℓ fr1 L S S' M (y.comap (safeBank F C)) fr' T ess split ∧
      y.regs (rSt F C) = st ∧ y.regs (rFr F C) = fr' := by
  let seb := safeBank F C
  have hnd := hC.safeEdge_spec.inputs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hneStFr, hneStM⟩, hneFrM, _⟩ := hnd
  let a1 := x.set (seb C.safeEdge.rSt) (x.regs (rSt F C))
  let a2 := a1.set (seb C.safeEdge.rFr) (a1.regs (rFr F C))
  let a3 := a2.set (seb C.safeEdge.rMatchPtr) (a2.regs (rMPtr F C))
  have hneS : ∀ i j : Fin C.safeEdge.regs, i ≠ j → (seb i).1 ≠ (seb j).1 := fun i j h => by
    simp only [seb, safeBank]; intro heq; exact h (Fin.ext (by omega))
  have hcal : ∀ (d : Data (stepRegs F C)) (i : Fin C.safeEdge.regs) (v : ℕ)
      (r : Fin (stepRegs F C)), r.1 < 18 → (d.set (seb i) v).regs r = d.regs r :=
    fun d i v r hr => set_regs_ne (by simp only [seb, safeBank]; omega) d v
  obtain ⟨b₀, S', fr', T, ess, split, hb₀, hPost₀⟩ :=
    hC.safeEdge_spec.exec hval hpos hsplit hinv halive hedges hcaps hL_ge hbits hleaf hmatch
      (x := a3.comap seb) hS hMP hmPtr_le
      (by dsimp only [Data.comap, Function.comp_apply, a3, a2, a1]
          rw [set_regs_ne (hneS _ _ (Ne.symm hneStM)), set_regs_ne (hneS _ _ (Ne.symm hneStFr)),
            set_regs_self, hrSt])
      (by dsimp only [Data.comap, Function.comp_apply, a3, a2, a1]
          rw [set_regs_ne (hneS _ _ (Ne.symm hneFrM)), set_regs_self,
            hcal _ _ _ _ (by dsimp only; omega), hrFr])
      (by dsimp only [Data.comap, Function.comp_apply, a3, a2, a1]
          rw [set_regs_self, hcal _ _ _ _ (by dsimp only; omega),
            hcal _ _ _ _ (by dsimp only; omega), hrMPtr]) hfitL hwin
  obtain ⟨b, hbExec, hPost, hbFrame⟩ :=
    ExecWithin.rename_post
      (Q := fun s => SafeEdgePost F C.safeEdge I st ℓ fr1 L S S' M s fr' T ess split)
      (safeBank_inj F C) ⟨b₀, hb₀, hPost₀⟩
  let y := b.set (rFr F C) (b.regs (seb C.safeEdge.rFr))
  have hbSt : b.regs (rSt F C) = st := by
    rw [hbFrame (rSt F C) fun j => safeBank_ne_caller F C j (by dsimp only; omega)]
    dsimp only [a3, a2, a1]; repeat rw [hcal _ _ _ _ (by dsimp only; omega)]
    exact hrSt
  have hyComap : y.comap seb = b.comap seb :=
    Data.ext (funext fun i => set_regs_ne (by simp only [seb, safeBank]; omega) b _) rfl
  refine ⟨y, S', fr', T, ess, split,
    by unfold safeEdgeBranchCode
       exact (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
         (hbExec.seq ExecWithin.copy)))).mono (by omega),
    hyComap ▸ hPost,
    by dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hbSt],
    by dsimp only [y]; rw [set_regs_self]; exact hPost.regs_rFr_eq⟩

/-- Postcondition after the zero-capacity and leaf-test prefixes of `stepCode F C` when both return
`none`: any execution of `matchAndOperateCode F C` from `z2` lifts to `stepCode F C` from `x`,
memory is unchanged, and caller registers `rSt`, `rFr`, `rZero`, `rOne` have the expected values. -/
structure StepToMatchPost (F : FlowOracle) (C : StepCallees) (w st fr : ℕ)
    (S : Algorithm.GLWState) (x z2 : Data (stepRegs F C)) : Prop where
  /-- Any execution of `matchAndOperateCode F C` from `z2` wraps into `stepCode F C` from `x`. -/
  wrap_exec : ∀ y Tm, ExecWithin w (matchAndOperateCode F C) z2 y Tm →
    ExecWithin w (stepCode F C) x y
      (12 * S.terminals.length + 23 * S.alive.length + Tm + 49)
  /-- Memory is unchanged. -/
  mem_eq : z2.mem = x.mem
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : z2.regs (rSt F C) = st
  /-- Frontier register `rFr` is preserved. -/
  regs_rFr_eq : z2.regs (rFr F C) = fr
  /-- Constant register `rZero` equals `0`. -/
  regs_rZero_eq : z2.regs (rZero F C) = 0
  /-- Constant register `rOne` equals `1`. -/
  regs_rOne_eq : z2.regs (rOne F C) = 1

/-- Helper: executes the zero-capacity and leaf-test prefixes of `stepCode F C` when both return
`none`, and runs `matchAndOperateCode F C` from the resulting state `z2` (shared with
`CaseRound`). -/
theorem exec_stepToMatchAndOperate (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hwf : StateWellFormed S)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    (hS : HoldsState x.mem st ℓ capE fr S) (hfitFr : Fits w fr)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr) :
    ∃ z2 : Data (stepRegs F C), StepToMatchPost F C w st fr S x z2 := by
  obtain ⟨z1, hz1Exec, hz1P⟩ := exec_stepPrefix F C hwf hS hfitFr hrSt hrFr
  have hz1Cap := hz1P.zero_cap; rw [hcap] at hz1Cap
  have hcond1 : ¬ (Cond.lt (rZero F C) (rFound F C)).Holds z1 := by
    simp only [Cond.Holds, hz1P.regs_rZero_eq, hz1Cap, lt_self_iff_false, not_false_eq_true]
  obtain ⟨z2, hz2Exec, hz2P⟩ := exec_findLeafPrefix F C hwf (hz1P.mem_eq ▸ hS) hfitFr
    hz1P.regs_rSt_eq hz1P.regs_rFr_eq hz1P.regs_rZero_eq hz1P.regs_rOne_eq
  have hz2Leaf := hz2P.leaf; rw [hleaf] at hz2Leaf
  have hcond2 : ¬ (Cond.lt (rZero F C) (rFound F C)).Holds z2 := by
    simp only [Cond.Holds, hz2P.regs_rZero_eq, hz2Leaf, lt_self_iff_false, not_false_eq_true]
  refine ⟨z2, ⟨fun y Tm hMO => ?_, hz2P.mem_eq.trans hz1P.mem_eq,
    hz2P.regs_rSt_eq, hz2P.regs_rFr_eq, hz2P.regs_rZero_eq, hz2P.regs_rOne_eq⟩⟩
  have hbr2 := ExecWithin.branch_neg (pos := contractBranchCode F C) hcond2 hMO
  have hleafOp : ExecWithin w (leafOrMatchCode F C) z1 y (23 * S.alive.length + Tm + 29) := by
    unfold leafOrMatchCode
    obtain ⟨_, _, he⟩ := hz2Exec
    cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
    | seq h3 h4 => cases h4 with | seq h4 h5 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
        (h5.within.seq hbr2))))).mono (by omega)
  have hbr1 := ExecWithin.branch_neg (pos := removeTermBranchCode F C) hcond1 hleafOp
  unfold stepCode
  obtain ⟨_, _, he⟩ := hz1Exec
  cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
  | seq h3 h4 => cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
    exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
      (h5.within.seq (h6.within.seq hbr1)))))).mono (by omega)

/-- Helper: the sum of `timeBound F.K F.ε` over any list of instances is nonnegative. -/
private theorem list_timeBound_sum_nonneg (F : FlowOracle) (ls : List MinCostFlow.Instance) :
    (0 : ℝ) ≤ (ls.map (timeBound F.K F.ε)).sum :=
  List.sum_nonneg fun _ hr => by
    obtain ⟨inst, _, rfl⟩ := List.mem_map.mp hr; exact timeBound_nonneg F inst

/-- Helper: real-arithmetic time bound combining the prefix, `topMatchCode`, and `safeEdgeBranch`
into `StepAccountSafeEdge.time_le`. -/
private theorem safeEdge_time_le (F : FlowOracle) (C : StepCallees) (I : WeightedInstance)
    {S : Algorithm.GLWState} {cStep Ttop Tsafe : ℕ}
    {topM ess split : List MinCostFlow.Instance}
    (hal_n : S.alive.length ≤ I.n) (ht_n : S.terminals.length ≤ I.n)
    (hcStep : 29 * flowCallConst F + 450 + C.safeEdge.cTime ≤ cStep)
    (hTtop : (Ttop : ℝ) ≤ (29 * flowCallConst F + 350 : ℕ) *
      ((topM.map (timeBound F.K F.ε)).sum + ((I.n : ℝ) + I.m + 1)))
    (hTsafe : (Tsafe : ℝ) ≤ (C.safeEdge.cTime : ℝ) *
      ((ess.map (timeBound F.K F.ε)).sum + (split.map (timeBound F.K F.ε)).sum +
        ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2)))) :
    ((12 * S.terminals.length + 23 * S.alive.length + (Ttop + (Tsafe + 4 + 1)) + 49 : ℕ) : ℝ) ≤
      (cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
        (ess.map (timeBound F.K F.ε)).sum + (split.map (timeBound F.K F.ε)).sum +
        ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) := by
  have htop_nn := list_timeBound_sum_nonneg F topM
  have hess_nn := list_timeBound_sum_nonneg F ess
  have hspl_nn := list_timeBound_sum_nonneg F split
  have hlog_nn : (0 : ℝ) ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
      Real.log ((I.n : ℝ) + 2) := by
    have h1 : (1 : ℝ) ≤ (I.n : ℝ) * maxWeight I.terminalSet I.weight + 2 := by
      have : (0 : ℝ) ≤ (I.n : ℝ) * maxWeight I.terminalSet I.weight := by positivity
      linarith
    have h2 : (1 : ℝ) ≤ (I.n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _; linarith
    linarith [Real.log_nonneg h1, Real.log_nonneg h2]
  have hnk_nn : (0 : ℝ) ≤ ((I.n : ℝ) * I.terminals.length + 2) *
      (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + Real.log ((I.n : ℝ) + 2)) :=
    mul_nonneg (by positivity) hlog_nn
  have hprod_ge : (I.n : ℝ) + I.m + 1 ≤
      ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) := by
    have hn : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ I.terminals.length := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
    have h1 : (I.n : ℝ) + 1 ≤ ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) := by
      nlinarith only [hn, hk]
    nlinarith only [h1, hn, hm]
  have hpre_nat : 12 * S.terminals.length + 23 * S.alive.length + 54 ≤
      54 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by
    have h1 : I.n + 1 ≤ (I.n + 1) * (I.terminals.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : (I.n + 1) * (I.m + 2) ≤ (I.n + 1) * (I.terminals.length + 1) * (I.m + 2) :=
      Nat.mul_le_mul_right _ h1
    have h3 : I.n + 1 ≤ (I.n + 1) * (I.m + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpre_r : ((12 * S.terminals.length + 23 * S.alive.length + 54 : ℕ) : ℝ) ≤
      (54 : ℝ) * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) := by
    exact_mod_cast hpre_nat
  have hcStep_r : (29 * (flowCallConst F : ℝ) + 450 + C.safeEdge.cTime : ℝ) ≤ (cStep : ℝ) := by
    exact_mod_cast hcStep
  have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hse_nn : (0 : ℝ) ≤ (C.safeEdge.cTime : ℝ) := Nat.cast_nonneg _
  have hprod_nn : (0 : ℝ) ≤ ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) := by
    positivity
  push_cast at hTtop hTsafe hpre_r ⊢
  nlinarith only [hTtop, hTsafe, hpre_r, hprod_ge, hcStep_r, htop_nn, hess_nn, hspl_nn,
    hfc_nn, hse_nn, hprod_nn, hnk_nn]

/-- Operation (iii) (`removeSafeEdgeWith`) case of `stepCode F C`: when neither a zero-capacity
terminal nor a leaf pre-terminal exists and `flowMatchingOracle F` returns `some M`, `stepCode F C`
transitions to `S'` with `StepAccountSafeEdge`. -/
theorem stepCode_case_safeEdge (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr L cStep cRound cEss : ℕ}
    {S : Algorithm.GLWState} {M : List (ℕ × ℕ)} {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight)
    (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcaps : ∀ c ∈ S.capacities, c ≤ nontermWeightSum I + 1)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hbits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = some M)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hfitL : Fits w (2 ^ ℓ))
    (hwin : fr + 3 * (L + 1) ^ (F.c * 7) + C.safeEdge.cFr * (L + 1) ^ C.safeEdge.dFr < 2 ^ w)
    (hcStep : 29 * flowCallConst F + 450 + C.safeEdge.cTime ≤ cStep)
    (hcEss : C.safeEdge.cEss ≤ cEss) :
    ∃ y S' fr' T topM ess split,
      ExecWithin w (stepCode F C) x y T ∧
      StepCodePost F C I st ℓ fr fr'
        (fr + 3 * (L + 1) ^ (F.c * 7) + C.safeEdge.cFr * (L + 1) ^ C.safeEdge.dFr)
        cStep cRound cEss T S S' topM [] ess split y := by
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  have hfitFr : Fits w fr := fits_iff.mpr (by omega)
  obtain ⟨z2, hz2P⟩ :=
    exec_stepToMatchAndOperate F C hwf hcap hleaf hS hfitFr hrSt hrFr
  obtain ⟨z3, fr1, Ttop, topM, hz3Exec, hz3P⟩ := topMatchCode_spec F C hC (w := w) hval hpos hinv
    hedges hL_ge (hz2P.mem_eq ▸ hS) hz2P.regs_rSt_eq hz2P.regs_rFr_eq hz2P.regs_rZero_eq
    hz2P.regs_rOne_eq (by omega)
  obtain ⟨hMP, hmPtr_le⟩ := hz3P.holds_some M hmatch
  obtain ⟨y, S', fr', Tsafe, ess, split, hyExec, hSE, hySt, hyFr⟩ :=
    exec_safeEdgeBranch F C hC hval hpos hsplit hinv halive hedges hcaps hL_ge hbits hleaf hmatch
      hz3P.holdsState hMP hmPtr_le hz3P.regs_rSt_eq hz3P.regs_rFr_eq rfl hfitL
      (by have := hz3P.fr_le; omega)
  have hz3Found : z3.regs (rFound F C) = 1 := by rw [hz3P.regs_rFound_eq, hmatch]; rfl
  have hcond3 : (Cond.lt (rZero F C) (rFound F C)).Holds z3 := by
    simp only [Cond.Holds, hz3P.regs_rZero_eq, hz3Found]; decide
  have hMatchOp : ExecWithin (B := .standard) w (matchAndOperateCode F C) z2 y
      (Ttop + (Tsafe + 4 + 1)) := by
    unfold matchAndOperateCode
    exact hz3Exec.seq (ExecWithin.branch_pos hcond3 hyExec)
  have hStepEq : S.stepWith (flowMatchingOracle F)
      (flowSplitAssignmentOracle F (flowEssentialOracle F)) = some S' := by
    unfold Algorithm.GLWState.stepWith
    simp only [halive, ↓reduceIte, hcap, hleaf, hmatch]
    exact hSE.refines
  obtain ⟨S_spec, hSpec⟩ := stepWith_spec (flowMatchingOracle_isMatchingOracle F)
    (flowSplitAssignmentOracle_isSplitAssignmentOracle F
      (flowEssentialOracle_isEssentialListOracle F)) hpos hinv
  have hSSpec : S' = S_spec := Option.some.inj (hStepEq.symm.trans hSpec.eq_some)
  have hMeas : glwMeasure S' < glwMeasure S := hSSpec ▸ hSpec.measure_lt halive
  obtain ⟨hAlEq, hTmEq⟩ := removeSafeEdgeWith_alive_terms hSE.refines
  have hEdgesLt : Algorithm.numEdges S'.adj < Algorithm.numEdges S.adj := by
    unfold glwMeasure at hMeas; rw [hAlEq] at hMeas; omega
  have hEssLen : ess.length ≤ cEss * (I.n + 1) * (I.terminals.length + 1) :=
    hSE.ess_len.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcEss))
  exact ⟨y, S', fr', _, topM, ess, split, hz2P.wrap_exec y _ hMatchOp, ⟨hSE.holdsState, hySt, hyFr,
    hz3P.fr_ge.trans hSE.fr_ge, by have := hz3P.fr_le; have := hSE.fr_le; omega,
    ⟨hStepEq, le_of_lt hEdgesLt, le_of_eq (congrArg List.length hAlEq),
      le_of_eq (congrArg List.length hTmEq), hz3P.topM_len, hz3P.topM_size,
      .safeEdge, ⟨hEdgesLt, rfl, hEssLen, hSE.ess_size, hSE.split_len, hSE.split_size,
        safeEdge_time_le F C I (hinv.adj_len ▸ hwf.alive_length_le)
          (hinv.adj_len ▸ hwf.terminals_length_le) hcStep hz3P.time_le hSE.time_le⟩⟩⟩⟩

end Papers.arxiv_2608_30945.RAM.Step

end
