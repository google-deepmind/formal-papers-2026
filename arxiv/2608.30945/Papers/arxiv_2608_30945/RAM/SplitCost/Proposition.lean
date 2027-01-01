/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.RunningTime

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
import Papers.arxiv_2608_30945.RAM.Essential.NetworkMath
import Papers.arxiv_2608_30945.RAM.IO.Input
import Papers.arxiv_2608_30945.RAM.SplitCost.InputMath
import Papers.arxiv_2608_30945.RAM.SplitCost.Routine

/-!
# Proposition 3.6 on the word RAM

Assembles the full deterministic word-RAM program for **Proposition 3.6**
(`Statement/RunningTime.lean`):
1. `RAM.IO.ParseSplitCostWithGraph` (`RAM/IO/Input.lean`): parses `SplitCostInput.words` into held
   capacity, weight, and cost pointer tables and builds `HoldsGraph` in `O(n + k + nk + m)` steps;
2. `RAM.SplitCost.SplitCostRoutine F` (`Routine.lean`): collects all non-terminals `ps`, calls
   Proposition 3.2's `essentialRoutineCode F` on every `v ∈ ps` to build `HoldsEssCSR`, solves the
   bipartite minimum-cost split-assignment network `splitCostInputInstance x ess` via
   `RAM.callFlow F`, and writes `[0]` or `1 :: α(v, t)` in base `2 ^ x.limbWidth`.

## Main results

* `proposition_3_6_time`: proof of `Proposition36Statement` (`Statement/RunningTime.lean`),
  choosing `k₀ = 6 * F.c + 1` so that all flow windows, encodings, and scratch arrays fit at every
  word size `w ≥ logWidth k₀ x.words.length`, and proving the running-time bound
  `K * ((n + 2) * (n + m + 2) ^ (1 + ε (n + m)) + (nk + 2) ^ (1 + ε (nk)) * log (n w_max + 2) *
  log (n + 2))` via `exists_prop36_time_bound`.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Filter Topology Cslib.WordRAM MinCostFlow RAM RAM.IO RAM.Lib RAM.SplitCost

/-! ## Bridging `ParsedSplitCost` to `SplitCostRoutine` memory predicates -/

/-- `ParsedSplitCost` provides `HoldsCapPtrs` for `x.capacities`. -/
private theorem holdsCapPtrs_of_parsed {x : SplitCostInput} {mem : ℕ → ℕ}
    {ellV nV kV mV termA capA wtA costA degA offA adjA bound : ℕ}
    (hp : ParsedSplitCost x mem ellV nV kV mV termA capA wtA costA degA offA adjA bound) :
    HoldsCapPtrs mem capA x.limbWidth bound x.capacities where
  arr_le := hp.cap_end_le
  at_idx i hi := ⟨hp.caps i hi, by rw [encodeNum_length]; have := hp.caps_below i hi; omega⟩

/-- `ParsedSplitCost` provides `HoldsWtPtrs` for `fun v => x.weights.getD v 0`. -/
private theorem holdsWtPtrs_of_parsed {x : SplitCostInput} (hx : x.IsValid) {mem : ℕ → ℕ}
    {ellV nV kV mV termA capA wtA costA degA offA adjA bound : ℕ}
    (hp : ParsedSplitCost x mem ellV nV kV mV termA capA wtA costA degA offA adjA bound) :
    HoldsWtPtrs mem wtA x.n x.limbWidth bound (splitCostInputNonterminals x)
      (fun v => x.weights.getD v 0) where
  arr_le := by
    have h1 := hp.wt_end_le
    have h2 : x.weights.length = x.n := hx.isValid.weights_length
    omega
  at_mem v _ hvlt := by
    have hvl : v < x.weights.length := by
      have h2 : x.weights.length = x.n := hx.isValid.weights_length; omega
    have hget : x.weights.getD v 0 = x.weights[v]'hvl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvl, Option.getD_some]
    dsimp only; rw [hget]
    exact ⟨hp.weights v hvl, by rw [encodeNum_length]; have := hp.weights_below v hvl; omega⟩

/-- `ParsedSplitCost` provides `HoldsMultiCosts` for any essential-terminal map `ess`. -/
private theorem holdsMultiCosts_of_parsed {x : SplitCostInput} (hx : x.IsValid) {mem : ℕ → ℕ}
    {ellV nV kV mV termA capA wtA costA degA offA adjA bound : ℕ}
    (hp : ParsedSplitCost x mem ellV nV kV mV termA capA wtA costA degA offA adjA bound)
    (ess : ℕ → List ℕ) :
    HoldsMultiCosts mem costA x.n x.terminals.length x.limbWidth bound
      (splitCostInputNonterminals x) x.terminals ess
      (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0) where
  arr_le := by
    have := hp.cost_end_le
    rw [SplitCostInput.length_costs_flatten hx] at this
    exact this
  at_ess v _ hvlt i hi _ _ := by
    have hidx : v * x.terminals.length + i < x.costs.flatten.length := by
      rw [SplitCostInput.length_costs_flatten hx]
      calc v * x.terminals.length + i < v * x.terminals.length + x.terminals.length :=
            Nat.add_lt_add_left hi _
        _ = (v + 1) * x.terminals.length := by rw [Nat.succ_mul]
        _ ≤ x.n * x.terminals.length := Nat.mul_le_mul_right _ hvlt
    have hcrt_eq : (x.costs.getD v []).getD (x.terminals.idxOf x.terminals[i]) 0 =
        x.crt ⟨v, hvlt⟩ ⟨x.terminals[i], hx.isValid.data.terminals_lt _ (List.getElem_mem hi)⟩ :=
      rfl
    have hflat_eq : x.costs.flatten[v * x.terminals.length + i]'hidx =
        (x.costs.getD v []).getD (x.terminals.idxOf x.terminals[i]) 0 := by
      rw [hcrt_eq, SplitCostInput.getElem_costs_flatten hx hvlt hi,
        SplitCostInput.crt_eq_getElem_costs hx hvlt hi]
    dsimp only
    rw [Nat.add_assoc, ← hflat_eq]
    refine ⟨hp.costs_flat _ hidx, ?_⟩
    rw [encodeNum_length]
    have := hp.costs_below _ hidx
    omega

/-! ## Word-size envelope (`k₀ = 6 * F.c + 1`) -/

/-- Bounding `wordSize F.c (essentialFlowInstance x.adj x.terminals v).encode ≤ 5 * F.c * L`. -/
private theorem wordSize_ess_le (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid)
    {v : ℕ} (hv : v < x.n) :
    wordSize F.c (essentialFlowInstance x.adj x.terminals v).encode ≤
      5 * F.c * (Nat.log 2 x.words.length + 1) := by
  set N := x.words.length
  set L := Nat.log 2 N + 1
  have hge := SplitCostInput.words_length_ge hx
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp only [L]; omega
  have hN_lt : N < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) N
  have hsz := splitCostInput_essential_encode_size_le_sq hx hv
  dsimp only at hsz
  have hlt : 64 * N ^ 2 < 2 ^ (2 * L + 6) := by
    have hsq : N ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left hN_lt (by decide)
    have hpow : 64 * (2 ^ L) ^ 2 = 2 ^ (2 * L + 6) := by
      rw [← Nat.pow_mul, show L * 2 = 2 * L by omega, Nat.pow_add]; norm_num; ring
    have := Nat.mul_lt_mul_of_pos_left hsq (by decide : 0 < 64)
    omega
  have hlog : Nat.log 2 ((essentialFlowInstance x.adj x.terminals v).encode.length +
      (essentialFlowInstance x.adj x.terminals v).encode.foldr max 0 + 2) < 2 * L + 6 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hsz hlt)
  unfold wordSize
  calc F.c * (Nat.log 2 _ + 1) ≤ F.c * (5 * L) := Nat.mul_le_mul_left F.c (by omega)
    _ = 5 * F.c * L := by ring

/-- Bounding `wordSize F.c (splitCostInputInstance x ess).encode ≤ 6 * F.c * L`. -/
private theorem wordSize_split_le (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    wordSize F.c (splitCostInputInstance x ess).encode ≤
      6 * F.c * (Nat.log 2 x.words.length + 1) := by
  set N := x.words.length
  set L := Nat.log 2 N + 1
  have hge := SplitCostInput.words_length_ge hx
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp only [L]; omega
  have hN_lt : N < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) N
  have hsz := splitCostInput_splitCost_encode_size_le_cube hx hess_nd hess_sub hess_ess
  dsimp only at hsz
  have hlt : 64 * N ^ 3 < 2 ^ (3 * L + 6) := by
    have hcb : N ^ 3 < (2 ^ L) ^ 3 := Nat.pow_lt_pow_left hN_lt (by decide)
    have hpow : 64 * (2 ^ L) ^ 3 = 2 ^ (3 * L + 6) := by
      rw [← Nat.pow_mul, show L * 3 = 3 * L by omega, Nat.pow_add]; norm_num; ring
    have := Nat.mul_lt_mul_of_pos_left hcb (by decide : 0 < 64)
    omega
  have hlog : Nat.log 2 ((splitCostInputInstance x ess).encode.length +
      (splitCostInputInstance x ess).encode.foldr max 0 + 2) < 3 * L + 6 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hsz hlt)
  unfold wordSize
  calc F.c * (Nat.log 2 _ + 1) ≤ F.c * (6 * L) := Nat.mul_le_mul_left F.c (by omega)
    _ = 6 * F.c * L := by ring

/-- Algebraic bound on `3 * N + 6 + SplitCostRoutine.memBound F x ess`. -/
private theorem memBound_poly_le (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    let N := x.words.length
    let L := Nat.log 2 N + 1
    3 * N + 6 + SplitCostRoutine.memBound F x ess ≤
      60 * N ^ 3 + N * 2 ^ (5 * F.c * L) + 2 ^ (6 * F.c * L) := by
  set N := x.words.length
  set L := Nat.log 2 N + 1
  set ps := splitCostInputNonterminals x
  set I := splitCostInputInstance x ess
  have hge : 3 + 3 * x.terminals.length + 3 * x.n + 2 * (x.n * x.terminals.length) +
      x.weighted.m ≤ N := SplitCostInput.words_length_ge hx
  have hps_le : ps.length ≤ x.n := (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hfp_each : ∀ v ∈ ps, essRoutineFootprint F x.adj x.terminals v ≤
      20 * N + 2 ^ (5 * F.c * L) := fun v hv => by
    have hvlt : v < x.n := List.mem_range.mp (List.mem_filter.mp hv).left
    have hw := wordSize_ess_le F hx hvlt
    have hpow : 2 ^ wordSize F.c (essentialFlowInstance x.adj x.terminals v).encode ≤
        2 ^ (5 * F.c * L) := Nat.pow_le_pow_right (by decide) hw
    unfold essRoutineFootprint reachScratchSize reachMH reachNH
    have hm_eq : edgeCount x.adj = x.weighted.m := rfl
    dsimp only [SplitCostInput.n] at hge
    rw [hm_eq]; omega
  have hfp_sum : (ps.map (essRoutineFootprint F x.adj x.terminals)).sum ≤
      N * (20 * N + 2 ^ (5 * F.c * L)) := by
    have h1 := List.sum_le_sum hfp_each
    rw [List.map_const', List.sum_replicate, smul_eq_mul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hdig : numDigits x.limbWidth (SplitCostRoutine.totalWeight x) ≤ 4 * N ^ 2 :=
    (SplitCost.numDigits_le_numBits (by unfold SplitCostInput.limbWidth; omega)).trans
      (splitCostInput_totalWeight_numBits_le hx)
  have hI_sz := splitCostInput_splitCostFlowSize hx hess_nd hess_sub hess_ess
  have hIm_le : I.m ≤ N := by have := hI_sz.m_le; dsimp only [I]; omega
  have hpow_sc : 2 ^ wordSize F.c I.encode ≤ 2 ^ (6 * F.c * L) :=
    Nat.pow_le_pow_right (by decide) (wordSize_split_le F hx hess_nd hess_sub hess_ess)
  have hmul1 : (ps.length + 1) * (2 + numDigits x.limbWidth (SplitCostRoutine.totalWeight x)) ≤
      (N + 1) * (2 + 4 * N ^ 2) := Nat.mul_le_mul (by omega) (by omega)
  have hmul2 : x.n * x.terminals.length *
      (2 + numDigits x.limbWidth (SplitCostRoutine.totalWeight x)) ≤ N * (2 + 4 * N ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul3 : ps.length * x.terminals.length ≤ N ^ 2 := by
    have : ps.length ≤ N := by omega
    have : x.terminals.length ≤ N := by omega
    nlinarith
  have hmul4 : x.n * x.terminals.length ≤ N := by omega
  unfold SplitCostRoutine.memBound ComputeEssCSR.memBound SplitCostFromEss.memBound
  dsimp only [ps, I] at hfp_sum hIm_le hpow_sc hmul1 hmul2 hmul3 hmul4 hps_le ⊢
  have hN3 : 3 ≤ N := by omega
  nlinarith

/-- All `Fits w` preconditions of `ParseSplitCostWithGraph` and `SplitCostRoutine` hold at word
width `w ≥ logWidth (6 * F.c + 1) x.words.length`. -/
private structure Prop36Fits (F : FlowOracle) (x : SplitCostInput) (w : ℕ) : Prop where
  fit_parse : Fits w (3 * x.words.length + 6)
  fit_3 : Fits w 3
  fit_pow : Fits w (2 ^ x.limbWidth)
  fit_ess_bits : ∀ v ∈ splitCostInputNonterminals x,
    Fits w (essentialFlowInstance x.adj x.terminals v).bitLength
  fit_pow_sc : ∀ ess : ℕ → List ℕ,
    (∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup) →
    (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) →
    (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) →
    Fits w (2 ^ (splitCostInputInstance x ess).limbWidth)
  fit_mem : ∀ ess : ℕ → List ℕ,
    (∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup) →
    (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) →
    (∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) →
    Fits w (3 * x.words.length + 6 + SplitCostRoutine.memBound F x ess)

/-- Helper: `2 ^ (splitCostInputInstance x ess).limbWidth` fits in `w` when `64 * N ^ 3` fits. -/
private theorem prop36_fit_pow_sc {x : SplitCostInput} (hx : x.IsValid) {w : ℕ}
    (hfit_64 : Fits w (64 * x.words.length ^ 3)) {ess : ℕ → List ℕ}
    (hnd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hsub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    Fits w (2 ^ (splitCostInputInstance x ess).limbWidth) := by
  have hbl := splitCostInput_splitCost_bitLength_le_cube hx hnd hsub hess
  have hpos : (splitCostInputInstance x ess).bitLength ≠ 0 := by
    unfold MinCostFlow.Instance.bitLength MinCostFlow.intBits; omega
  have h2pow : 2 ^ (splitCostInputInstance x ess).limbWidth ≤
      2 * (splitCostInputInstance x ess).bitLength := by
    unfold MinCostFlow.Instance.limbWidth
    rw [Nat.pow_succ]
    have := Nat.pow_log_le_self 2 hpos; omega
  exact hfit_64.of_le (h2pow.trans (by omega))

/-- Helper: total frontier `3 * N + 6 + memBound` fits in `w` under `2 ^ (6*c*L + 2) ≤ 2 ^ w`. -/
private theorem prop36_fit_mem (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid) {w : ℕ}
    (hN_lt : x.words.length < 2 ^ (Nat.log 2 x.words.length + 1))
    (h64_lt : 64 * x.words.length ^ 3 < 2 ^ (6 * F.c * (Nat.log 2 x.words.length + 1)))
    (hpow_w : 2 ^ (6 * F.c * (Nat.log 2 x.words.length + 1) + 2) ≤ 2 ^ w) {ess : ℕ → List ℕ}
    (hnd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hsub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    Fits w (3 * x.words.length + 6 + SplitCostRoutine.memBound F x ess) := by
  set N := x.words.length; set L := Nat.log 2 N + 1
  have hc_pos : 1 ≤ F.c := F.c_pos
  rw [fits_iff]
  have hpoly : 3 * N + 6 + SplitCostRoutine.memBound F x ess ≤
      60 * N ^ 3 + N * 2 ^ (5 * F.c * L) + 2 ^ (6 * F.c * L) :=
    memBound_poly_le F hx hnd hsub hess
  have hN5 : N * 2 ^ (5 * F.c * L) < 2 ^ (6 * F.c * L) := by
    have h1 : N * 2 ^ (5 * F.c * L) < 2 ^ L * 2 ^ (5 * F.c * L) :=
      Nat.mul_lt_mul_of_pos_right hN_lt (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have h4pow : 4 * 2 ^ (6 * F.c * L) = 2 ^ (6 * F.c * L + 2) := by
    rw [Nat.pow_add]; norm_num; ring
  have h60_lt : 60 * N ^ 3 < 2 ^ (6 * F.c * L) := by omega
  dsimp only [N] at hpoly h60_lt hN5 h4pow hpow_w ⊢
  omega

/-- Prove `Prop36Fits F x w` whenever `w ≥ logWidth (6 * F.c + 1) x.words.length`. -/
private theorem prop36_fits (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid) {w : ℕ}
    (hw : logWidth (6 * F.c + 1) x.words.length ≤ w) : Prop36Fits F x w := by
  set N := x.words.length
  set L := Nat.log 2 N + 1
  have hge : 3 + 3 * x.terminals.length + 3 * x.n + 2 * (x.n * x.terminals.length) +
      x.weighted.m ≤ N := SplitCostInput.words_length_ge hx
  have hN3 : 3 ≤ N := by omega
  have hc_pos : 1 ≤ F.c := F.c_pos
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp only [L]; omega
  have hN_lt : N < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) N
  have hexp_w : 6 * F.c * L + 2 ≤ w := by
    unfold logWidth at hw
    have : 6 * F.c * L + 2 ≤ (6 * F.c + 1) * L := by nlinarith
    exact this.trans hw
  have hpow_w : 2 ^ (6 * F.c * L + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hexp_w
  have h64_lt : 64 * N ^ 3 < 2 ^ (6 * F.c * L) := by
    have hcb : N ^ 3 < (2 ^ L) ^ 3 := Nat.pow_lt_pow_left hN_lt (by decide)
    have hpow : 64 * (2 ^ L) ^ 3 = 2 ^ (3 * L + 6) := by
      rw [← Nat.pow_mul, show L * 3 = 3 * L by omega, Nat.pow_add]; norm_num; ring
    have h1 : 64 * N ^ 3 < 2 ^ (3 * L + 6) := by
      have := Nat.mul_lt_mul_of_pos_left hcb (by decide : 0 < 64); omega
    have hle : 3 * L + 6 ≤ 6 * F.c * L := by nlinarith
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hle)
  have hfit_64 : Fits w (64 * N ^ 3) := by
    rw [fits_iff]
    exact lt_of_lt_of_le h64_lt ((Nat.pow_le_pow_right (by decide) (by omega)).trans hpow_w)
  have hpow2_le : 2 ^ x.limbWidth ≤ 4 * N ^ 2 := splitCostInput_two_pow_limbWidth_le hx
  refine ⟨hfit_64.of_le (by nlinarith), hfit_64.of_le (by nlinarith),
    hfit_64.of_le (hpow2_le.trans (by nlinarith)), ?_,
    fun _ hnd hsub hess => prop36_fit_pow_sc hx hfit_64 hnd hsub hess,
    fun _ hnd hsub hess => prop36_fit_mem F hx hN_lt h64_lt hpow_w hnd hsub hess⟩
  intro v hv
  have hvlt : v < x.n := List.mem_range.mp (List.mem_filter.mp hv).left
  have hbl := essentialFlowInstance_bitLength_le (SplitCostInput.IsValid.graphValid hx) hvlt
  have hS : x.adj.length + edgeCount x.adj + x.terminals.length + 2 ≤ N := by
    have hm_eq : edgeCount x.adj = x.weighted.m := rfl
    dsimp only [SplitCostInput.n] at hge; rw [hm_eq]; omega
  exact hfit_64.of_le (hbl.trans ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hS 2)).trans
    (by nlinarith)))

/-! ## Real-valued running-time bounds -/

/-- `Nat.log 2 a + 2 ≤ (3 * (Real.log 2)⁻¹) * Real.log (a + 2)` for every `a : ℕ`. -/
private theorem nat_log_add_two_le_real (a : ℕ) :
    ((Nat.log 2 a + 2 : ℕ) : ℝ) ≤ (3 * (Real.log 2)⁻¹) * Real.log ((a : ℝ) + 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt hlog2_pos)
  have hone : 1 ≤ (Real.log 2)⁻¹ * Real.log ((a : ℝ) + 2) := one_le_inv_log_two_mul_log a
  have hlog_le : (Nat.log 2 a : ℝ) ≤ (Real.log 2)⁻¹ * Real.log ((a : ℝ) + 2) := by
    by_cases ha0 : a = 0
    · rw [ha0, Nat.log_zero_right, Nat.cast_zero]
      exact mul_nonneg hinv_nn (by simpa only [Nat.cast_zero] using le_of_lt (log_add_two_pos 0))
    · have hpow : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) + 2 := by
        have hnat : 2 ^ Nat.log 2 a ≤ a + 2 :=
          (Nat.pow_log_le_self 2 ha0).trans (Nat.le_add_right _ _)
        exact_mod_cast hnat
      have hrl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hrl
      have hm := mul_le_mul_of_nonneg_left hrl hinv_nn
      rw [← mul_assoc, mul_right_comm, inv_mul_cancel₀ (ne_of_gt hlog2_pos), one_mul] at hm
      exact hm
  push_cast
  linarith

/-- Bounding `intBits (a : ℤ)` by `3 * (Real.log 2)⁻¹ * Real.log (a + 2)`. -/
private theorem intBits_nat_le_real (a : ℕ) :
    (MinCostFlow.intBits (a : ℤ) : ℝ) ≤ (3 * (Real.log 2)⁻¹) * Real.log ((a : ℝ) + 2) := by
  unfold MinCostFlow.intBits
  simp only [Int.natAbs_natCast]
  exact nat_log_add_two_le_real a

/-- Bounding `Real.log (n + 4)` by `2 * Real.log (n + 2)` for every `n : ℕ`. -/
private theorem log_add_four_le_two_mul (n : ℕ) :
    Real.log ((n : ℝ) + 4) ≤ 2 * Real.log ((n : ℝ) + 2) := by
  have h : (n : ℝ) + 4 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  calc Real.log ((n : ℝ) + 4) ≤ Real.log (((n : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) h
    _ = ((2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := Real.log_pow _ 2
    _ = 2 * Real.log ((n : ℝ) + 2) := by norm_num

/-- Natural-number factor bound on `(splitCostInputInstance x ess).bitLength`. -/
private theorem splitCost_bitLength_nat_le {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    (splitCostInputInstance x ess).bitLength ≤
      (3 * (x.n * x.terminals.length) + 2) *
        (2 * MinCostFlow.intBits ((x.n + 2 : ℕ) : ℤ) +
          MinCostFlow.intBits (SplitCostRoutine.totalWeight x : ℤ) +
          MinCostFlow.intBits (x.n : ℤ) + 4) := by
  set I := splitCostInputInstance x ess
  have hvalid := splitCostInputInstance_isValid hx hess_nd hess_sub
  have hcrt : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      (x.costs.getD v []).getD (x.terminals.idxOf t) 0 ≤ x.n := fun v hv t ht => by
    obtain ⟨hvlt, htlt, he⟩ := hess_ess v hv t ht
    exact hx.crt_le ⟨v, hvlt⟩ ⟨t, htlt⟩ he
  have hbl := splitCostFlowInstance_bitLength_le hvalid hcrt
  have hsz := splitCostInput_splitCostFlowSize hx hess_nd hess_sub hess_ess
  have hnk : x.n ≤ x.n * x.terminals.length := (splitCostInput_n_le_mul_k hx).left
  have hk_le : x.terminals.length ≤ x.n := (splitCostInput_n_le_mul_k hx).right
  have hIm_le : I.m ≤ 3 * (x.n * x.terminals.length) := by have := hsz.m_le; dsimp only [I]; omega
  have hIm_bits : MinCostFlow.intBits (I.m : ℤ) ≤ I.m + 2 := by
    unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]
    have := Nat.log_le_self 2 I.m; omega
  have hcast : ((x.n : ℤ) + 2) = ((x.n + 2 : ℕ) : ℤ) := by omega
  rw [hcast] at hbl
  dsimp only [I, splitCostInputInstance, SplitCostRoutine.totalWeight] at hbl hIm_le hIm_bits ⊢
  nlinarith

/-- Real-valued bound on the bit-width factor of `splitCost_bitLength_nat_le`. -/
private theorem splitCost_bitLength_factor_real_le (x : SplitCostInput) :
    let W := SplitCostRoutine.totalWeight x
    let wMax := maxWeight x.weighted.terminalSet x.weighted.weight
    ((2 * MinCostFlow.intBits ((x.n + 2 : ℕ) : ℤ) + MinCostFlow.intBits (W : ℤ) +
        MinCostFlow.intBits (x.n : ℤ) + 4 : ℕ) : ℝ) ≤
      (19 * (Real.log 2)⁻¹) * (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)) := by
  set W := SplitCostRoutine.totalWeight x
  set wMax := maxWeight x.weighted.terminalSet x.weighted.weight
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.log_pos (by norm_num)))
  have hlogW : (MinCostFlow.intBits (W : ℤ) : ℝ) ≤
      (3 * (Real.log 2)⁻¹) * Real.log ((x.n : ℝ) * wMax + 2) := by
    have hW_r : (W : ℝ) + 2 ≤ ((x.n * wMax : ℕ) : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (splitCostInput_totalWeight_le x) 2
    have h2 : Real.log ((W : ℝ) + 2) ≤ Real.log ((x.n : ℝ) * wMax + 2) := by
      simpa only [Nat.cast_mul] using Real.log_le_log (by positivity) hW_r
    exact (intBits_nat_le_real W).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlogN2 : (MinCostFlow.intBits ((x.n + 2 : ℕ) : ℤ) : ℝ) ≤
      (6 * (Real.log 2)⁻¹) * Real.log ((x.n : ℝ) + 2) := by
    have h2 : Real.log (((x.n + 2 : ℕ) : ℝ) + 2) ≤ 2 * Real.log ((x.n : ℝ) + 2) := by
      rw [show (((x.n + 2 : ℕ) : ℝ) + 2) = (x.n : ℝ) + 4 by push_cast; ring]
      exact log_add_four_le_two_mul x.n
    calc (MinCostFlow.intBits ((x.n + 2 : ℕ) : ℤ) : ℝ)
        ≤ (3 * (Real.log 2)⁻¹) * Real.log (((x.n + 2 : ℕ) : ℝ) + 2) := intBits_nat_le_real (x.n + 2)
      _ ≤ (3 * (Real.log 2)⁻¹) * (2 * Real.log ((x.n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (6 * (Real.log 2)⁻¹) * Real.log ((x.n : ℝ) + 2) := by ring
  have hlogN : (MinCostFlow.intBits (x.n : ℤ) : ℝ) ≤
      (3 * (Real.log 2)⁻¹) * Real.log ((x.n : ℝ) + 2) := intBits_nat_le_real x.n
  have h4_le : (4 : ℝ) ≤ (4 * (Real.log 2)⁻¹) * Real.log ((x.n : ℝ) + 2) := by
    have := one_le_inv_log_two_mul_log x.n; linarith
  have hLW_nn : 0 ≤ (Real.log 2)⁻¹ * Real.log ((x.n : ℝ) * wMax + 2) :=
    mul_nonneg hinv_nn (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (x.n * wMax)))
  push_cast at hlogN2 ⊢; linarith

/-- Bounding `((splitCostInputInstance x ess).bitLength : ℝ)` by
`60 * (Real.log 2)⁻¹ * ((n * k + 2) * (log (n * wMax + 2) + log (n + 2)))`. -/
private theorem splitCost_bitLength_real_le {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    let I := splitCostInputInstance x ess
    let wMax := maxWeight x.weighted.terminalSet x.weighted.weight
    (I.bitLength : ℝ) ≤ (60 * (Real.log 2)⁻¹) *
      (((x.n : ℝ) * x.terminals.length + 2) *
        (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2))) := by
  dsimp only
  set I := splitCostInputInstance x ess
  set W := SplitCostRoutine.totalWeight x
  set wMax := maxWeight x.weighted.terminalSet x.weighted.weight
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.log_pos (by norm_num)))
  have hcast_bl : (I.bitLength : ℝ) ≤
      ((3 * (x.n * x.terminals.length) + 2 : ℕ) : ℝ) *
        ((2 * MinCostFlow.intBits ((x.n + 2 : ℕ) : ℤ) + MinCostFlow.intBits (W : ℤ) +
          MinCostFlow.intBits (x.n : ℤ) + 4 : ℕ) : ℝ) := by
    exact_mod_cast splitCost_bitLength_nat_le hx hess_nd hess_sub hess_ess
  have hmul_le : ((3 * (x.n * x.terminals.length) + 2 : ℕ) : ℝ) ≤
      3 * ((x.n : ℝ) * x.terminals.length + 2) := by push_cast; linarith
  have hbl_r : (I.bitLength : ℝ) ≤
      (3 * ((x.n : ℝ) * x.terminals.length + 2)) *
        ((19 * (Real.log 2)⁻¹) *
          (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2))) :=
    hcast_bl.trans (mul_le_mul hmul_le (splitCost_bitLength_factor_real_le x)
      (Nat.cast_nonneg _) (by positivity))
  have hlog_sum_nn : 0 ≤ Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2) :=
    add_nonneg (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (x.n * wMax)))
      (le_of_lt (log_add_two_pos x.n))
  have hprod_nn : 0 ≤ (Real.log 2)⁻¹ * (((x.n : ℝ) * x.terminals.length + 2) *
      (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2))) :=
    mul_nonneg hinv_nn (mul_nonneg (by positivity) hlog_sum_nn)
  nlinarith [hbl_r, hprod_nn]

/-! ## Full Proposition 3.6 word-RAM program -/

/-- Copy the 9 outputs of `ParseSplitCostWithGraph` (in high bank `19 .. 31`) into
`SplitCostRoutine`'s input registers `0 .. 8`. -/
private def prop36Copy (F : FlowOracle) : Code .standard (SplitCostRoutine.numRegs F) :=
  let b := SplitCostRoutine.bank F (m := 27) (by omega)
  let rN := SplitCostRoutine.nReg F; let rK := SplitCostRoutine.kReg F
  let rEll := SplitCostRoutine.ell F; let rG := SplitCostRoutine.gAddr F
  let rTs := SplitCostRoutine.tsAddr F; let rCp := SplitCostRoutine.capPtr F
  let rWp := SplitCostRoutine.wtPtr F; let rCsp := SplitCostRoutine.costPtr F
  let rFr := SplitCostRoutine.fr F
  let bN := b ParseSplitCostWithGraph.n; let bK := b ParseSplitCostWithGraph.k
  let bEll := b ParseSplitCostWithGraph.ell; let bG := b ParseSplitCostWithGraph.graphAddr
  let bTs := b ParseSplitCostWithGraph.termAddr; let bCp := b ParseSplitCostWithGraph.capAddr
  let bWp := b ParseSplitCostWithGraph.wtAddr; let bCsp := b ParseSplitCostWithGraph.costAddr
  let bFr := b ParseSplitCostWithGraph.fr
  ram[ rN ← bN; rK ← bK; rEll ← bEll; rG ← bG; rTs ← bTs; rCp ← bCp;
       rWp ← bWp; rCsp ← bCsp; rFr ← bFr ]

/-- Full structured word-RAM code for Proposition 3.6: parse `SplitCostInput.words` into held
tables and `HoldsGraph`, copy registers, and run `SplitCostRoutine.program F`. -/
private def prop36Code (F : FlowOracle) : Code .standard (SplitCostRoutine.numRegs F) := ram[
  ⟪ParseSplitCostWithGraph.program.rename (SplitCostRoutine.bank F (m := 27) (by omega))⟫;
  ⟪prop36Copy F⟫;
  ⟪SplitCostRoutine.program F⟫ ]

private theorem isRandFree_prop36Code (F : FlowOracle) : (prop36Code F).IsRandFree := by
  unfold prop36Code prop36Copy
  simp only [Code.IsRandFree, true_and, and_true]
  exact ⟨RAM.isRandFree_rename _ ParseSplitCostWithGraph.isRandFree,
    SplitCostRoutine.isRandFree F⟩

/-- Execute `prop36Copy F` in 9 instructions, transferring `ParseSplitCostWithGraph`'s outputs. -/
private theorem exec_prop36Copy (F : FlowOracle) {w : ℕ}
    (s : Data (SplitCostRoutine.numRegs F)) :
    let b := SplitCostRoutine.bank F (m := 27) (by omega)
    ∃ t, ExecWithin w (prop36Copy F) s t 9 ∧ t.mem = s.mem ∧
      t.regs (SplitCostRoutine.nReg F) = s.regs (b ParseSplitCostWithGraph.n) ∧
      t.regs (SplitCostRoutine.kReg F) = s.regs (b ParseSplitCostWithGraph.k) ∧
      t.regs (SplitCostRoutine.ell F) = s.regs (b ParseSplitCostWithGraph.ell) ∧
      t.regs (SplitCostRoutine.gAddr F) = s.regs (b ParseSplitCostWithGraph.graphAddr) ∧
      t.regs (SplitCostRoutine.tsAddr F) = s.regs (b ParseSplitCostWithGraph.termAddr) ∧
      t.regs (SplitCostRoutine.capPtr F) = s.regs (b ParseSplitCostWithGraph.capAddr) ∧
      t.regs (SplitCostRoutine.wtPtr F) = s.regs (b ParseSplitCostWithGraph.wtAddr) ∧
      t.regs (SplitCostRoutine.costPtr F) = s.regs (b ParseSplitCostWithGraph.costAddr) ∧
      t.regs (SplitCostRoutine.fr F) = s.regs (b ParseSplitCostWithGraph.fr) := by
  refine WP.exists_execWithin ?_
  unfold prop36Copy
  wram_exec
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- Helper: natural-number bound on parse + essential-loop non-oracle overhead. -/
private theorem prop36_parse_ess_overhead_le {x : SplitCostInput} (hx : x.IsValid) :
    let ps := splitCostInputNonterminals x
    (18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) +
        7 * x.weighted.m + 84) + 10 + (10 * x.n + 17) +
      ((essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length + 22) * ps.length +
        9 * (ps.length * x.terminals.length) + 30) ≤
      600 * (x.n + 2) * (x.n + x.weighted.m + 2) := by
  set ps := splitCostInputNonterminals x
  have hk_le : x.terminals.length ≤ x.n := (splitCostInput_n_le_mul_k hx).right
  have hps_le : ps.length ≤ x.n := (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hm_eq : edgeCount x.adj = x.weighted.m := rfl
  unfold essRoutineOverhead
  rw [hm_eq]
  have h1 : (257 * x.n + 152 * x.weighted.m + 176 * x.terminals.length + 527 + 22) *
      ps.length ≤ (433 * (x.n + x.weighted.m + 2) + 22) * x.n :=
    Nat.mul_le_mul (by omega) hps_le
  have h2 : ps.length * x.terminals.length ≤ x.n * x.n := Nat.mul_le_mul hps_le hk_le
  have h3 : x.n * x.terminals.length ≤ x.n * x.n := Nat.mul_le_mul_left x.n hk_le
  nlinarith

/-- Helper: natural-number bound on `SplitCostFromEss` and output-writing overhead. -/
private theorem prop36_fromEss_overhead_le {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    let ps := splitCostInputNonterminals x
    let I := splitCostInputInstance x ess
    let W := SplitCostRoutine.totalWeight x
    let D := numBits (x.n * maxWeight x.weighted.terminalSet x.weighted.weight)
    (SplitCostFromEss.overheadTime x.n x.terminals.length x.limbWidth ps I W + 17) +
      ((17 * numDigits I.limbWidth W + 8 * numDigits x.limbWidth W + 28) *
        (x.n * x.terminals.length) + 27) ≤
      250 * (x.n * x.terminals.length + 2) + 60 * (x.n * x.terminals.length + 2) * D +
        77 * I.bitLength := by
  set ps := splitCostInputNonterminals x
  set I := splitCostInputInstance x ess
  set W := SplitCostRoutine.totalWeight x
  set D := numBits (x.n * maxWeight x.weighted.terminalSet x.weighted.weight)
  have hk_le : x.terminals.length ≤ x.n := (splitCostInput_n_le_mul_k hx).right
  have hps_le : ps.length ≤ x.n := (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hnk : x.n ≤ x.n * x.terminals.length := (splitCostInput_n_le_mul_k hx).left
  have hsz := splitCostInput_splitCostFlowSize hx hess_nd hess_sub hess_ess
  have hIm_le : I.m ≤ 3 * (x.n * x.terminals.length) := by have := hsz.m_le; dsimp only [I]; omega
  have hW_le := splitCostInput_totalWeight_le x
  have hdig1 : numDigits x.limbWidth W ≤ D :=
    (SplitCost.numDigits_le_numBits (by unfold SplitCostInput.limbWidth; omega)).trans
      (by unfold D numBits; exact Nat.add_le_add_right (Nat.log_mono_right hW_le) 1)
  have hdig2 : numDigits I.limbWidth W ≤ D :=
    (SplitCost.numDigits_le_numBits (by unfold MinCostFlow.Instance.limbWidth; omega)).trans
      (by unfold D numBits; exact Nat.add_le_add_right (Nat.log_mono_right hW_le) 1)
  unfold SplitCostFromEss.overheadTime
  have h1 : (13 * numDigits x.limbWidth W + 55) * x.terminals.length ≤
      (13 * D + 55) * (x.n * x.terminals.length) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (21 * numDigits x.limbWidth W + 41 * x.terminals.length + 86) * ps.length ≤
      (21 * D + 86) * (x.n * x.terminals.length) + 41 * (x.n * x.terminals.length) := by
    have ha : (21 * numDigits x.limbWidth W + 41 * x.terminals.length + 86) * ps.length =
        (21 * numDigits x.limbWidth W + 86) * ps.length + 41 * (ps.length * x.terminals.length) :=
      by ring
    have hb : (21 * numDigits x.limbWidth W + 86) * ps.length ≤
        (21 * D + 86) * (x.n * x.terminals.length) := Nat.mul_le_mul (by omega) (by omega)
    have hc : ps.length * x.terminals.length ≤ x.n * x.terminals.length :=
      Nat.mul_le_mul_right _ hps_le
    omega
  have h3 : (17 * numDigits I.limbWidth W + 8 * numDigits x.limbWidth W + 28) *
      (x.n * x.terminals.length) ≤ (25 * D + 28) * (x.n * x.terminals.length) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- Helper: real-valued bound on the sum of essential-flow encoding lengths. -/
private theorem prop36_ess_encode_sum_le (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid) :
    ((splitCostInputNonterminals x).map fun v => (flowCallConst F : ℝ) *
      (((essentialFlowInstance x.adj x.terminals v).encode.length : ℝ) + 1)).sum ≤
      (flowCallConst F : ℝ) * 27 * ((x.n : ℝ) + 2) * ((x.n : ℝ) + x.weighted.m + 2) := by
  set ps := splitCostInputNonterminals x
  have hk_le : x.terminals.length ≤ x.n := (splitCostInput_n_le_mul_k hx).right
  have hps_le : ps.length ≤ x.n := (List.length_filter_le _ _).trans (by rw [List.length_range])
  have heach : ∀ v ∈ ps, (flowCallConst F : ℝ) *
      (((essentialFlowInstance x.adj x.terminals v).encode.length : ℝ) + 1) ≤
      (flowCallConst F : ℝ) * (27 * ((x.n : ℝ) + x.weighted.m + 2)) := fun v _ => by
    have hlen := essentialFlowInstance_encode_length x.adj x.terminals v
    have hm_eq : edgeCount x.adj = x.weighted.m := rfl
    have hnat : (essentialFlowInstance x.adj x.terminals v).encode.length + 1 ≤
        27 * (x.n + x.weighted.m + 2) := by
      dsimp only [SplitCostInput.n] at hk_le ⊢; rw [hlen, hm_eq]; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnat) (Nat.cast_nonneg _)
  have hsum := List.sum_le_sum heach
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at hsum
  have hps_r : (ps.length : ℝ) ≤ (x.n : ℝ) + 2 := by exact_mod_cast (by omega : ps.length ≤ x.n + 2)
  have hm := mul_le_mul_of_nonneg_right hps_r
    (by positivity : (0 : ℝ) ≤ (flowCallConst F : ℝ) * (27 * ((x.n : ℝ) + x.weighted.m + 2)))
  linarith [hsum.trans hm]

/-- Helper: real-valued log bounds for `1`, `numBits (x.n * wMax)`, and `(I.encode.length + 1)`. -/
private theorem prop36_log_and_enc_le (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    let I := splitCostInputInstance x ess
    let wMax := maxWeight x.weighted.terminalSet x.weighted.weight
    let Lsum := Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)
    (1 : ℝ) ≤ (Real.log 2)⁻¹ * Lsum ∧
    (numBits (x.n * wMax) : ℝ) ≤ (3 * (Real.log 2)⁻¹) * Lsum ∧
    (flowCallConst F : ℝ) * ((I.encode.length : ℝ) + 1) ≤
      (flowCallConst F : ℝ) *
        ((124 * (Real.log 2)⁻¹) * (((x.n : ℝ) * x.terminals.length + 2) * Lsum)) := by
  dsimp only
  set I := splitCostInputInstance x ess
  set wMax := maxWeight x.weighted.terminalSet x.weighted.weight
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.log_pos (by norm_num)))
  have hlw_pos : 0 < Real.log ((x.n : ℝ) * wMax + 2) := by
    simpa only [Nat.cast_mul] using log_add_two_pos (x.n * wMax)
  have hlog_sum_nn : 0 ≤ Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2) :=
    add_nonneg (le_of_lt hlw_pos) (le_of_lt (log_add_two_pos x.n))
  have hone_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ *
      (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)) := by
    have h1 := one_le_inv_log_two_mul_log x.n
    have h2 : 0 ≤ (Real.log 2)⁻¹ * Real.log ((x.n : ℝ) * wMax + 2) :=
      mul_nonneg hinv_nn (le_of_lt hlw_pos)
    linarith
  have hD_le : (numBits (x.n * wMax) : ℝ) ≤ (3 * (Real.log 2)⁻¹) *
      (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)) := by
    have h1 := nat_log_add_two_le_real (x.n * wMax)
    have hD_lt : (numBits (x.n * wMax) : ℝ) ≤ ((Nat.log 2 (x.n * wMax) + 2 : ℕ) : ℝ) := by
      unfold numBits; exact_mod_cast (by omega : Nat.log 2 (x.n * wMax) + 1 ≤
        Nat.log 2 (x.n * wMax) + 2)
    have h2 : 0 ≤ (3 * (Real.log 2)⁻¹) * Real.log ((x.n : ℝ) + 2) :=
      mul_nonneg (by positivity) (le_of_lt (log_add_two_pos x.n))
    simp only [Nat.cast_mul] at h1; linarith
  have hbl_r := splitCost_bitLength_real_le hx hess_nd hess_sub hess_ess
  dsimp only at hbl_r
  have henc_le : (I.encode.length : ℝ) + 1 ≤ 2 * (I.bitLength : ℝ) + 4 := by
    have := instance_encode_length_le_bitLength I
    exact_mod_cast (by omega : I.encode.length + 1 ≤ 2 * I.bitLength + 4)
  have h1_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ * (((x.n : ℝ) * x.terminals.length + 2) *
      (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2))) := by
    have hge2 : (1 : ℝ) ≤ (x.n : ℝ) * x.terminals.length + 2 := by
      have : (0 : ℝ) ≤ (x.n : ℝ) * x.terminals.length := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hge2 (mul_nonneg hinv_nn hlog_sum_nn); linarith
  exact ⟨hone_le, hD_le, mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)⟩

/-- Helper: `SplitCostRoutine` overhead plus parsing and flow-encode lengths bounded in the shape of
`exists_prop36_time_bound`. -/
private theorem prop36_overhead_real_le (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_ess : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) :
    let ps := splitCostInputNonterminals x
    let I := splitCostInputInstance x ess
    let wMax := maxWeight x.weighted.terminalSet x.weighted.weight
    (((18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) +
        7 * x.weighted.m + 84) + 10 + SplitCostRoutine.overheadTime x ess : ℕ) : ℝ) +
      (ps.map fun v => (flowCallConst F : ℝ) *
        (((essentialFlowInstance x.adj x.terminals v).encode.length : ℝ) + 1)).sum +
      (flowCallConst F : ℝ) * ((I.encode.length : ℝ) + 1) ≤
      ((flowCallConst F : ℝ) * 27 + 600) * ((x.n : ℝ) + 2) * ((x.n : ℝ) + x.weighted.m + 2) +
      (((flowCallConst F : ℝ) * 124 + 5100) * (Real.log 2)⁻¹) *
        ((x.n : ℝ) * x.terminals.length + 2) *
        (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)) := by
  dsimp only
  set ps := splitCostInputNonterminals x; set I := splitCostInputInstance x ess
  set W := SplitCostRoutine.totalWeight x
  set wMax := maxWeight x.weighted.terminalSet x.weighted.weight
  set D := numBits (x.n * wMax)
  obtain ⟨hone_le, hD_le, hfc_enc⟩ := prop36_log_and_enc_le F hx hess_nd hess_sub hess_ess
  have hbl_r := splitCost_bitLength_real_le hx hess_nd hess_sub hess_ess
  have hess_enc := prop36_ess_encode_sum_le F hx
  have hlin_r : (((18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) +
      7 * x.weighted.m + 84) + 10 + (10 * x.n + 17) +
      ((essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length + 22) * ps.length +
        9 * (ps.length * x.terminals.length) + 30) : ℕ) : ℝ) ≤
      600 * ((x.n : ℝ) + 2) * ((x.n : ℝ) + x.weighted.m + 2) := by
    exact_mod_cast prop36_parse_ess_overhead_le hx
  have hsc_r : (((SplitCostFromEss.overheadTime x.n x.terminals.length x.limbWidth ps I W + 17) +
      ((17 * numDigits I.limbWidth W + 8 * numDigits x.limbWidth W + 28) *
        (x.n * x.terminals.length) + 27) : ℕ) : ℝ) ≤
      250 * ((x.n : ℝ) * x.terminals.length + 2) +
        60 * ((x.n : ℝ) * x.terminals.length + 2) * (D : ℝ) + 77 * (I.bitLength : ℝ) := by
    exact_mod_cast prop36_fromEss_overhead_le hx hess_nd hess_sub hess_ess
  have hterm1 : 250 * ((x.n : ℝ) * x.terminals.length + 2) ≤ (250 * (Real.log 2)⁻¹) *
      ((x.n : ℝ) * x.terminals.length + 2) *
        (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)) := by
    have := mul_le_mul_of_nonneg_left hone_le (by positivity : (0 : ℝ) ≤ 250 *
      ((x.n : ℝ) * x.terminals.length + 2)); linarith
  have hterm2 : 60 * ((x.n : ℝ) * x.terminals.length + 2) * (D : ℝ) ≤ (180 * (Real.log 2)⁻¹) *
      ((x.n : ℝ) * x.terminals.length + 2) *
        (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2)) := by
    have := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 60 *
      ((x.n : ℝ) * x.terminals.length + 2)); linarith
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.log_pos (by norm_num)))
  have hlog_sum_nn : 0 ≤ Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2) :=
    add_nonneg (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (x.n * wMax)))
      (le_of_lt (log_add_two_pos x.n))
  have hprod_nn : 0 ≤ (Real.log 2)⁻¹ * (((x.n : ℝ) * x.terminals.length + 2) *
      (Real.log ((x.n : ℝ) * wMax + 2) + Real.log ((x.n : ℝ) + 2))) :=
    mul_nonneg hinv_nn (mul_nonneg (by positivity) hlog_sum_nn)
  unfold SplitCostRoutine.overheadTime
  dsimp only [ps, I, W] at hlin_r hsc_r hbl_r hfc_enc hess_enc ⊢
  push_cast at hlin_r hsc_r ⊢
  nlinarith [hlin_r, hsc_r, hess_enc, hbl_r, hfc_enc, hterm1, hterm2, hprod_nn]

/-! ## Proposition 3.6 -/

/-- Helper: split the sum of `ComputeEssCSR.callTimeBound` into oracle times and encode lengths. -/
private theorem prop36_callTimeBound_sum (F : FlowOracle) (adj : List (List ℕ))
    (ts ps : List ℕ) :
    (ps.map (ComputeEssCSR.callTimeBound F adj ts)).sum =
      (flowCallConst F : ℝ) *
          ((ps.map (essentialFlowInstance adj ts)).map (timeBound F.K F.ε)).sum +
        (ps.map fun v => (flowCallConst F : ℝ) *
          (((essentialFlowInstance adj ts v).encode.length : ℝ) + 1)).sum := by
  rw [List.map_map]
  induction ps with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ComputeEssCSR.callTimeBound_def]
    linarith

/-- Helper: extract the `IsEssential` characterization from `SplitCostRoutine.Spec`. -/
private theorem prop36_ess_mem {F : FlowOracle} {x : SplitCostInput}
    {s₂ y : Data (SplitCostRoutine.numRegs F)}
    {ess : ℕ → List ℕ} (hx : x.IsValid) (hspec₃ : SplitCostRoutine.Spec F x s₂ y ess) :
    ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v,
      ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩ := fun v hv t ht => by
  have hv_lt : v < x.n := List.mem_range.mp (List.mem_filter.mp hv).left
  have hv_nt : v ∉ x.terminals := decide_eq_true_iff.mp (List.mem_filter.mp hv).right
  have ht_lt : t < x.n := hx.isValid.data.terminals_lt t (hspec₃.ess_subset v hv t ht)
  exact ⟨hv_lt, ht_lt, (hspec₃.ess_mem_iff ⟨v, hv_lt⟩ ⟨t, ht_lt⟩ hv_nt).mp ht⟩

/-- Helper: execute `prop36Code F` on a valid `SplitCostInput` and obtain `ExecutesList`,
correctness, and the raw instruction-count bound. -/
private theorem prop36_exec_input (F : FlowOracle) {x : SplitCostInput} (hx : x.IsValid) {w : ℕ}
    (hw : logWidth (6 * F.c + 1) x.words.length ≤ w) :
    let ps := splitCostInputNonterminals x
    ∃ out t_run, ∃ ess : ℕ → List ℕ,
      ExecutesList w ((prop36Code F).program (SplitCostRoutine.outAddr F))
        (.init x.words) out (t_run + 1) ∧
      x.IsCorrectAnswer out ∧
      (∀ v ∈ ps, (ess v).Nodup) ∧ (∀ v ∈ ps, ∀ t ∈ ess v, t ∈ x.terminals) ∧
      (∀ v ∈ ps, ∀ t ∈ ess v, ∃ (hv : v < x.n) (ht : t < x.n),
        IsEssential x.weighted.graph x.weighted.terminalSet ⟨t, ht⟩ ⟨v, hv⟩) ∧
      ((t_run + 1 : ℕ) : ℝ) ≤
        ((18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) +
          7 * x.weighted.m + 84) + 10 + SplitCostRoutine.overheadTime x ess : ℕ) +
        (ps.map (ComputeEssCSR.callTimeBound F x.adj x.terminals)).sum +
        (flowCallConst F : ℝ) *
          (timeBound F.K F.ε (splitCostInputInstance x ess) +
            (splitCostInputInstance x ess).encode.length + 1) := by
  have hfits := prop36_fits F hx hw
  let bParse := SplitCostRoutine.bank F (m := 27) (by omega)
  have hinit_comap : (Data.init x.words : Data (SplitCostRoutine.numRegs F)).comap bParse =
      (Data.init x.words : Data 27) := Data.ext rfl rfl
  obtain ⟨s₁, h1, hspec₁, _⟩ := ExecWithin.rename_post
    (Q := fun d => ParseSplitCostWithGraph.Spec x d)
    (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp only [bParse, SplitCostRoutine.bank] at this; omega))
    (hinit_comap.symm ▸ ParseSplitCostWithGraph.exec hx hfits.fit_parse)
  obtain ⟨s₂, h2, hm₂, hn₂, hk₂, hℓ₂, hg₂, hts₂, hcp₂, hwp₂, hcs₂, hfr₂⟩ := exec_prop36Copy F s₁
  have hp₁ := hspec₁.parsed
  obtain ⟨y, T_rt, ess, h3, hspec₃, hT_rt⟩ := SplitCostRoutine.exec F (w := w) (x := x) s₂ hx
    (hn₂.trans hp₁.n_eq) (hk₂.trans hp₁.k_eq) (hℓ₂.trans hp₁.ell_eq)
    (by rw [hm₂, hg₂]; exact hspec₁.graph)
    (by rw [hg₂, hfr₂]; have hge := hspec₁.graph_end
        have hm_eq : edgeCount x.adj = x.weighted.m := rfl
        simp only [Data.comap_regs, bParse] at hge; rw [hm_eq]; omega)
    (by rw [hm₂, hts₂]; exact hp₁.terms) (by rw [hts₂, hfr₂]; exact hp₁.term_end_le)
    (by rw [hm₂, hcp₂, hfr₂]; exact holdsCapPtrs_of_parsed hp₁)
    (by rw [hm₂, hwp₂, hfr₂]; exact holdsWtPtrs_of_parsed hx hp₁)
    (fun ess' => by rw [hm₂, hcs₂, hfr₂]; exact holdsMultiCosts_of_parsed hx hp₁ ess')
    (by rw [hm₂, hfr₂]; exact hspec₁.zeroAbove)
    hfits.fit_pow hfits.fit_3 hfits.fit_ess_bits hfits.fit_pow_sc
    (fun ess' hnd hsub hess => (hfits.fit_mem ess' hnd hsub hess).of_le
      (by rw [hfr₂]; have hfr_le := hspec₁.fr_le
          simp only [Data.comap_regs, bParse] at hfr_le; omega))
  obtain ⟨t_run, ht_le, hex_run⟩ := h1.seq (h2.seq h3)
  let out := outputList y.mem (y.regs (SplitCostRoutine.outAddr F))
  have hess_ess := prop36_ess_mem hx hspec₃
  have hfit_out : Fits w (y.regs (SplitCostRoutine.outAddr F) + out.length) := by
    have hmem := hfits.fit_mem ess hspec₃.ess_nodup hspec₃.ess_subset hess_ess
    have h1_le := hspec₃.output.out_end_le; have h2_le := hspec₃.fr_le
    have h4_le := hspec₁.fr_le; simp only [Data.comap_regs, bParse] at h4_le
    rw [show out = _ from hspec₃.output.output_eq]; exact hmem.of_le (by rw [hfr₂] at h2_le; omega)
  have hcorr : x.IsCorrectAnswer out := by
    rw [show out = _ from hspec₃.output.output_eq]
    exact splitCostInput_isCorrectAnswer_of_flowAnswer hx hspec₃.ess_nodup hspec₃.ess_subset
      hspec₃.ess_mem_iff (F.answer_isCorrect
        (splitCostInputInstance_isValid hx hspec₃.ess_nodup hspec₃.ess_subset))
  refine ⟨out, t_run, ess, hex_run.executesList _ hfit_out, hcorr,
    hspec₃.ess_nodup, hspec₃.ess_subset, hess_ess, ?_⟩
  have ht1 : ((t_run + 1 : ℕ) : ℝ) ≤
      (((18 * x.terminals.length + 25 * x.n + 9 * (x.n * x.terminals.length) +
        7 * x.weighted.m + 84) + (9 + T_rt) + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right ht_le 1)
  push_cast at ht1 ⊢; linarith

/-- **Proposition 3.6** (running time on the word RAM): assuming Theorem 1.1 of [BCKLPPSS23], one
deterministic word-RAM program computes a minimum-cost flow-essential split-assignment (or reports
that none exists) in
`K * ((n + 2) * (n + m + 2) ^ (1 + ε (n + m)) + (nk + 2) ^ (1 + ε (nk)) * log (n w_max + 2) *`
`log (n + 2))` instructions with `ε → 0`. -/
theorem proposition_3_6_time : Proposition36Statement := by
  intro hMCF
  obtain ⟨F⟩ := FlowOracle.ofStatement hMCF
  let C₁ : ℝ := (flowCallConst F : ℝ)
  let C₂ : ℝ := (flowCallConst F : ℝ) * 27 + 600
  let C₃ : ℝ := ((flowCallConst F : ℝ) * 124 + 5100) * (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K', ε', hwit⟩ := exists_prop36_time_bound (K := F.K) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    (by positivity) (by positivity) (by positivity) F.tendsto_ε
  refine ⟨SplitCostRoutine.numRegs F, (prop36Code F).program (SplitCostRoutine.outAddr F),
    6 * F.c + 1, K', ε', ⟨by have := F.c_pos; omega,
    Code.isRandFree_program.mpr (isRandFree_prop36Code F), hwit.tendsto, ?_⟩⟩
  intro x hx w hw _
  obtain ⟨out, t_run, ess, hex_list, hcorr, hnd, hsub, hess, htrun⟩ := prop36_exec_input F hx hw
  let ps := splitCostInputNonterminals x
  let essCalls := ps.map (essentialFlowInstance x.adj x.terminals)
  have hps_le : essCalls.length ≤ x.n := by
    simp only [essCalls, List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hess_sz : ∀ I ∈ essCalls, EssentialFlowSize I x.n x.weighted.m x.terminals.length := by
    intro I hI; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hI; exact splitCostInput_essentialFlowSize x v
  have hcall_split := prop36_callTimeBound_sum F x.adj x.terminals ps
  have hov := prop36_overhead_real_le F hx hnd hsub hess
  have htime_real : ((t_run + 1 : ℕ) : ℝ) ≤
      C₁ * ((essCalls.map (timeBound F.K F.ε)).sum +
        timeBound F.K F.ε (splitCostInputInstance x ess)) +
      C₂ * ((x.n : ℝ) + 2) * ((x.n : ℝ) + x.weighted.m + 2) +
      C₃ * ((x.n : ℝ) * x.terminals.length + 2) *
        (Real.log ((x.n : ℝ) * maxWeight x.weighted.terminalSet x.weighted.weight + 2) +
          Real.log ((x.n : ℝ) + 2)) := by
    dsimp only [C₁, C₂, C₃, ps, essCalls] at htrun hcall_split hov ⊢
    push_cast at htrun hov ⊢; linarith
  have hasymp := hwit.bound essCalls (splitCostInputInstance x ess) x.n x.weighted.m
    x.terminals.length (maxWeight x.weighted.terminalSet x.weighted.weight)
    (splitCostInput_n_le_mul_k hx).right (splitCostInput_n_le_mul_k hx).left hps_le hess_sz
    (splitCostInput_splitCostFlowSize hx hnd hsub hess)
  exact ⟨out, t_run + 1, ⟨hex_list, hcorr, htime_real.trans hasymp⟩⟩

end Papers.arxiv_2608_30945
