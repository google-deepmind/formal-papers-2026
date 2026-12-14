/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Essential.Routine
public import Papers.arxiv_2608_30945.RAM.SafeEdge.Criticality
public import Papers.arxiv_2608_30945.RAM.SafeEdge.SplitBridge
public import Papers.arxiv_2608_30945.RAM.SafeEdge.StateOps
public import Papers.arxiv_2608_30945.RAM.SplitCost.FromEss
public import Papers.arxiv_2608_30945.RAM.Step.Dispatch

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2608_30945.Flow.EssentialSpec
import Papers.arxiv_2608_30945.GLW.SafeEdge
import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsCore
import Papers.arxiv_2608_30945.RAM.Essential.NetworkMath
import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath
import Papers.arxiv_2608_30945.RAM.Weighted.InstanceMath

/-!
# Oracle instantiation, flow-size witnesses, and resource bounds for `RAM/SafeEdge/Routine.lean`

This file supplies the pure mathematical bridge needed to package our word-RAM safe-edge routine
as a `RAM.Step.SafeEdgeCallee` satisfying `RAM.Step.SafeEdgeCalleeSpec F`:

1. Instantiates `EssCallee` and `EssCalleeSpec` with `RAM.essentialRoutineCode F`
   (`essCallee F`, `essCalleeCode F`, `essCalleeSpec F`).
2. Shows that the `S.terminals`-ordered essential-terminal list extracted from `essG` agrees
   identically with `flowEssentialOracle F S.adj S.terminals` on `S.nonterminals`, so
   `SplitCostFromEss F` runs on the exact `MinCostFlow.Instance` of `flowSplitAssignmentOracle`.
3. Builds the `ess` and `split` flow-instance lists with their `CompactEssentialFlowSize` and
   `SplitCostFlowSize` witnesses.
4. Proves polynomial frontier bounds (`safeEdgeMemBound_le_poly`,
   `two_pow_splitCost_limbWidth_le_poly`) and the real instruction-count bound
   (`safeEdgeTime_real_le`) matching `RAM.Step.SafeEdgePost`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM MinCostFlow
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.SplitCost
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Wrapping `RAM.essentialRoutineCode F` as an `EssCallee` -/

/-- Natural-number instruction ceiling for one call of `RAM.essentialRoutineCode F`. -/
noncomputable def essTimeNat (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : ℕ :=
  let I := essentialFlowInstance adj ts v
  Nat.ceil ((flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) +
    (essRoutineOverhead adj.length (edgeCount adj) ts.length : ℝ))

/-- Memory footprint bound (including `bitLength` headroom for `Fits`) for one call of
`RAM.essentialRoutineCode F`. -/
@[expose] def essMemNat (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : ℕ :=
  essRoutineFootprint F adj ts v + (essentialFlowInstance adj ts v).bitLength

/-- Computable `EssCallee` carrying `RAM.essentialRoutineCode F` with zero resource fields;
its code and register count are definitionally equal to `essCallee F`. -/
@[expose] def essCalleeCode (F : FlowOracle) : EssCallee where
  regs := essRoutineRegs F
  code := essentialRoutineCode F
  rGraph := EssReg.rG F
  rVertex := EssReg.rV F
  rFr := EssReg.rFr F
  rOut := EssReg.rOut F
  timeBound _ _ _ := 0
  memBound _ _ _ := 0

/-- Full `EssCallee` wrapping `RAM.essentialRoutineCode F` with its exact `essTimeNat` and
`essMemNat` resource bounds. -/
@[expose] noncomputable def essCallee (F : FlowOracle) : EssCallee where
  regs := essRoutineRegs F
  code := essentialRoutineCode F
  rGraph := EssReg.rG F
  rVertex := EssReg.rV F
  rFr := EssReg.rFr F
  rOut := EssReg.rOut F
  timeBound := essTimeNat F
  memBound := essMemNat F

/-- `Criticality.program (essCalleeCode F)` and `Criticality.program (essCallee F)` are identical.
-/
theorem criticality_program_essCalleeCode_eq (F : FlowOracle) :
    Criticality.program (essCalleeCode F) = Criticality.program (essCallee F) := rfl

/-- `essCallee F` satisfies `EssCalleeSpec`. -/
theorem essCalleeSpec (F : FlowOracle) : EssCalleeSpec (essCallee F) where
  isRandFree := isRandFree_essentialRoutineCode F
  rGraph_ne_rVertex := fun h => by
    have hv := congrArg Fin.val h
    simp only [essCallee, EssReg.rG, EssReg.rV, EssReg.reach, ReachReg.rG, ReachReg.rV] at hv
    omega
  rGraph_ne_rFr := fun h => by
    have hv := congrArg Fin.val h
    simp only [essCallee, EssReg.rG, EssReg.rFr, EssReg.reach, ReachReg.rG, ReachReg.rFr] at hv
    omega
  rVertex_ne_rFr := fun h => by
    have hv := congrArg Fin.val h
    simp only [essCallee, EssReg.rV, EssReg.rFr, EssReg.reach, ReachReg.rV, ReachReg.rFr] at hv
    omega
  exec {w g fr adj ts v} x _ hval hv hv_nt hg hg_le hzero hrG hrV hrFr hfit := by
    have hfit_sp : Fits w (fr + essRoutineFootprint F adj ts v) :=
      hfit.of_le (by dsimp only [essCallee, essMemNat]; omega)
    have hfit_bits : Fits w (essentialFlowInstance adj ts v).bitLength :=
      hfit.of_le (by dsimp only [essCallee, essMemNat]; omega)
    obtain ⟨y, T, hex, hpost, hT_le⟩ := essentialRoutineCode_spec F (x := x)
      hg hval hv hv_nt hrG hrV hrFr hg_le hzero hfit_sp hfit_bits
    have hT_nat : T ≤ essTimeNat F adj ts v := by
      have h1 : (T : ℝ) ≤ (essTimeNat F adj ts v : ℝ) := hT_le.trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hfr_ge : fr ≤ y.regs (EssReg.rFr F) := by
      have h1 := hpost.out_ge; have h2 := hpost.fr_eq; omega
    refine ⟨y, outputList y.mem (y.regs (EssReg.rOut F)), hex.mono hT_nat, rfl,
      hpost.out_nodup, hpost.out_subset_ts, hpost.out_mem_iff, hfr_ge,
      hpost.fr_le.trans (by dsimp only [essCallee, essMemNat]; omega), hpost.out_ge,
      le_of_eq hpost.fr_eq.symm, ?_, hpost.zero_tail⟩
    intro a ha
    dsimp only [essCallee] at ha ⊢
    by_cases hlt : a < fr
    · exact hpost.mem_frame a hlt
    · have hge : y.regs (EssReg.rFr F) ≤ a := by omega
      exact (hpost.zero_tail a hge).trans (hzero a (by omega)).symm

/-! ## Agreement between `essG` extraction and `flowEssentialOracle F` -/

/-- A sublist of a duplicate-free list `ts` whose membership matches `p` equals `ts.filter p`. -/
private theorem eq_filter_of_sublist_nodup {α : Type*} {l ts : List α} {p : α → Bool}
    (hsub : l.Sublist ts) (hnd : ts.Nodup)
    (hmem : ∀ x, x ∈ l ↔ x ∈ ts ∧ p x = true) : l = ts.filter p := by
  induction hsub with
  | slnil => rfl
  | cons a hsub' ih =>
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    have ha_f : p a = false := by
      cases hpa : p a with
      | false => rfl
      | true =>
        have ha_mem := (hmem a).mpr ⟨List.mem_cons_self, hpa⟩
        exact absurd (hsub'.subset ha_mem) ha_not
    rw [List.filter_cons_of_neg (by rw [ha_f]; decide)]
    refine ih hnd' fun x => ?_
    constructor
    · intro hx
      have h1 := (hmem x).mp hx
      exact ⟨hsub'.subset hx, h1.right⟩
    · intro ⟨hx, hpx⟩
      exact (hmem x).mpr ⟨List.mem_cons_of_mem a hx, hpx⟩
  | cons_cons a hsub' ih =>
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    have ha_t : p a = true := ((hmem a).mp List.mem_cons_self).right
    rw [List.filter_cons_of_pos ha_t]
    congr 1
    refine ih hnd' fun x => ?_
    constructor
    · intro hx
      have h1 := (hmem x).mp (List.mem_cons_of_mem a hx)
      exact ⟨hsub'.subset hx, h1.right⟩
    · intro ⟨hx, hpx⟩
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      rcases List.mem_cons.mp ((hmem x).mpr ⟨List.mem_cons_of_mem a hx, hpx⟩) with rfl | hx'
      · exact absurd rfl hne
      · exact hx'

/-- For every live non-terminal `v ∈ S.nonterminals`, `flowEssentialOracle F S.adj S.terminals v`
equals `S.terminals.filter (fun t => Algorithm.isEssential S.adj S.terminals t v)`. -/
theorem flowEssentialOracle_eq_essFn (F : FlowOracle) {S : Algorithm.GLWState}
    (hS : IsValidWState S) {v : ℕ} (hv : v ∈ S.nonterminals) :
    flowEssentialOracle F S.adj S.terminals v =
      EssTableToCSR.essFn S.terminals
        (fun u t => Algorithm.isEssential S.adj S.terminals t u) v := by
  have hadj : ∀ row ∈ S.adj, ∀ u ∈ row, u < S.adj.length := fun row hrow u hu =>
    hS.alive_lt u (hS.isLiveAdj.mem_live row hrow u hu)
  have hts_lt : ∀ u ∈ S.terminals, u < S.adj.length := fun u hu =>
    hS.alive_lt u (hS.terminals_subset u hu)
  obtain ⟨hv_al, hv_nt_b⟩ := List.mem_filter.mp hv
  have hv_lt : v < S.adj.length := hS.alive_lt v hv_al
  have hv_nt : v ∉ S.terminals := decide_eq_true_iff.mp hv_nt_b
  have hor := flowEssentialOracle_isEssentialListOracle F
  unfold EssTableToCSR.essFn
  refine eq_filter_of_sublist_nodup (flowEssentialOracle_sublist F S.adj S.terminals v)
    hS.terminals_nodup fun t => ?_
  constructor
  · intro ht
    have ht_ts : t ∈ S.terminals :=
      hor.subset hadj hS.terminals_empty hts_lt hS.terminals_nodup hv_lt hv_nt t ht
    have ht_lt : t < S.adj.length := hts_lt t ht_ts
    have hess := (hor.mem_iff (v := ⟨v, hv_lt⟩) (t := ⟨t, ht_lt⟩)
      hadj hS.terminals_empty hts_lt hS.terminals_nodup hv_nt).mp ht
    exact ⟨ht_ts, (Algorithm.isEssential_iff hadj hS.terminals_empty hts_lt
      ⟨t, ht_lt⟩ ⟨v, hv_lt⟩).mpr hess⟩
  · intro ⟨ht_ts, hess_b⟩
    have ht_lt : t < S.adj.length := hts_lt t ht_ts
    have hess := (Algorithm.isEssential_iff hadj hS.terminals_empty hts_lt
      ⟨t, ht_lt⟩ ⟨v, hv_lt⟩).mp hess_b
    exact (hor.mem_iff (v := ⟨v, hv_lt⟩) (t := ⟨t, ht_lt⟩)
      hadj hS.terminals_empty hts_lt hS.terminals_nodup hv_nt).mpr hess

/-- `splitCostFlowInstance` depends on `ess` only on elements of `ps`. -/
theorem splitCostFlowInstance_congr_ess {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess₁ ess₂ : ℕ → List ℕ} (h : ∀ v ∈ ps, ess₁ v = ess₂ v) :
    splitCostFlowInstance n ps ts caps weight crt ess₁ =
      splitCostFlowInstance n ps ts caps weight crt ess₂ := by
  unfold splitCostFlowInstance
  have hfm : ps.flatMap (fun v => (ess₁ v).map fun t => arc v t (weight v) (crt v t)) =
      ps.flatMap (fun v => (ess₂ v).map fun t => arc v t (weight v) (crt v t)) :=
    List.flatMap_congr fun v hv => by rw [h v hv]
  dsimp only
  rw [hfm]

/-- `splitMatrixOfFlow` depends on `ess` only on elements of `ps`. -/
theorem splitMatrixOfFlow_congr_ess {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess₁ ess₂ : ℕ → List ℕ} (vals : List ℤ)
    (h : ∀ v ∈ ps, ess₁ v = ess₂ v) :
    splitMatrixOfFlow n ps ts caps weight crt ess₁ vals =
      splitMatrixOfFlow n ps ts caps weight crt ess₂ vals := by
  unfold splitMatrixOfFlow
  rw [splitCostFlowInstance_congr_ess h]

/-! ## Extracting `HoldsCapPtrs` and `HoldsWtPtrs` from `HoldsState` -/

/-- A held well-formed state directly supplies `HoldsCapPtrs` for `SplitCostFromEss`. -/
theorem holdsCapPtrs_of_holdsState {mem : ℕ → ℕ} {st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    (hwf : StateWellFormed S) (hS : HoldsState mem st ℓ capE fr S) :
    HoldsCapPtrs mem (capPtrBase st S.adj.length) ℓ fr S.capacities where
  arr_le := by
    have h1 := hwf.terminals_length_le
    have h2 := hwf.capacities_len
    have h3 := hS.state_end_le
    dsimp only [capPtrBase, stateEnd] at h3 ⊢; omega
  at_idx i hi := by
    obtain ⟨hnum, hout⟩ := hS.cap i hi
    refine ⟨hnum, ?_⟩
    have hpos : 0 < (encodeNum ℓ S.capacities[i]).length := by rw [encodeNum_length]; omega
    have hlt := hout.lt_fr (by dsimp only [stateEnd]; omega) hS.state_end_le
      (p := mem (capPtrBase st S.adj.length + i) + (encodeNum ℓ S.capacities[i]).length - 1)
      (by omega)
    omega

/-- A held well-formed state directly supplies `HoldsWtPtrs` for `SplitCostFromEss`. -/
theorem holdsWtPtrs_of_holdsState {mem : ℕ → ℕ} {st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    (hwf : StateWellFormed S) (hS : HoldsState mem st ℓ capE fr S) :
    HoldsWtPtrs mem (wtPtrBase st S.adj.length) S.adj.length ℓ fr S.nonterminals
      (fun v => S.weights.getD v 0) where
  arr_le := by
    have h3 := hS.state_end_le
    dsimp only [wtPtrBase, stateEnd] at h3 ⊢; omega
  at_mem v _ hvlt := by
    have hvw : v < S.weights.length := hwf.weights_len.symm ▸ hvlt
    have hget : S.weights.getD v 0 = S.weights[v]'hvw := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvw, Option.getD_some]
    obtain ⟨hnum, hout⟩ := hS.wt v hvw
    rw [hget]
    refine ⟨hnum, ?_⟩
    have hpos : 0 < (encodeNum ℓ S.weights[v]).length := by rw [encodeNum_length]; omega
    have hlt := hout.lt_fr (by dsimp only [stateEnd]; omega) hS.state_end_le
      (p := mem (wtPtrBase st S.adj.length + v) + (encodeNum ℓ S.weights[v]).length - 1)
      (by omega)
    omega

/-! ## Compact essential flow instances list and size witnesses -/

/-- List of all compacted essential-terminal flow instances for graph `G` and every `G ∖ e`
(`e ∈ E`), matching the exact calls made by `Criticality.program (essCallee F)`. -/
@[expose] def safeEdgeEssCalls (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) :
    List MinCostFlow.Instance :=
  let gCalls := S.nonterminals.map fun v =>
    essentialFlowInstance (compactAdj S.adj S.alive)
      (compactTerminals S.alive S.terminals) (S.alive.idxOf v)
  let delCalls := E.flatMap fun e =>
    S.nonterminals.map fun v =>
      essentialFlowInstance (compactAdj (Algorithm.deleteArc S.adj e.1 e.2) S.alive)
        (compactTerminals S.alive S.terminals) (S.alive.idxOf v)
  gCalls ++ delCalls

/-- Length of `safeEdgeEssCalls S E` is `(E.length + 1) * S.nonterminals.length`. -/
theorem safeEdgeEssCalls_length (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) :
    (safeEdgeEssCalls S E).length = (E.length + 1) * S.nonterminals.length := by
  unfold safeEdgeEssCalls
  simp only [List.length_append, List.length_map, List.length_flatMap]
  have hsum : (E.map fun _ => S.nonterminals.length).sum = E.length * S.nonterminals.length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
  rw [hsum, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Every instance in `safeEdgeEssCalls S E` satisfies `CompactEssentialFlowSize _ I.m`. -/
theorem safeEdgeEssCalls_size {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} (hinv : GLWInv I S)
    (hal : S.alive.length ≤ 2 * I.m) (hk : S.terminals.length ≤ I.m)
    (hm : Algorithm.numEdges S.adj ≤ I.m) :
    ∀ inst ∈ safeEdgeEssCalls S E, CompactEssentialFlowSize inst I.m := by
  intro inst hinst
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  unfold safeEdgeEssCalls at hinst
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hinst
  rcases hinst with ⟨v, _, rfl⟩ | ⟨e, _, v, _, rfl⟩
  · refine compactEssentialFlowSize_of_bounds
      (by rw [compactAdj_length]; exact hal) ?_ (by rw [compactTerminals_length]; exact hk)
    have hec : edgeCount (compactAdj S.adj S.alive) = Algorithm.numEdges S.adj :=
      edgeCount_compactAdj hS.isLiveAdj hS.alive_nodup hS.alive_lt
    exact le_trans (le_of_eq hec) hm
  · exact compactEssentialFlowSize_compactAdj hS.isLiveAdj hS.alive_nodup hS.alive_lt hal hk hm

/-! ## Non-emptiness of `S.terminals` and basic inequalities under `GLWInv` -/

/-- Under `GLWInv I S`, `HasPositiveWeights I`, and `S.alive ≠ []`, `S.terminals` is nonempty. -/
theorem terminals_nonempty_of_alive_nonempty {I : WeightedInstance} {S : Algorithm.GLWState}
    (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (hne : S.alive ≠ []) :
    S.terminals ≠ [] := by
  intro hnil
  obtain ⟨v, rest, hal⟩ := List.exists_cons_of_ne_nil hne
  have hv_al : v ∈ S.alive := by rw [hal]; exact List.mem_cons_self
  have hv_lt : v < I.n := hinv.alive_lt v hv_al
  have hv_nt : v ∉ S.terminals := by rw [hnil]; exact List.not_mem_nil
  have hv_orig_nt : (⟨v, hv_lt⟩ : Fin I.n) ∉ I.terminalSet := fun hm => by
    simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm
    exact hv_nt ((hinv.terminals_iff_orig v hv_al).mpr hm)
  have hw_pos : 0 < I.weight ⟨v, hv_lt⟩ := hpos ⟨v, hv_lt⟩ hv_orig_nt
  obtain ⟨α, hα⟩ := hinv.split_cond
  have hlive_nt : (⟨⟨v, hinv.adj_len.symm ▸ hv_lt⟩, hv_al⟩ :
      {x : Fin S.adj.length // (x : ℕ) ∈ S.alive}) ∉
      liveTerminalSet S.adj S.alive S.terminals := by
    simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv_nt
  have hsum := hα.isSplitAssignment _ hlive_nt
  have hempty : liveTerminalSet S.adj S.alive S.terminals = ∅ := by
    ext x; simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, hnil]; exact List.not_mem_nil
  rw [hempty, Finset.sum_empty] at hsum
  have hw_eq : S.weights.getD (↑↑(⟨⟨v, hinv.adj_len.symm ▸ hv_lt⟩, hv_al⟩ :
      {x : Fin S.adj.length // (x : ℕ) ∈ S.alive})) 0 = I.weight ⟨v, hv_lt⟩ := by
    dsimp only; rw [hinv.weights_eq]; rfl
  rw [hw_eq] at hsum
  omega

/-- Under `GLWInv I S`, `S.terminals.length ≤ I.terminals.length`. -/
theorem glwInv_terminals_le {I : WeightedInstance} {S : Algorithm.GLWState} (hinv : GLWInv I S) :
    S.terminals.length ≤ I.terminals.length :=
  (hinv.terminals_nodup.subperm fun _ ht => hinv.terminals_sub_orig ht).length_le

/-- Under `GLWInv I S`, the live non-terminal weight sum is at most `nontermWeightSum I`. -/
theorem glwInv_liveWeight_le {I : WeightedInstance} {S : Algorithm.GLWState} (hinv : GLWInv I S) :
    (S.nonterminals.map fun v => S.weights.getD v 0).sum ≤ nontermWeightSum I := by
  have hnd1 : S.nonterminals.Nodup := hinv.alive_nodup.filter _
  have hlt1 : ∀ v ∈ S.nonterminals, v < I.n := fun v hv =>
    hinv.alive_lt v (List.mem_filter.mp hv).1
  have hsub : (Finset.univ.filter fun v : Fin I.n => (v : ℕ) ∈ S.nonterminals) ⊆
      Finset.univ.filter (· ∉ I.terminalSet) := by
    intro v hv
    have hvm := (Finset.mem_filter.mp hv).2
    have hval_v : (v : ℕ) ∈ S.alive := (List.mem_filter.mp hvm).1
    have hv_nt : (v : ℕ) ∉ S.terminals := decide_eq_true_eq.mp (List.mem_filter.mp hvm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm
    exact hv_nt ((hinv.terminals_iff_orig v.1 hval_v).mpr hm)
  rw [nontermWeightSum_eq_liveWeight, liveWeight_initialWState_eq_finset_sum]
  rw [← sum_filter_fin_eq_list_map (N := I.n) hnd1 hlt1 (fun v => S.weights.getD v 0)]
  calc ∑ v ∈ Finset.univ.filter (fun v : Fin I.n => (v : ℕ) ∈ S.nonterminals),
        S.weights.getD v.1 0
      = ∑ v ∈ Finset.univ.filter (fun v : Fin I.n => (v : ℕ) ∈ S.nonterminals), I.weight v :=
        Finset.sum_congr rfl fun v _ => by rw [hinv.weights_eq]; rfl
    _ ≤ ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), I.weight v :=
        Finset.sum_le_sum_of_subset hsub

/-- `nontermWeightSum I ≤ I.n * maxWeight I.terminalSet I.weight`
(delegates to `RAM.Weighted.liveWeight_initialWState_le`). -/
theorem nontermWeightSum_le_mul_maxWeight (I : WeightedInstance) :
    nontermWeightSum I ≤ I.n * maxWeight I.terminalSet I.weight :=
  nontermWeightSum_eq_liveWeight I ▸ liveWeight_initialWState_le I

/-! ## Polynomial frontier bounds in `L` -/

/-- Degree `dFr F = 10 * F.c + 5` for the polynomial frontier bound of `safeEdgeCallee F`. -/
@[expose] def safeEdgeDFr (F : FlowOracle) : ℕ :=
  10 * F.c + 5

/-- Constant `cFr = 64` for the polynomial frontier bound of `safeEdgeCallee F`. -/
@[expose] def safeEdgeCFr : ℕ := 64

/-- Total frontier-growth budget across all phases of the safe-edge routine. -/
@[expose] noncomputable def safeEdgeTotalMem (F : FlowOracle) (ℓ : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (ess : ℕ → List ℕ) : ℕ :=
  2 * E.length + critMemBound (essCalleeCode F) S E +
    (essAllMem (essCallee F) S E) +
    PreEncodeRange.memBound E.length + S.adj.length * S.terminals.length +
    (S.nonterminals.length + 1 + S.nonterminals.length * S.terminals.length) +
    SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ S.nonterminals
      (splitCostLiveInstance S (S.criticalityCost E) ess)
      (S.nonterminals.map fun v => S.weights.getD v 0).sum +
    S.nonterminals.length * S.terminals.length

/-- Monotonicity of `(L + 1) ^ a` in the exponent. -/
private theorem pow_le_pow_add (L a b : ℕ) : (L + 1) ^ a ≤ (L + 1) ^ (a + b) :=
  Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_add_right a b)

/-- One compacted essential-terminal call stays within `2 * (L + 1) ^ (10 * F.c + 2)` words. -/
theorem essMemNat_le_poly (F : FlowOracle) {adj' : List (List ℕ)} {ts' : List ℕ} {v L : ℕ}
    (hval : GraphValid adj' ts') (hv : v < adj'.length) (hL : 3 ≤ L)
    (hn : adj'.length ≤ L) (hk : ts'.length ≤ L) (hm : edgeCount adj' ≤ L) :
    essMemNat F adj' ts' v ≤ 2 * (L + 1) ^ (10 * F.c + 2) := by
  set inst := essentialFlowInstance adj' ts' v
  have hIval : inst.IsValid := essentialFlowInstance_isValid hval.adj_lt hval.terminals_lt hv
  have hbl := essentialFlowInstance_bitLength_le hval hv
  have hbl_sq : inst.bitLength ≤ 256 * L ^ 2 := by
    have h1 : adj'.length + edgeCount adj' + ts'.length + 2 ≤ 4 * L := by omega
    have h2 : (adj'.length + edgeCount adj' + ts'.length + 2) ^ 2 ≤ (4 * L) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
    dsimp only [inst]; omega
  have hsz := SplitCost.instance_encode_size_le hIval
  have henc5 : inst.encode.length + inst.encode.foldr max 0 + 2 ≤ 64 * L ^ 5 := by
    have hL3 : 27 ≤ L ^ 3 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
    have hL5 : 27 * L ^ 2 ≤ L ^ 5 := by
      calc 27 * L ^ 2 ≤ L ^ 3 * L ^ 2 := Nat.mul_le_mul_right _ hL3
        _ = L ^ 5 := by ring
    have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    omega
  have hwp : 2 ^ wordSize F.c inst.encode ≤ (L + 1) ^ (10 * F.c) := by
    have h := two_pow_wordSize_le_pow (c := F.c) (d := 5) hL henc5
    simpa only [show F.c * (5 + 5) = 10 * F.c by ring] using h
  have hwp' : 2 ^ wordSize F.c inst.encode ≤ (L + 1) ^ (10 * F.c + 2) :=
    hwp.trans (pow_le_pow_add L _ 2)
  have hrest : 2 * adj'.length + 2 + reachScratchSize adj'.length (edgeCount adj') ts'.length +
      ts'.length + 2 + inst.bitLength ≤ (L + 1) ^ (10 * F.c + 2) := by
    have hlin : 2 * adj'.length + 2 + reachScratchSize adj'.length (edgeCount adj') ts'.length +
        ts'.length + 2 + inst.bitLength ≤ 300 * L ^ 2 := by
      unfold reachScratchSize reachMH reachNH
      have hL2 : 3 * L ≤ L ^ 2 := by
        calc 3 * L ≤ L * L := Nat.mul_le_mul_right L hL
          _ = L ^ 2 := (sq L).symm
      have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
      omega
    have hc : 1 ≤ F.c := F.c_pos
    have h300 : 300 ≤ (L + 1) ^ (10 * F.c) := by
      calc 300 ≤ 4 ^ 10 := by decide
        _ ≤ (L + 1) ^ 10 := Nat.pow_le_pow_left (by omega) 10
        _ ≤ (L + 1) ^ (10 * F.c) := Nat.pow_le_pow_right (by omega) (by omega)
    have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
    calc 2 * adj'.length + 2 + reachScratchSize adj'.length (edgeCount adj') ts'.length +
          ts'.length + 2 + inst.bitLength
        ≤ 300 * L ^ 2 := hlin
      _ ≤ (L + 1) ^ (10 * F.c) * (L + 1) ^ 2 := Nat.mul_le_mul h300 hL2
      _ = (L + 1) ^ (10 * F.c + 2) := (Nat.pow_add _ _ _).symm
  unfold essMemNat essRoutineFootprint
  dsimp only [inst] at hwp' hrest
  omega

/-- Helper: `splitCostLiveInstance` has at most `L ^ 2` arcs when `3 + 3k + 3n + m ≤ L`. -/
private theorem splitCostLiveInstance_m_le_sq {I : WeightedInstance} {S : Algorithm.GLWState}
    {L : ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hinv : GLWInv I S) (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, crt v t ≤ I.n) :
    (splitCostLiveInstance S crt ess).m ≤ L ^ 2 := by
  have hL : 3 ≤ L := by omega
  have hml := (glwInv_splitCostFlowSize hinv hess_nd hess_sub hcrt).m_le
  have hnk : I.n * I.terminals.length ≤ (L / 3) * (L / 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hdiv : 9 * ((L / 3) * (L / 3)) ≤ L ^ 2 := by
    have h3L : 3 * (L / 3) ≤ L := Nat.mul_div_le L 3
    calc 9 * ((L / 3) * (L / 3)) = (3 * (L / 3)) * (3 * (L / 3)) := by ring
      _ ≤ L * L := Nat.mul_le_mul h3L h3L
      _ = L ^ 2 := (sq L).symm
  have hLsq : 3 * L ≤ L ^ 2 := by
    calc 3 * L ≤ L * L := Nat.mul_le_mul_right L hL
      _ = L ^ 2 := (sq L).symm
  omega

/-- Bit-length bound for `splitCostLiveInstance` in terms of an abstract parameter `L` satisfying
`3 + 3 * k + 3 * n + m ≤ L` and `numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2`. -/
theorem splitCost_bitLength_le_poly {I : WeightedInstance} {S : Algorithm.GLWState} {L : ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hinv : GLWInv I S)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, crt v t ≤ I.n) :
    (splitCostLiveInstance S crt ess).bitLength ≤ 16 * L ^ 4 := by
  set inst := splitCostLiveInstance S crt ess
  have hL : 3 ≤ L := by omega
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hinst_val : inst.IsValid := splitCostLiveInstance_isValid hS crt hess_nd hess_sub
  have hW_le : (S.nonterminals.map fun v => S.weights.getD v 0).sum ≤ nontermWeightSum I :=
    glwInv_liveWeight_le hinv
  have hbl := SplitCost.splitCostFlowInstance_bitLength_le (C := I.n) hinst_val hcrt
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hinst_eq : inst = splitCostFlowInstance I.n S.nonterminals S.terminals S.capacities
      (fun v => S.weights.getD v 0) crt ess := by
    dsimp only [inst, splitCostLiveInstance]; rw [hn_eq]
  rw [hn_eq, ← hinst_eq] at hbl
  have hm_le : inst.m ≤ L ^ 2 :=
    splitCostLiveInstance_m_le_sq hinv hL_ge hess_nd hess_sub hcrt
  have hint_n2 : intBits ((I.n : ℤ) + 2) ≤ L := by
    have hlog : Nat.log 2 (I.n + 2) < I.n + 2 := Nat.log_lt_self 2 (by omega)
    have hcast : ((I.n : ℤ) + 2).natAbs = I.n + 2 := by omega
    unfold intBits; rw [hcast]; omega
  have hint_m : intBits (inst.m : ℤ) ≤ L ^ 2 + 2 := by
    have hlog : Nat.log 2 inst.m ≤ inst.m := Nat.log_le_self 2 inst.m
    unfold intBits; simp only [Int.natAbs_natCast]; omega
  have hint_n : intBits (I.n : ℤ) ≤ L :=
    (SplitCost.intBits_mono (by simp only [Int.natAbs_natCast]; omega)).trans hint_n2
  have hint_W : intBits ((S.nonterminals.map fun v => S.weights.getD v 0).sum : ℤ) ≤
      5 * L ^ 2 + 1 := by
    have hb := (SplitCost.numBits_mono (hW_le.trans (Nat.le_succ _))).trans hW_bits
    rw [Lib.intBits_eq_numBits_succ]; simp only [Int.natAbs_natCast]; omega
  have hLsq : 3 * L ≤ L ^ 2 := by
    calc 3 * L ≤ L * L := Nat.mul_le_mul_right L hL
      _ = L ^ 2 := (sq L).symm
  have h1 : 2 * intBits ((I.n : ℤ) + 2) + 2 +
      intBits ((S.nonterminals.map fun v => S.weights.getD v 0).sum : ℤ) + intBits (I.n : ℤ) ≤
      7 * L ^ 2 := by omega
  have h2 : inst.m * (2 * intBits ((I.n : ℤ) + 2) + 2 +
      intBits ((S.nonterminals.map fun v => S.weights.getD v 0).sum : ℤ) + intBits (I.n : ℤ)) ≤
      7 * L ^ 4 := by
    calc inst.m * _ ≤ L ^ 2 * (7 * L ^ 2) := Nat.mul_le_mul hm_le h1
      _ = 7 * L ^ 4 := by ring
  have hsq4 : 9 * L ^ 2 ≤ L ^ 4 := by
    have h9 : 9 ≤ L ^ 2 := by
      calc 9 = 3 * 3 := by decide
        _ ≤ L * L := Nat.mul_le_mul hL hL
        _ = L ^ 2 := (sq L).symm
    calc 9 * L ^ 2 ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ h9
      _ = L ^ 4 := by ring
  omega

/-- `2 ^ inst.limbWidth ≤ safeEdgeCFr * (L + 1) ^ safeEdgeDFr F` for `splitCostLiveInstance`. -/
theorem two_pow_splitCost_limbWidth_le_poly (F : FlowOracle)
    {I : WeightedInstance} {S : Algorithm.GLWState} {L : ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hinv : GLWInv I S)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, crt v t ≤ I.n) :
    2 ^ (splitCostLiveInstance S crt ess).limbWidth ≤
      safeEdgeCFr * (L + 1) ^ safeEdgeDFr F := by
  set inst := splitCostLiveInstance S crt ess
  have hL : 3 ≤ L := by omega
  have hbl := splitCost_bitLength_le_poly hinv hL_ge hW_bits hess_nd hess_sub hcrt
  have hpos : inst.bitLength ≠ 0 := by
    have := SplitCost.splitCostFlowInstance_bitLength_ge S.adj.length S.nonterminals S.terminals
      S.capacities (fun v => S.weights.getD v 0) crt ess
    dsimp only [inst, splitCostLiveInstance]
    omega
  have hpow : 2 ^ inst.limbWidth ≤ 2 * inst.bitLength := by
    unfold MinCostFlow.Instance.limbWidth
    rw [Nat.pow_succ]
    have := Nat.pow_log_le_self 2 hpos
    omega
  have h4 : L ^ 4 ≤ (L + 1) ^ safeEdgeDFr F := by
    calc L ^ 4 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ L) 4
      _ ≤ (L + 1) ^ safeEdgeDFr F :=
          Nat.pow_le_pow_right (Nat.succ_pos L) (by unfold safeEdgeDFr; omega)
  unfold safeEdgeCFr
  dsimp only [inst] at hpow ⊢
  omega

/-- Helper: `S.criticalityCost E v t ≤ I.n` whenever `E.length = S.terminals.length`. -/
private theorem glwInv_crt_le_n {I : WeightedInstance} {S : Algorithm.GLWState} {E : List (ℕ × ℕ)}
    (hinv : GLWInv I S) (hE_len : E.length = S.terminals.length) (v t : ℕ) :
    S.criticalityCost E v t ≤ I.n := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  unfold Algorithm.GLWState.criticalityCost
  have h1 := List.length_filter_le (fun e => Algorithm.isCritical S.adj S.terminals e v t) E
  have hts : S.terminals.length ≤ S.adj.length :=
    RAM.Weighted.length_le_of_nodup_lt hS.terminals_nodup
      (fun u hu => hS.alive_lt u (hS.terminals_subset u hu))
  have := hinv.adj_len; omega

/-- Helper: `essAllMem (essCallee F) S E ≤ 2 * (L + 1) ^ (10 * F.c + 4)`. -/
private theorem essAllMem_le_poly (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {L : ℕ} (hinv : GLWInv I S)
    (hm_le : Algorithm.numEdges S.adj ≤ I.m) (hE_len : E.length = S.terminals.length)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L) :
    essAllMem (essCallee F) S E ≤ 2 * (L + 1) ^ (10 * F.c + 4) := by
  have hL : 3 ≤ L := by omega
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hal_le : S.alive.length ≤ I.n :=
    hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt
  have hnt_le : S.nonterminals.length ≤ I.n := (List.length_filter_le _ _).trans hal_le
  have hess_g : essGraphMem (essCallee F) S.adj S.alive S.terminals S.nonterminals ≤
      S.nonterminals.length * (2 * (L + 1) ^ (10 * F.c + 2)) := by
    unfold essGraphMem
    refine SplitCost.sum_map_le_mul _ _ _ fun v hv => ?_
    have hv_al : v ∈ S.alive := (List.mem_filter.mp hv).left
    have hval := graphValid_compactAdj hS.isLiveAdj hS.terminals_nodup hS.terminals_subset
      hS.terminals_empty
    have hec : edgeCount (compactAdj S.adj S.alive) ≤ L := by
      rw [edgeCount_compactAdj hS.isLiveAdj hS.alive_nodup hS.alive_lt]; omega
    exact essMemNat_le_poly F hval
      (by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv_al)
      hL (by rw [compactAdj_length]; omega) (by rw [compactTerminals_length]; omega) hec
  have hess_del : (E.map fun e => essGraphMem (essCallee F) (Algorithm.deleteArc S.adj e.1 e.2)
      S.alive S.terminals S.nonterminals).sum ≤
      E.length * (S.nonterminals.length * (2 * (L + 1) ^ (10 * F.c + 2))) := by
    refine SplitCost.sum_map_le_mul _ _ _ fun e _ => ?_
    unfold essGraphMem
    refine SplitCost.sum_map_le_mul _ _ _ fun v hv => ?_
    have hv_al : v ∈ S.alive := (List.mem_filter.mp hv).left
    have hval := graphValid_compactAdj (hS.isLiveAdj.deleteArc e.1 e.2) hS.terminals_nodup
      hS.terminals_subset (Algorithm.deleteArc_term_no_out hS.terminals_empty e.1 e.2)
    have hec : edgeCount (compactAdj (Algorithm.deleteArc S.adj e.1 e.2) S.alive) ≤ L := by
      rw [edgeCount_compactAdj (hS.isLiveAdj.deleteArc e.1 e.2) hS.alive_nodup
        (fun u hu => by rw [Algorithm.length_deleteArc]; exact hS.alive_lt u hu)]
      exact (numEdges_deleteArc_le S.adj e.1 e.2).trans (by omega)
    exact essMemNat_le_poly F hval
      (by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv_al)
      hL (by rw [compactAdj_length]; omega) (by rw [compactTerminals_length]; omega) hec
  unfold essAllMem
  have h1 : (E.length + 1) * S.nonterminals.length ≤ (L + 1) ^ 2 := by
    calc (E.length + 1) * S.nonterminals.length ≤ (L + 1) * (L + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (L + 1) ^ 2 := (sq _).symm
  calc essGraphMem (essCallee F) S.adj S.alive S.terminals S.nonterminals +
        (E.map fun e => essGraphMem (essCallee F) (Algorithm.deleteArc S.adj e.1 e.2)
          S.alive S.terminals S.nonterminals).sum
      ≤ (E.length + 1) * (S.nonterminals.length * (2 * (L + 1) ^ (10 * F.c + 2))) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
    _ = 2 * ((E.length + 1) * S.nonterminals.length * (L + 1) ^ (10 * F.c + 2)) := by ring
    _ ≤ 2 * ((L + 1) ^ 2 * (L + 1) ^ (10 * F.c + 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h1)
    _ = 2 * (L + 1) ^ (10 * F.c + 4) := by
        rw [← Nat.pow_add, show 2 + (10 * F.c + 2) = 10 * F.c + 4 by omega]

/-- Helper: `SplitCostFromEss.memBound` stays within `20 * (L + 1) ^ safeEdgeDFr F`. -/
private theorem splitCostMem_le_poly (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {ℓ L : ℕ} {ess : ℕ → List ℕ}
    (hinv : GLWInv I S) (hℓ : 1 ≤ ℓ) (hE_len : E.length = S.terminals.length)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ S.nonterminals
      (splitCostLiveInstance S (S.criticalityCost E) ess)
      (S.nonterminals.map fun v => S.weights.getD v 0).sum ≤
      20 * (L + 1) ^ safeEdgeDFr F := by
  have hL : 3 ≤ L := by omega
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hnt_le : S.nonterminals.length ≤ I.n := (List.length_filter_le _ _).trans
    (hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt)
  have hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, S.criticalityCost E v t ≤ I.n :=
    fun v _ t _ => glwInv_crt_le_n hinv hE_len v t
  set inst := splitCostLiveInstance S (S.criticalityCost E) ess
  set W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
  have hinst_val : inst.IsValid := splitCostLiveInstance_isValid hS _ hess_nd hess_sub
  have hbl := splitCost_bitLength_le_poly hinv hL_ge hW_bits hess_nd hess_sub hcrt
  have henc_sc : inst.encode.length + inst.encode.foldr max 0 + 2 ≤ 64 * L ^ 5 := by
    have hsz := SplitCost.instance_encode_size_le hinst_val
    have h45 : 3 * L ^ 4 ≤ L ^ 5 := by
      calc 3 * L ^ 4 ≤ L * L ^ 4 := Nat.mul_le_mul_right _ hL
        _ = L ^ 5 := by ring
    have h1 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
    dsimp only [inst] at hsz ⊢; omega
  have hwp_sc : 2 ^ wordSize F.c inst.encode ≤ (L + 1) ^ (10 * F.c) := by
    simpa only [show F.c * (5 + 5) = 10 * F.c by ring] using
      two_pow_wordSize_le_pow (c := F.c) (d := 5) hL henc_sc
  have hnd_W : numDigits ℓ W ≤ 5 * L ^ 2 :=
    (SplitCost.numDigits_le_numBits hℓ).trans
      ((SplitCost.numBits_mono ((glwInv_liveWeight_le hinv).trans (Nat.le_succ _))).trans hW_bits)
  have hsc_m : inst.m ≤ L ^ 2 :=
    splitCostLiveInstance_m_le_sq hinv hL_ge hess_nd hess_sub hcrt
  have hL2_p : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
  have hL3_p : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := pow_le_pow_add L 3 1
  have hL2_4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := pow_le_pow_add L 2 2
  have hL1_4 : L + 1 ≤ (L + 1) ^ 4 := by simpa only [pow_one] using pow_le_pow_add L 1 3
  have hL4_d : (L + 1) ^ 4 ≤ (L + 1) ^ safeEdgeDFr F :=
    Nat.pow_le_pow_right (by omega) (by unfold safeEdgeDFr; omega)
  have h10_0 : (L + 1) ^ (10 * F.c) ≤ (L + 1) ^ safeEdgeDFr F :=
    Nat.pow_le_pow_right (by omega) (by unfold safeEdgeDFr; omega)
  have hmul1 : (S.nonterminals.length + 1) * (2 + numDigits ℓ W) ≤ 7 * (L + 1) ^ 3 := by
    have h1 : 2 + numDigits ℓ W ≤ 7 * (L + 1) ^ 2 := by
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega); omega
    calc (S.nonterminals.length + 1) * (2 + numDigits ℓ W)
        ≤ (L + 1) * (7 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h1
      _ = 7 * (L + 1) ^ 3 := by ring
  have hnk : S.adj.length * S.terminals.length ≤ (L + 1) ^ 2 := by
    calc S.adj.length * S.terminals.length ≤ (L + 1) * (L + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (L + 1) ^ 2 := (sq _).symm
  unfold SplitCostFromEss.memBound; omega

/-- Helper: `critMemBound (essCalleeCode F) S E ≤ 12 * (L + 1) ^ 4`. -/
private theorem critCodeMem_le_poly (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {L : ℕ} (hinv : GLWInv I S)
    (hm_le : Algorithm.numEdges S.adj ≤ I.m) (hE_len : E.length = S.terminals.length)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L) :
    critMemBound (essCalleeCode F) S E ≤ 12 * (L + 1) ^ 4 := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hal_le : S.alive.length ≤ I.n :=
    hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt
  have hnt_le : S.nonterminals.length ≤ I.n := (List.length_filter_le _ _).trans hal_le
  unfold critMemBound essAllMem essGraphMem essCalleeCode graphSize
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
  have hgs : 4 + S.terminals.length + 2 * S.alive.length +
      Algorithm.numEdges S.adj ≤ 4 * (L + 1) := by omega
  have h1 : (E.length + 1) * (4 + S.terminals.length + 2 * S.alive.length +
      Algorithm.numEdges S.adj) ≤ 4 * (L + 1) ^ 2 := by
    calc _ ≤ (L + 1) * (4 * (L + 1)) := Nat.mul_le_mul (by omega) hgs
      _ = 4 * (L + 1) ^ 2 := by ring
  have h2 : (E.length + 2) * (S.nonterminals.length * S.terminals.length) ≤ 2 * (L + 1) ^ 3 := by
    have hntk : S.nonterminals.length * S.terminals.length ≤ (L + 1) ^ 2 := by
      calc _ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (L + 1) ^ 2 := (sq _).symm
    calc _ ≤ (2 * (L + 1)) * (L + 1) ^ 2 := Nat.mul_le_mul (by omega) hntk
      _ = 2 * (L + 1) ^ 3 := by ring
  have hL3_4 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := pow_le_pow_add L 3 1
  have hL2_4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := pow_le_pow_add L 2 2
  have hL1_4 : L + 1 ≤ (L + 1) ^ 4 := by simpa only [pow_one] using pow_le_pow_add L 1 3
  have hgs_eq : 4 + S.terminals.length + S.alive.length + (S.alive.length + 1) +
      Algorithm.numEdges S.adj =
      4 + S.terminals.length + 2 * S.alive.length + Algorithm.numEdges S.adj + 1 := by omega
  have h1' : (E.length + 1) * (4 + S.terminals.length + S.alive.length + (S.alive.length + 1) +
      Algorithm.numEdges S.adj) ≤ 5 * (L + 1) ^ 2 := by
    rw [hgs_eq, Nat.mul_add, Nat.mul_one]
    have : E.length + 1 ≤ (L + 1) ^ 2 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (by omega : 1 ≤ 2)
      simp only [pow_one] at this; omega
    omega
  omega

/-- Total frontier growth across all phases of the safe-edge routine stays within
`safeEdgeCFr * (L + 1) ^ safeEdgeDFr F`. -/
theorem safeEdgeTotalMem_le_poly (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {ℓ L : ℕ} {ess : ℕ → List ℕ}
    (hinv : GLWInv I S) (hℓ : 1 ≤ ℓ)
    (hm_le : Algorithm.numEdges S.adj ≤ I.m)
    (hE_len : E.length = S.terminals.length)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    safeEdgeTotalMem F ℓ S E ess ≤ safeEdgeCFr * (L + 1) ^ safeEdgeDFr F := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hnt_le : S.nonterminals.length ≤ I.n := (List.length_filter_le _ _).trans
    (hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt)
  have hess_all := essAllMem_le_poly F hinv hm_le hE_len hL_ge
  have hsc_mem := splitCostMem_le_poly F hinv hℓ hE_len hL_ge hW_bits hess_nd hess_sub
  have hcrit_code := critCodeMem_le_poly F hinv hm_le hE_len hL_ge
  have hL4_d : (L + 1) ^ 4 ≤ (L + 1) ^ safeEdgeDFr F :=
    Nat.pow_le_pow_right (by omega) (by unfold safeEdgeDFr; omega)
  have h10_4 : (L + 1) ^ (10 * F.c + 4) ≤ (L + 1) ^ safeEdgeDFr F :=
    Nat.pow_le_pow_right (by omega) (by unfold safeEdgeDFr; omega)
  have hL2_4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := pow_le_pow_add L 2 2
  have hL1_4 : L + 1 ≤ (L + 1) ^ 4 := by simpa only [pow_one] using pow_le_pow_add L 1 3
  have hpe : PreEncodeRange.memBound E.length ≤ 4 * (L + 1) ^ 2 := by
    unfold PreEncodeRange.memBound
    have hlog : Nat.log 2 E.length ≤ E.length := Nat.log_le_self 2 E.length
    calc (E.length + 1) * (Nat.log 2 E.length + 4)
        ≤ (L + 1) * (4 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (L + 1) ^ 2 := by ring
  have hnk : S.adj.length * S.terminals.length ≤ (L + 1) ^ 2 := by
    calc _ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L + 1) ^ 2 := (sq _).symm
  have hntk : S.nonterminals.length * S.terminals.length ≤ (L + 1) ^ 2 := by
    calc _ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L + 1) ^ 2 := (sq _).symm
  unfold safeEdgeTotalMem safeEdgeCFr; omega

/-! ## Real instruction-count bound matching `SafeEdgePost.time_le` -/

/-- Real-valued constant factor `cTime` for `safeEdgeCallee F`. -/
@[expose] def safeEdgeCTime (F : FlowOracle) : ℕ :=
  10000 * (flowCallConst F + 1)

/-- Elementary bound `(Nat.log 2 a : ℝ) ≤ 2 * Real.log (a + 2)`. -/
private theorem nat_log_le_two_real_log (a : ℕ) :
    ((Nat.log 2 a : ℕ) : ℝ) ≤ 2 * Real.log ((a : ℝ) + 2) := by
  by_cases ha : a = 0
  · subst ha
    have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]; linarith
  · have hpow : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) + 2 := by
      have h1 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha
      have h2 : (2 ^ Nat.log 2 a : ℕ) ≤ a + 2 := by omega
      exact_mod_cast h2
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : (1 : ℝ) < Real.log 4 := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hnn : (0 : ℝ) ≤ (Nat.log 2 a : ℕ) := Nat.cast_nonneg _
    nlinarith

/-- Elementary bound `(numBits a : ℝ) ≤ 2 * Real.log (a + 2) + 1`. -/
private theorem numBits_le_real_log (a : ℕ) :
    (numBits a : ℝ) ≤ 2 * Real.log ((a : ℝ) + 2) + 1 := by
  have h := nat_log_le_two_real_log a
  unfold numBits
  push_cast
  linarith

/-- Elementary bound `(intBits (a : ℤ) : ℝ) ≤ 2 * Real.log (a + 2) + 2`. -/
private theorem intBits_nat_le_real_log (a : ℕ) :
    (intBits (a : ℤ) : ℝ) ≤ 2 * Real.log ((a : ℝ) + 2) + 2 := by
  have h := numBits_le_real_log a
  rw [Lib.intBits_eq_numBits_succ]
  simp only [Int.natAbs_natCast]
  push_cast
  linarith

/-- Helper: `1 ≤ 2 * Real.log (a + 2)` for every `a : ℕ`. -/
private theorem one_le_two_real_log (a : ℕ) :
    (1 : ℝ) ≤ 2 * Real.log ((a : ℝ) + 2) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hle : Real.log 2 ≤ Real.log ((a : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a])
  linarith

/-- Real upper bound on `essTimeNat F` for one compacted graph call. -/
private theorem essTimeNat_real_le (F : FlowOracle) {adj' : List (List ℕ)} {ts' : List ℕ}
    {v m : ℕ} (hval : GraphValid adj' ts') (hv : v < adj'.length)
    (hn : adj'.length ≤ 2 * m) (hk : ts'.length ≤ m) (hm : edgeCount adj' ≤ m) :
    let inst := essentialFlowInstance adj' ts' v
    (essTimeNat F adj' ts' v : ℝ) ≤
      (flowCallConst F : ℝ) * timeBound F.K F.ε inst +
      (45 * (flowCallConst F : ℝ) + 843) * ((m : ℝ) + 2) := by
  intro inst
  have hIval : inst.IsValid := essentialFlowInstance_isValid hval.adj_lt hval.terminals_lt hv
  obtain ⟨t_f, ht_f⟩ := F.answer_spec hIval
  have htb_nn : 0 ≤ timeBound F.K F.ε inst := (Nat.cast_nonneg t_f).trans ht_f.time_le
  have hR_nn : 0 ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε inst + inst.encode.length + 1) +
      (essRoutineOverhead adj'.length (edgeCount adj') ts'.length : ℝ) := by positivity
  have hceil : (essTimeNat F adj' ts' v : ℝ) ≤
      (flowCallConst F : ℝ) * (timeBound F.K F.ε inst + inst.encode.length + 1) +
        (essRoutineOverhead adj'.length (edgeCount adj') ts'.length : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hR_nn)
  have henc : inst.encode.length + 1 ≤ 45 * (m + 2) := by
    have h1 := essentialFlowInstance_encode_length adj' ts' v
    dsimp only [inst]; omega
  have hov : essRoutineOverhead adj'.length (edgeCount adj') ts'.length + 1 ≤ 843 * (m + 2) := by
    unfold essRoutineOverhead; omega
  have hencR : (inst.encode.length : ℝ) + 1 ≤ 45 * ((m : ℝ) + 2) := by exact_mod_cast henc
  have hovR : (essRoutineOverhead adj'.length (edgeCount adj') ts'.length : ℝ) + 1 ≤
      843 * ((m : ℝ) + 2) := by exact_mod_cast hov
  have hfc : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hprod : (flowCallConst F : ℝ) * ((inst.encode.length : ℝ) + 1) ≤
      (flowCallConst F : ℝ) * (45 * ((m : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_left hencR hfc
  linarith

/-- Helper: sum of `essTimeNat F` over a list `nt ⊆ S.alive` on a single compacted graph. -/
private theorem essGraphTime_real_le (F : FlowOracle) {adj : List (List ℕ)}
    {alive ts nt : List ℕ} {m : ℕ}
    (hval : GraphValid (compactAdj adj alive) (compactTerminals alive ts))
    (hal : alive.length ≤ 2 * m) (hk : ts.length ≤ m)
    (hec : edgeCount (compactAdj adj alive) ≤ m) (hnt : ∀ v ∈ nt, v ∈ alive) :
    (essGraphTime (essCallee F) adj alive ts nt : ℝ) ≤
      (flowCallConst F : ℝ) * ((nt.map fun v =>
        timeBound F.K F.ε (essentialFlowInstance (compactAdj adj alive)
          (compactTerminals alive ts) (alive.idxOf v))).sum) +
      (nt.length : ℝ) * ((45 * (flowCallConst F : ℝ) + 843) * ((m : ℝ) + 2)) := by
  induction nt with
  | nil =>
    simp only [essGraphTime, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, le_rfl]
  | cons v vs ih =>
    have hv_al : v ∈ alive := hnt v List.mem_cons_self
    have hv_lt : alive.idxOf v < (compactAdj adj alive).length := by
      rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv_al
    have h1 := essTimeNat_real_le F hval hv_lt (by rw [compactAdj_length]; exact hal)
      (by rw [compactTerminals_length]; exact hk) hec
    have h2 := ih fun u hu => hnt u (List.mem_cons_of_mem v hu)
    unfold essGraphTime at h2 ⊢
    dsimp only [essCallee] at h2 ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Helper: sum of `essGraphTime` over a list of edge deletions `es`. -/
private theorem essDelTime_real_le (F : FlowOracle) {S : Algorithm.GLWState} {m : ℕ}
    (hS : IsValidWState S) (hal : S.alive.length ≤ 2 * m) (hk : S.terminals.length ≤ m)
    (hm : Algorithm.numEdges S.adj ≤ m) (es : List (ℕ × ℕ)) :
    ((es.map fun e => essGraphTime (essCallee F) (Algorithm.deleteArc S.adj e.1 e.2)
        S.alive S.terminals S.nonterminals).sum : ℝ) ≤
      (flowCallConst F : ℝ) * (((es.flatMap fun e => S.nonterminals.map fun v =>
        essentialFlowInstance (compactAdj (Algorithm.deleteArc S.adj e.1 e.2) S.alive)
          (compactTerminals S.alive S.terminals) (S.alive.idxOf v)).map
        (timeBound F.K F.ε)).sum) +
      (es.length : ℝ) * ((S.nonterminals.length : ℝ) *
        ((45 * (flowCallConst F : ℝ) + 843) * ((m : ℝ) + 2))) := by
  have hnt_sub : ∀ v ∈ S.nonterminals, v ∈ S.alive := fun v hv => (List.mem_filter.mp hv).left
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.flatMap_nil, List.length_nil, Nat.cast_zero,
      mul_zero, zero_mul, add_zero, le_rfl]
  | cons e rest ih =>
    have hval := graphValid_compactAdj (hS.isLiveAdj.deleteArc e.1 e.2) hS.terminals_nodup
      hS.terminals_subset (Algorithm.deleteArc_term_no_out hS.terminals_empty e.1 e.2)
    have hec : edgeCount (compactAdj (Algorithm.deleteArc S.adj e.1 e.2) S.alive) ≤ m := by
      rw [edgeCount_compactAdj (hS.isLiveAdj.deleteArc e.1 e.2) hS.alive_nodup
        (fun u hu => by rw [Algorithm.length_deleteArc]; exact hS.alive_lt u hu)]
      exact (numEdges_deleteArc_le S.adj e.1 e.2).trans hm
    have he := essGraphTime_real_le F hval hal hk hec hnt_sub
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-- Sum of `essTimeNat F` over all calls in `essAllTime (essCallee F) S E`. -/
theorem essAllTime_real_le (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} (hinv : GLWInv I S)
    (hal : S.alive.length ≤ 2 * I.m) (hk : S.terminals.length ≤ I.m)
    (hm : Algorithm.numEdges S.adj ≤ I.m) (hE_len : E.length = S.terminals.length) :
    (essAllTime (essCallee F) S E : ℝ) ≤
      (flowCallConst F : ℝ) * ((safeEdgeEssCalls S E).map (timeBound F.K F.ε)).sum +
      (45 * (flowCallConst F : ℝ) + 843) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hnt_sub : ∀ v ∈ S.nonterminals, v ∈ S.alive := fun v hv => (List.mem_filter.mp hv).left
  have hG : (essGraphTime (essCallee F) S.adj S.alive S.terminals S.nonterminals : ℝ) ≤
      (flowCallConst F : ℝ) * ((S.nonterminals.map fun v =>
        timeBound F.K F.ε (essentialFlowInstance (compactAdj S.adj S.alive)
          (compactTerminals S.alive S.terminals) (S.alive.idxOf v))).sum) +
      (S.nonterminals.length : ℝ) * ((45 * (flowCallConst F : ℝ) + 843) * ((I.m : ℝ) + 2)) := by
    have hval := graphValid_compactAdj hS.isLiveAdj hS.terminals_nodup hS.terminals_subset
      hS.terminals_empty
    have hec : edgeCount (compactAdj S.adj S.alive) ≤ I.m := by
      rw [edgeCount_compactAdj hS.isLiveAdj hS.alive_nodup hS.alive_lt]; exact hm
    exact essGraphTime_real_le F hval hal hk hec hnt_sub
  have hD := essDelTime_real_le F hS hal hk hm E
  have hmap_all : ((safeEdgeEssCalls S E).map (timeBound F.K F.ε)).sum =
      (S.nonterminals.map fun v => timeBound F.K F.ε (essentialFlowInstance
        (compactAdj S.adj S.alive) (compactTerminals S.alive S.terminals) (S.alive.idxOf v))).sum +
      ((E.flatMap fun e => S.nonterminals.map fun v =>
        essentialFlowInstance (compactAdj (Algorithm.deleteArc S.adj e.1 e.2) S.alive)
          (compactTerminals S.alive S.terminals) (S.alive.idxOf v)).map
        (timeBound F.K F.ε)).sum := by
    unfold safeEdgeEssCalls
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have hcnt : ((E.length : ℝ) + 1) * (S.nonterminals.length : ℝ) ≤
      ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) := by
    have h1 : E.length + 1 ≤ I.terminals.length + 1 := by have := glwInv_terminals_le hinv; omega
    have h2 : S.nonterminals.length ≤ I.n + 1 := by
      have := RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt
      have hnt : S.nonterminals.length ≤ S.alive.length := List.length_filter_le _ _
      have := hinv.adj_len; omega
    exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (Nat.mul_comm _ _)
  have hprod := mul_le_mul_of_nonneg_right hcnt
    (by positivity : (0 : ℝ) ≤ (45 * (flowCallConst F : ℝ) + 843) * ((I.m : ℝ) + 2))
  unfold essAllTime; rw [Nat.cast_add, hmap_all]; linarith

/-- Helper: real logarithmic bounds on the four `intBits` terms of `splitCostLiveInstance`. -/
private theorem splitCost_intBits_real_le {n k m wMax W : ℕ}
    (hk_le_n : k ≤ n) (hm_le : m ≤ 3 * (n * k)) (hW_le : W ≤ n * wMax) :
    let lgW := Real.log ((n : ℝ) * wMax + 2); let lgN := Real.log ((n : ℝ) + 2)
    (intBits ((n : ℤ) + 2) : ℝ) ≤ 8 * lgN ∧ (intBits (n : ℤ) : ℝ) ≤ 6 * lgN ∧
    (intBits (W : ℤ) : ℝ) ≤ 6 * lgW ∧ (intBits (m : ℤ) : ℝ) ≤ 12 * lgN := by
  intro lgW lgN
  have hL1 : (1 : ℝ) ≤ 2 * lgN := one_le_two_real_log n
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := intBits_nat_le_real_log (n + 2)
    have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
    have hLn2 : Real.log ((n : ℝ) + 2 + 2) ≤ 2 * lgN := by
      have hsq : ((n : ℝ) + 2) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc Real.log ((n : ℝ) + 2 + 2) ≤ Real.log (((n : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * lgN := by dsimp only [lgN]; rw [Real.log_pow]; norm_num
    rw [hcast] at h1; push_cast at h1; linarith
  · have := intBits_nat_le_real_log n; linarith
  · have h1 := intBits_nat_le_real_log W
    have h2 : Real.log ((W : ℝ) + 2) ≤ lgW :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hW_le 2)
    have h3 : (1 : ℝ) ≤ 2 * lgW := by
      simpa only [Nat.cast_mul] using one_le_two_real_log (n * wMax)
    linarith
  · have hm_sq : m + 2 ≤ (n + 2) ^ 4 := by
      have h1 : n * k ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 4 ≤ (n + 2) * (n + 2) :=
        Nat.mul_le_mul (by omega : 2 ≤ n + 2) (by omega : 2 ≤ n + 2)
      have h3 : 4 * ((n + 2) * (n + 2)) ≤ (n + 2) ^ 4 := by
        calc 4 * ((n + 2) * (n + 2)) ≤ ((n + 2) * (n + 2)) * ((n + 2) * (n + 2)) :=
              Nat.mul_le_mul_right _ h2
          _ = (n + 2) ^ 4 := by ring
      omega
    have h1 := intBits_nat_le_real_log m
    have hlog : Real.log ((m : ℝ) + 2) ≤ 4 * lgN := by
      calc Real.log ((m : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) ^ 4) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hm_sq)
        _ = 4 * lgN := by dsimp only [lgN]; rw [Real.log_pow]; norm_num
    linarith

/-- Helper: real bound on `inst.bitLength` for the live split-cost instance. -/
private theorem splitCost_bitLength_real_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {ess : ℕ → List ℕ}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hne : S.alive ≠ []) (hE_len : E.length = S.terminals.length)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    (inst.bitLength : ℝ) ≤
      90 * (((I.n : ℝ) * I.terminals.length + 2) *
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
          Real.log ((I.n : ℝ) + 2))) +
      2 * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) := by
  intro inst
  set n := I.n; set k := I.terminals.length; set wMax := maxWeight I.terminalSet I.weight
  set W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
  set lgW := Real.log ((n : ℝ) * wMax + 2); set lgN := Real.log ((n : ℝ) + 2)
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hk_le : S.terminals.length ≤ k := glwInv_terminals_le hinv
  have hk_pos : 1 ≤ k := by
    have hT_ne := terminals_nonempty_of_alive_nonempty hpos hinv hne
    cases h : S.terminals with
    | nil => exact absurd h hT_ne
    | cons _ _ => simp only [h, List.length_cons] at hk_le; omega
  have hk_le_n : k ≤ n := weightedInstance_k_le_n hval
  have hn_eq : S.adj.length = n := hinv.adj_len
  have hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, S.criticalityCost E v t ≤ n :=
    fun v _ t _ => glwInv_crt_le_n hinv hE_len v t
  have hinst_val : inst.IsValid := splitCostLiveInstance_isValid hS _ hess_nd hess_sub
  have hm_le : inst.m ≤ 3 * (n * k) := by
    have := (glwInv_splitCostFlowSize hinv hess_nd hess_sub hcrt).m_le
    have := Nat.le_mul_of_pos_right n (by omega : 0 < k); dsimp only [inst, n, k] at *; omega
  have hW_le : W ≤ n * wMax :=
    (glwInv_liveWeight_le hinv).trans (nontermWeightSum_le_mul_maxWeight I)
  have hL1 : (1 : ℝ) ≤ 2 * lgN := one_le_two_real_log n
  have hLW_pos : 0 ≤ lgW := by
    have := one_le_two_real_log (n * wMax); push_cast at this; linarith
  have hLn_pos : 0 ≤ lgN := by linarith
  obtain ⟨hint_n2, hint_n, hint_W, hint_m⟩ := splitCost_intBits_real_le hk_le_n hm_le hW_le
  have hbl := SplitCost.splitCostFlowInstance_bitLength_le (C := n) hinst_val hcrt
  have hinst_eq : inst = splitCostFlowInstance n S.nonterminals S.terminals S.capacities
      (fun v => S.weights.getD v 0) (S.criticalityCost E) ess := by
    dsimp only [inst, splitCostLiveInstance]; rw [hn_eq]
  rw [hn_eq, ← hinst_eq] at hbl
  have hblR : (inst.bitLength : ℝ) ≤ (intBits ((n : ℤ) + 2) : ℝ) + (intBits (inst.m : ℤ) : ℝ) +
      (inst.m : ℝ) * (2 * (intBits ((n : ℤ) + 2) : ℝ) + 2 + (intBits (W : ℤ) : ℝ) +
        (intBits (n : ℤ) : ℝ)) + 2 * (n : ℝ) + 2 * (intBits (W : ℤ) : ℝ) := by exact_mod_cast hbl
  have hmul1 : (inst.m : ℝ) * (2 * (intBits ((n : ℤ) + 2) : ℝ) + 2 + (intBits (W : ℤ) : ℝ) +
      (intBits (n : ℤ) : ℝ)) ≤ 78 * ((n : ℝ) * k * (lgW + lgN)) := by
    have h1 := mul_le_mul (by exact_mod_cast hm_le : (inst.m : ℝ) ≤ 3 * ((n : ℝ) * k))
      (by linarith : 2 * (intBits ((n : ℤ) + 2) : ℝ) + 2 + (intBits (W : ℤ) : ℝ) +
        (intBits (n : ℤ) : ℝ) ≤ 26 * (lgW + lgN)) (by positivity) (by positivity)
    linarith
  have hn_A : (n : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((I.m : ℝ) + 2) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : n ≤ n + 1) (by omega : 1 ≤ k + 1))
      (by omega : 1 ≤ I.m + 2)
    exact_mod_cast (by omega : n ≤ (n + 1) * (k + 1) * (I.m + 2))
  have hB_exp : 90 * (((n : ℝ) * k + 2) * (lgW + lgN)) =
      90 * ((n : ℝ) * k * (lgW + lgN)) + 180 * (lgW + lgN) := by ring
  have hnk_nn : (0 : ℝ) ≤ (n : ℝ) * k * (lgW + lgN) := by positivity
  linarith

/-- Helper: bounds the digit-count product term inside `SplitCostFromEss.overheadTime`. -/
private theorem splitCost_numDigits_mul_real_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {ℓ : ℕ} (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hne : S.alive ≠ []) (hℓ : 1 ≤ ℓ) :
    let W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
    (numDigits ℓ W : ℝ) * (13 * (S.terminals.length : ℝ) +
        21 * (S.nonterminals.length : ℝ) + 7) ≤
      140 * (((I.n : ℝ) * I.terminals.length + 2) *
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
          Real.log ((I.n : ℝ) + 2))) := by
  intro W
  set n := I.n; set k := I.terminals.length; set wMax := maxWeight I.terminalSet I.weight
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hk_le : S.terminals.length ≤ k := glwInv_terminals_le hinv
  have hk_pos : 1 ≤ k := by
    have hT_ne := terminals_nonempty_of_alive_nonempty hpos hinv hne
    cases h : S.terminals with
    | nil => exact absurd h hT_ne
    | cons _ _ => simp only [h, List.length_cons] at hk_le; omega
  have hk_le_n : k ≤ n := weightedInstance_k_le_n hval
  have hn_eq : S.adj.length = n := hinv.adj_len
  have hnt_le : S.nonterminals.length ≤ n := (List.length_filter_le _ _).trans
    (hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt)
  have hW_le : W ≤ n * wMax :=
    (glwInv_liveWeight_le hinv).trans (nontermWeightSum_le_mul_maxWeight I)
  have hLW_pos : 0 ≤ Real.log ((n : ℝ) * wMax + 2) := by
    have := one_le_two_real_log (n * wMax); push_cast at this; linarith
  have hLn_pos : 0 ≤ Real.log ((n : ℝ) + 2) := by have := one_le_two_real_log n; linarith
  have hnd_W : (numDigits ℓ W : ℝ) ≤ 4 * Real.log ((n : ℝ) * wMax + 2) := by
    have h1 : (numDigits ℓ W : ℝ) ≤ (numBits W : ℝ) :=
      Nat.cast_le.mpr (SplitCost.numDigits_le_numBits hℓ)
    have h2 := numBits_le_real_log W
    have h3 : Real.log ((W : ℝ) + 2) ≤ Real.log ((n : ℝ) * wMax + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hW_le 2)
    have h4 : (1 : ℝ) ≤ 2 * Real.log ((n : ℝ) * wMax + 2) := by
      simpa only [Nat.cast_mul] using one_le_two_real_log (n * wMax)
    linarith
  have hsum : 13 * (S.terminals.length : ℝ) + 21 * (S.nonterminals.length : ℝ) + 7 ≤
      35 * ((n : ℝ) * k + 2) := by
    have h1 : (n : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
    have h2 : (k : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.le_mul_of_pos_left k (by omega)
    have hSk : (S.terminals.length : ℝ) ≤ k := Nat.cast_le.mpr hk_le
    have hSnt : (S.nonterminals.length : ℝ) ≤ n := Nat.cast_le.mpr hnt_le; linarith
  have hprod := mul_le_mul hnd_W hsum (by positivity) (by positivity)
  have hB_ge := mul_le_mul_of_nonneg_left (a := (n : ℝ) * k + 2)
    (show Real.log ((n : ℝ) * wMax + 2) ≤
      Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2) by linarith) (by positivity)
  linarith

/-- Helper: real bound on `SplitCostFromEss.overheadTime`. -/
private theorem splitCost_overheadTerm_real_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {ℓ : ℕ} {ess : ℕ → List ℕ}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (hne : S.alive ≠ [])
    (hℓ : 1 ≤ ℓ) (hE_len : E.length = S.terminals.length)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    let W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
    (SplitCostFromEss.overheadTime S.adj.length S.terminals.length ℓ S.nonterminals inst W : ℝ) ≤
      7500 * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) := by
  intro inst W
  set n := I.n; set k := I.terminals.length; set m := I.m
  set wMax := maxWeight I.terminalSet I.weight
  set A : ℝ := ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2)
  set B : ℝ := ((n : ℝ) * k + 2) * (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2))
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hk_le : S.terminals.length ≤ k := glwInv_terminals_le hinv
  have hk_pos : 1 ≤ k := by
    have hT_ne := terminals_nonempty_of_alive_nonempty hpos hinv hne
    cases h : S.terminals with
    | nil => exact absurd h hT_ne
    | cons _ _ => simp only [h, List.length_cons] at hk_le; omega
  have hn_eq : S.adj.length = n := hinv.adj_len
  have hnt_le : S.nonterminals.length ≤ n := (List.length_filter_le _ _).trans
    (hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt)
  have hm_le : inst.m ≤ 3 * (n * k) := by
    have := weightedInstance_k_le_n hval
    have := (glwInv_splitCostFlowSize hinv hess_nd hess_sub
      (fun v _ t _ => glwInv_crt_le_n hinv hE_len v t)).m_le
    have := Nat.le_mul_of_pos_right n (by omega : 0 < k); dsimp only [inst, n, k] at *; omega
  have hbl_real : (inst.bitLength : ℝ) ≤ 90 * B + 2 * A :=
    splitCost_bitLength_real_le hval hpos hinv hne hE_len hess_nd hess_sub
  have hnd_mul : (numDigits ℓ W : ℝ) * (13 * (S.terminals.length : ℝ) +
      21 * (S.nonterminals.length : ℝ) + 7) ≤ 140 * B :=
    splitCost_numDigits_mul_real_le hval hpos hinv hne hℓ
  have hA_nat : ∀ a b : ℕ, a ≤ n + 1 → b ≤ k + 1 → a * b ≤ (n + 1) * (k + 1) * (m + 2) :=
    fun _ _ ha hb => by
      have := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (by omega : 1 ≤ m + 2); omega
  have h1_A : (1 : ℝ) ≤ A := by
    have := hA_nat 1 1 (by omega) (by omega); dsimp only [A]; exact_mod_cast (by omega : 1 ≤ _)
  have hn_A : (n : ℝ) ≤ A := by
    have := hA_nat n 1 (by omega) (by omega); dsimp only [A]; exact_mod_cast (by omega : n ≤ _)
  have hk_A : (k : ℝ) ≤ A := by
    have := hA_nat 1 k (by omega) (by omega); dsimp only [A]; exact_mod_cast (by omega : k ≤ _)
  have hnk_A : (n : ℝ) * k ≤ A := by
    have := hA_nat n k (by omega) (by omega); dsimp only [A]; exact_mod_cast this
  have hSn : (S.adj.length : ℝ) = n := by exact_mod_cast hn_eq
  have hSk : (S.terminals.length : ℝ) ≤ k := Nat.cast_le.mpr hk_le
  have hSnt : (S.nonterminals.length : ℝ) ≤ n := Nat.cast_le.mpr hnt_le
  have hSntk : (S.terminals.length : ℝ) * (S.nonterminals.length : ℝ) ≤ (n : ℝ) * k := by
    have := Nat.mul_le_mul hk_le hnt_le; rw [Nat.mul_comm k n] at this; exact_mod_cast this
  have hm_A : (inst.m : ℝ) ≤ 3 * A := by
    have hmR : (inst.m : ℝ) ≤ 3 * ((n : ℝ) * k) := by exact_mod_cast hm_le
    linarith
  unfold SplitCostFromEss.overheadTime; push_cast; rw [hSn]; linarith

/-- Real bound on the non-flow overhead of `SplitCostFromEss F` (including `I_sc.encode.length`).
-/
theorem splitCostOverhead_real_le (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {ℓ : ℕ} {ess : ℕ → List ℕ}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hne : S.alive ≠ []) (hℓ : 1 ≤ ℓ)
    (hE_len : E.length = S.terminals.length)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    let W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
    (SplitCostFromEss.overheadTime S.adj.length S.terminals.length ℓ S.nonterminals inst W : ℝ) +
      (flowCallConst F : ℝ) * ((inst.encode.length : ℝ) + 1) ≤
      (300 * (flowCallConst F : ℝ) + 8000) *
        (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
          ((I.n : ℝ) * I.terminals.length + 2) *
            (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
              Real.log ((I.n : ℝ) + 2))) := by
  intro inst W
  set A : ℝ := ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)
  set B : ℝ := ((I.n : ℝ) * I.terminals.length + 2) *
    (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + Real.log ((I.n : ℝ) + 2))
  have hbl_real : (inst.bitLength : ℝ) ≤ 90 * B + 2 * A :=
    splitCost_bitLength_real_le hval hpos hinv hne hE_len hess_nd hess_sub
  have hov_real := splitCost_overheadTerm_real_le hval hpos hinv hne hℓ hE_len hess_nd hess_sub
  have henc_real : (inst.encode.length : ℝ) + 1 ≤ 4 + 2 * (inst.bitLength : ℝ) := by
    have h1R : (inst.encode.length : ℝ) ≤ 3 + 2 * (inst.bitLength : ℝ) := by
      exact_mod_cast SplitCost.instance_encode_length_le_bitLength inst
    linarith
  have h1_A : (1 : ℝ) ≤ A := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ I.n + 1)
      (by omega : 1 ≤ I.terminals.length + 1)) (by omega : 1 ≤ I.m + 2)
    dsimp only [A]; exact_mod_cast this
  have hB_nn : 0 ≤ B := by
    have h1 : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
      have := one_le_two_real_log (I.n * maxWeight I.terminalSet I.weight); push_cast at this
      linarith
    have h2 : 0 ≤ Real.log ((I.n : ℝ) + 2) := by have := one_le_two_real_log I.n; linarith
    dsimp only [B]; positivity
  have hfc_prod : (flowCallConst F : ℝ) * ((inst.encode.length : ℝ) + 1) ≤
      (flowCallConst F : ℝ) * (300 * (A + B)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- Helper: non-flow work inside `critTimeBound` is bounded by `300 * (n + 1)(k + 1)(m + 2)`. -/
private theorem critNonFlow_real_le (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)}
    (hinv : GLWInv I S) (hm : Algorithm.numEdges S.adj ≤ I.m)
    (hE_len : E.length = S.terminals.length)
    (hal : S.alive.length ≤ 2 * I.m) (hk_m : S.terminals.length ≤ I.m) :
    ((critTimeBound (essCallee F) S E - essAllTime (essCallee F) S E : ℕ) : ℝ) ≤
      300 * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hnt_le : S.nonterminals.length ≤ I.n :=
    (List.length_filter_le _ _).trans
      (hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt)
  have hsub : critTimeBound (essCallee F) S E - essAllTime (essCallee F) S E =
      (E.length + 1) * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
        11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 75) +
      14 * S.alive.length + 7 * S.terminals.length +
      (18 * (S.nonterminals.length * S.terminals.length) + 7) * E.length + 80 := by
    unfold critTimeBound; omega
  rw [hsub]
  have hA : ∀ a b c : ℕ, a ≤ I.n + 1 → b ≤ I.terminals.length + 1 → c ≤ I.m + 2 →
      a * b * c ≤ (I.n + 1) * (I.terminals.length + 1) * (I.m + 2) :=
    fun _ _ _ ha hb hc => Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have hlin2 : (11 * S.terminals.length + 22) * S.nonterminals.length ≤ 68 * I.n * (I.m + 2) := by
    calc (11 * S.terminals.length + 22) * S.nonterminals.length
        ≤ (68 * (I.m + 2)) * I.n := Nat.mul_le_mul (by omega) hnt_le
      _ = 68 * I.n * (I.m + 2) := by ring
  have hterm1 : (E.length + 1) * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
      11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 75) ≤
      68 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by
    have hsum : 20 * Algorithm.numEdges S.adj + 13 * S.alive.length + 11 * S.terminals.length +
        (11 * S.terminals.length + 22) * S.nonterminals.length + 75 ≤
        68 * (I.n + 1) * (I.m + 2) := by
      have : 68 * (I.n + 1) * (I.m + 2) = 68 * I.n * (I.m + 2) + 68 * (I.m + 2) := by ring
      omega
    calc _ ≤ (I.terminals.length + 1) * (68 * (I.n + 1) * (I.m + 2)) :=
          Nat.mul_le_mul (by omega) hsum
      _ = 68 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by ring
  have hterm2 : (18 * (S.nonterminals.length * S.terminals.length) + 7) * E.length ≤
      25 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by
    have h1 := hA _ _ _ (by omega : S.nonterminals.length ≤ I.n + 1)
      (by omega : S.terminals.length ≤ I.terminals.length + 1) (by omega : E.length ≤ I.m + 2)
    have h2 := hA 1 E.length 1 (by omega) (by omega) (by omega)
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hnat : (E.length + 1) * (20 * Algorithm.numEdges S.adj + 13 * S.alive.length +
        11 * S.terminals.length + (11 * S.terminals.length + 22) * S.nonterminals.length + 75) +
      14 * S.alive.length + 7 * S.terminals.length +
      (18 * (S.nonterminals.length * S.terminals.length) + 7) * E.length + 80 ≤
      300 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by
    have h1 := hA 1 1 I.m (by omega) (by omega) (by omega)
    have h2 := hA 1 I.terminals.length 1 (by omega) (by omega) (by omega)
    have h3 := hA 1 1 1 (by omega) (by omega) (by omega); omega
  exact_mod_cast hnat

/-- Helper: `PreEncodeRange.timeBound E.length` is bounded by `30 * B + 45 * A`. -/
private theorem preEncode_real_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hne : S.alive ≠ []) (hE_len : E.length = S.terminals.length) :
    (PreEncodeRange.timeBound E.length : ℝ) ≤
      45 * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) +
      30 * (((I.n : ℝ) * I.terminals.length + 2) *
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
          Real.log ((I.n : ℝ) + 2))) := by
  unfold PreEncodeRange.timeBound
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hk_le_n : I.terminals.length ≤ I.n := weightedInstance_k_le_n hval
  have hlog : ((Nat.log 2 E.length : ℕ) : ℝ) ≤ 2 * Real.log ((I.n : ℝ) + 2) := by
    have h1 := nat_log_le_two_real_log E.length
    have h2 : Real.log ((E.length : ℝ) + 2) ≤ Real.log ((I.n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E.length + 2 ≤ I.n + 2))
    linarith
  have hL1 : (1 : ℝ) ≤ 2 * Real.log ((I.n : ℝ) + 2) := one_le_two_real_log I.n
  have hke_le : E.length + 1 ≤ I.n * I.terminals.length + 2 := by
    have hT_ne : S.terminals ≠ [] := terminals_nonempty_of_alive_nonempty hpos hinv hne
    have hk_pos : 1 ≤ I.terminals.length := by
      cases h : S.terminals with
      | nil => exact absurd h hT_ne
      | cons _ _ => simp only [h, List.length_cons] at hk_le; omega
    have : I.terminals.length ≤ I.n * I.terminals.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hkeR : ((E.length : ℝ) + 1) ≤ (I.n : ℝ) * I.terminals.length + 2 := by exact_mod_cast hke_le
  have hLW_nn : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    have := one_le_two_real_log (I.n * maxWeight I.terminalSet I.weight)
    push_cast at this; linarith
  have h1 : (7 * ((Nat.log 2 E.length : ℕ) : ℝ) + 7) * ((E.length : ℝ) + 1) ≤
      30 * (((I.n : ℝ) * I.terminals.length + 2) *
        (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
          Real.log ((I.n : ℝ) + 2))) := by
    have h2 : 7 * ((Nat.log 2 E.length : ℕ) : ℝ) + 7 ≤ 28 * Real.log ((I.n : ℝ) + 2) := by linarith
    have h3 := mul_le_mul h2 hkeR (by positivity) (by linarith)
    nlinarith
  have h2_nat : 17 * (E.length + 1) + 11 ≤
      45 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by
    have h1a : 1 ≤ (I.n + 1) * (I.terminals.length + 1) * (I.m + 2) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ I.n + 1)
        (by omega : 1 ≤ I.terminals.length + 1)) (by omega : 1 ≤ I.m + 2)
      omega
    have h2a : I.terminals.length ≤ (I.n + 1) * (I.terminals.length + 1) * (I.m + 2) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ I.n + 1)
        (by omega : I.terminals.length ≤ I.terminals.length + 1)) (by omega : 1 ≤ I.m + 2)
      omega
    omega
  have h2R : ((17 * (E.length + 1) + 11 : ℕ) : ℝ) ≤
      45 * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) := by
    exact_mod_cast h2_nat
  push_cast at h2R ⊢
  linarith

/-- Helper: all remaining non-flow polynomial phases are bounded by `450 * (n + 1)(k + 1)(m + 2)`.
-/
private theorem otherPhases_real_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {M E : List (ℕ × ℕ)} {glueOps : ℕ} (hinv : GLWInv I S)
    (hm : Algorithm.numEdges S.adj ≤ I.m)
    (hM_nd : (M.map Prod.fst).Nodup) (hM_len : M.length = S.terminals.length)
    (hE_len : E.length = S.terminals.length) (hk_m : S.terminals.length ≤ I.m)
    (hglue : glueOps ≤ 200) :
    ((glueOps + SecondaryEdges.timeBound S.adj M +
      FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
      EssTableToCSR.timeBound S.nonterminals.length S.terminals.length +
      ExtractPosTable.timeBound S.nonterminals.length S.terminals.length +
      ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) +
      (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17) : ℕ) : ℝ) ≤
      450 * (((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2)) := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hk_le : S.terminals.length ≤ I.terminals.length := glwInv_terminals_le hinv
  have hnt_le : S.nonterminals.length ≤ I.n :=
    (List.length_filter_le _ _).trans
      (hn_eq ▸ RAM.Weighted.length_le_of_nodup_lt hS.alive_nodup hS.alive_lt)
  have hsec_le : SecondaryEdges.timeBound S.adj M ≤ 16 * I.m + 32 * I.terminals.length + 20 := by
    unfold SecondaryEdges.timeBound
    have hdeg := SecondaryEdges.sum_deg_le_numEdges (adj := S.adj) hM_nd; omega
  have hA : ∀ a b c : ℕ, a ≤ I.n + 1 → b ≤ I.terminals.length + 1 → c ≤ I.m + 2 →
      a * b * c ≤ (I.n + 1) * (I.terminals.length + 1) * (I.m + 2) :=
    fun _ _ _ ha hb hc => Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have hntk : S.nonterminals.length * S.terminals.length ≤ I.n * I.terminals.length :=
    Nat.mul_le_mul hnt_le hk_le
  have hntkm : S.nonterminals.length * S.terminals.length * E.length ≤
      I.n * I.terminals.length * I.m := Nat.mul_le_mul hntk (by omega)
  have htot : glueOps + SecondaryEdges.timeBound S.adj M +
      FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
      EssTableToCSR.timeBound S.nonterminals.length S.terminals.length +
      ExtractPosTable.timeBound S.nonterminals.length S.terminals.length +
      ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) +
      (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17) ≤
      450 * ((I.n + 1) * (I.terminals.length + 1) * (I.m + 2)) := by
    unfold FillCostPtrs.timeBound EssTableToCSR.timeBound ExtractPosTable.timeBound
    have h1 : (9 * S.terminals.length + 12) * S.nonterminals.length =
        9 * (S.nonterminals.length * S.terminals.length) + 12 * S.nonterminals.length := by ring
    have h2 : (12 * S.terminals.length + 10) * S.nonterminals.length =
        12 * (S.nonterminals.length * S.terminals.length) + 10 * S.nonterminals.length := by ring
    have h3 : (7 * S.terminals.length + 12) * S.nonterminals.length =
        7 * (S.nonterminals.length * S.terminals.length) + 12 * S.nonterminals.length := by ring
    have h4 : (22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length =
        22 * (S.nonterminals.length * S.terminals.length * E.length) + 14 * E.length := by ring
    have hA1 := hA 1 1 1 (by omega) (by omega) (by omega)
    have hAn := hA I.n 1 1 (by omega) (by omega) (by omega)
    have hAk := hA 1 I.terminals.length 1 (by omega) (by omega) (by omega)
    have hAm := hA 1 1 I.m (by omega) (by omega) (by omega)
    have hAnk := hA I.n I.terminals.length 1 (by omega) (by omega) (by omega)
    have hAnkm := hA I.n I.terminals.length I.m (by omega) (by omega) (by omega)
    omega
  exact_mod_cast htot

/-- Helper: non-negativity of the summed oracle time bounds over `safeEdgeEssCalls S E`. -/
private theorem safeEdgeEssCalls_time_nonneg (F : FlowOracle) {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} (hS : IsValidWState S) :
    0 ≤ ((safeEdgeEssCalls S E).map (timeBound F.K F.ε)).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨inst, hinst, rfl⟩ := List.mem_map.mp hx
  have hIval : inst.IsValid := by
    unfold safeEdgeEssCalls at hinst
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hinst
    rcases hinst with ⟨v, hv, rfl⟩ | ⟨e, _, v, hv, rfl⟩
    · have hgv := graphValid_compactAdj hS.isLiveAdj hS.terminals_nodup hS.terminals_subset
        hS.terminals_empty
      exact essentialFlowInstance_isValid hgv.adj_lt hgv.terminals_lt
        (by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem (List.mem_filter.mp hv).left)
    · have hgv := graphValid_compactAdj (hS.isLiveAdj.deleteArc e.1 e.2) hS.terminals_nodup
        hS.terminals_subset (Algorithm.deleteArc_term_no_out hS.terminals_empty e.1 e.2)
      exact essentialFlowInstance_isValid hgv.adj_lt hgv.terminals_lt
        (by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem (List.mem_filter.mp hv).left)
  obtain ⟨tf, htf⟩ := F.answer_spec hIval
  exact (Nat.cast_nonneg tf).trans htf.time_le

/-- Master real instruction bound combining every phase of `safeEdgeCallee F` into the exact
shape of `RAM.Step.SafeEdgePost.time_le`. -/
theorem safeEdgeTime_real_le (F : FlowOracle) {I : WeightedInstance} {S : Algorithm.GLWState}
    {M E : List (ℕ × ℕ)} {ℓ T_sc glueOps : ℕ} {ess : ℕ → List ℕ}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hne : S.alive ≠ []) (hℓ : 1 ≤ ℓ)
    (hm : Algorithm.numEdges S.adj ≤ I.m)
    (hM_nd : (M.map Prod.fst).Nodup) (hM_len : M.length = S.terminals.length)
    (hE_len : E.length = S.terminals.length)
    (hal : S.alive.length ≤ 2 * I.m) (hk_m : S.terminals.length ≤ I.m)
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hglue : glueOps ≤ 200)
    (hT_sc : (T_sc : ℝ) ≤
      (SplitCostFromEss.overheadTime S.adj.length S.terminals.length ℓ S.nonterminals
        (splitCostLiveInstance S (S.criticalityCost E) ess)
        (S.nonterminals.map fun v => S.weights.getD v 0).sum : ℝ) +
      (flowCallConst F : ℝ) *
        (timeBound F.K F.ε (splitCostLiveInstance S (S.criticalityCost E) ess) +
          ((splitCostLiveInstance S (S.criticalityCost E) ess).encode.length : ℝ) + 1)) :
    let T := glueOps + SecondaryEdges.timeBound S.adj M + critTimeBound (essCallee F) S E +
      PreEncodeRange.timeBound E.length +
      FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
      EssTableToCSR.timeBound S.nonterminals.length S.terminals.length + T_sc +
      ExtractPosTable.timeBound S.nonterminals.length S.terminals.length +
      ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) +
      (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17)
    (T : ℝ) ≤ (safeEdgeCTime F : ℝ) *
      (((safeEdgeEssCalls S E).map (timeBound F.K F.ε)).sum +
        (([splitCostLiveInstance S (S.criticalityCost E) ess]).map (timeBound F.K F.ε)).sum +
        ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) +
        ((I.n : ℝ) * I.terminals.length + 2) *
          (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
            Real.log ((I.n : ℝ) + 2))) := by
  intro T
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hEss := essAllTime_real_le F hinv hal hk_m hm hE_len
  have hCritNon := critNonFlow_real_le F hinv hm hE_len hal hk_m
  have hPe := preEncode_real_le hval hpos hinv hne hE_len
  have hOther := otherPhases_real_le hinv hm hM_nd hM_len hE_len hk_m hglue
  have hScOv := splitCostOverhead_real_le F hval hpos hinv hne hℓ hE_len hess_nd hess_sub
  have hcrit_split : (critTimeBound (essCallee F) S E : ℝ) =
      (essAllTime (essCallee F) S E : ℝ) +
      ((critTimeBound (essCallee F) S E - essAllTime (essCallee F) S E : ℕ) : ℝ) := by
    have hge : essAllTime (essCallee F) S E ≤ critTimeBound (essCallee F) S E := by
      unfold critTimeBound; omega
    exact_mod_cast (Nat.add_sub_of_le hge).symm
  have hess_nn := safeEdgeEssCalls_time_nonneg F (E := E) hS
  have hsc_nn : 0 ≤ timeBound F.K F.ε (splitCostLiveInstance S (S.criticalityCost E) ess) := by
    have hIval := splitCostLiveInstance_isValid hS (S.criticalityCost E) hess_nd hess_sub
    obtain ⟨tf, htf⟩ := F.answer_spec hIval; exact (Nat.cast_nonneg tf).trans htf.time_le
  have hT_eq : (T : ℝ) =
      ((glueOps + SecondaryEdges.timeBound S.adj M +
        FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
        EssTableToCSR.timeBound S.nonterminals.length S.terminals.length +
        ExtractPosTable.timeBound S.nonterminals.length S.terminals.length +
        ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) +
        (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17) : ℕ) : ℝ) +
      (critTimeBound (essCallee F) S E : ℝ) + (PreEncodeRange.timeBound E.length : ℝ) +
      (T_sc : ℝ) := by dsimp only [T]; push_cast; ring
  have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hA_nn : (0 : ℝ) ≤ ((I.n : ℝ) + 1) * ((I.terminals.length : ℝ) + 1) * ((I.m : ℝ) + 2) := by
    positivity
  have hB_nn : (0 : ℝ) ≤ ((I.n : ℝ) * I.terminals.length + 2) *
      (Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) +
        Real.log ((I.n : ℝ) + 2)) := by
    have h1 : 0 ≤ Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
      have := one_le_two_real_log (I.n * maxWeight I.terminalSet I.weight)
      push_cast at this; linarith
    have h2 : 0 ≤ Real.log ((I.n : ℝ) + 2) := by have := one_le_two_real_log I.n; linarith
    positivity
  have hct : (safeEdgeCTime F : ℝ) = 10000 * ((flowCallConst F : ℝ) + 1) := by
    unfold safeEdgeCTime; push_cast; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hT_eq, hcrit_split, hct]; nlinarith

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
