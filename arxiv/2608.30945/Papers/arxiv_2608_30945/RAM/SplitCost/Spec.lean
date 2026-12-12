/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListArray
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
public import Papers.arxiv_2608_30945.RAM.Call.Oracle
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs
public import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath

import Mathlib.Data.List.GetD
import Papers.arxiv_2608_30945.RAM.Essential.Layout

/-!
# Memory predicates and routine specifications for Proposition 3.6

This file defines the shared in-memory data representations and specification structures for the
Proposition 3.6 minimum-cost flow-essential split-assignment routines (`RAM/SplitCost/`), serving
both Proposition 3.6 (`RAM/SplitCost/Proposition.lean`) and Algorithm 4's safe-edge step
(`RAM/SafeEdge/`):

* `essOffset`, `essTotal`, `HoldsEssCSR`: contiguous CSR layout of the essential-terminal lists
  `ess v` indexed by `i < ps.length` (`v = ps[i]`).
* `HoldsTermIdx`: `O(1)` lookup table mapping each terminal `t = ts[i]` to its position `i < k`.
* `HoldsCapPtrs`, `HoldsWtPtrs`, `HoldsMultiCosts`, `HoldsWordCosts`: pointer arrays to base-`2^ℓ`
  capacities, weights, and multiword costs, and the `n × k` table of single-word costs `crt v t`.
* `HoldsPosMatrix`, `HoldsFlowPtrMatrix`: the `n × k` output tables produced from the flow answer:
  `0/1` positivity indicators (`0 < entry α v ts[i]`) for Algorithm 4, and pointers to the
  base-`2 ^ I.limbWidth` flow values (`edgeFlowOn I.edges vals v ts[i]`) for Proposition 3.6.
* `edgeFlowOn_splitCost_eq_zero`, `edgeFlowOn_splitCost_eq_getElem`: exact correspondence between
  `edgeFlowOn` on `splitCostFlowInstance` and edge index `ps.length + essOffset ps ess pIdx + j`.
* `SplitCostFromEssPost`, `SplitCostOutputPost`: announced postcondition structures for the core
  routines (`RAM/SplitCost/Routine.lean`).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM MinCostFlow Lib

/-! ## CSR offsets for essential-terminal lists -/

/-- Total number of `(v, t)` essential-terminal pairs for `v ∈ ps`. -/
@[expose] def essTotal (ps : List ℕ) (ess : ℕ → List ℕ) : ℕ :=
  (ps.map fun v => (ess v).length).sum

/-- Prefix sum of `|(ess v)|` over the first `i` vertices of `ps`. -/
@[expose] def essOffset (ps : List ℕ) (ess : ℕ → List ℕ) (i : ℕ) : ℕ :=
  ((ps.take i).map fun v => (ess v).length).sum

/-- `essOffset ps ess 0 = 0`. -/
theorem essOffset_zero (ps : List ℕ) (ess : ℕ → List ℕ) : essOffset ps ess 0 = 0 := by
  simp only [essOffset, List.take_zero, List.map_nil, List.sum_nil]

/-- Recurrence for `essOffset` at `i + 1` when `i < ps.length`. -/
theorem essOffset_succ {ps : List ℕ} {ess : ℕ → List ℕ} {i : ℕ} (hi : i < ps.length) :
    essOffset ps ess (i + 1) = essOffset ps ess i + (ess ps[i]).length := by
  simp only [essOffset, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

/-- `essOffset ps ess ps.length = essTotal ps ess`. -/
theorem essOffset_length (ps : List ℕ) (ess : ℕ → List ℕ) :
    essOffset ps ess ps.length = essTotal ps ess := by
  simp only [essOffset, essTotal, List.take_length]

/-- Monotonicity of `essOffset`. -/
theorem essOffset_mono (ps : List ℕ) (ess : ℕ → List ℕ) {i j : ℕ} (h : i ≤ j) :
    essOffset ps ess i ≤ essOffset ps ess j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle := ih (Nat.lt_succ_iff.mp hlt)
      by_cases hj : j < ps.length
      · rw [essOffset_succ hj]; exact Nat.le_add_right_of_le hle
      · have hge : ps.length ≤ j := Nat.le_of_not_lt hj
        simp only [essOffset, List.take_of_length_le hge,
          List.take_of_length_le (Nat.le_succ_of_le hge)] at hle ⊢
        exact hle

/-- Every prefix offset is at most `essTotal ps ess`. -/
theorem essOffset_le_essTotal (ps : List ℕ) (ess : ℕ → List ℕ) (i : ℕ) :
    essOffset ps ess i ≤ essTotal ps ess := by
  by_cases hi : i ≤ ps.length
  · rw [← essOffset_length ps ess]; exact essOffset_mono ps ess hi
  · simp only [essOffset, essTotal, List.take_of_length_le (Nat.le_of_not_le hi), le_refl]

/-- Length of `ps.flatMap ess` equals `essTotal ps ess`. -/
theorem length_flatMap_ess (ps : List ℕ) (ess : ℕ → List ℕ) :
    (ps.flatMap ess).length = essTotal ps ess := by
  simp only [essTotal, List.length_flatMap]

/-- Indexing `ps.flatMap ess` at `essOffset ps ess i + j` returns `(ess ps[i])[j]`. -/
theorem getElem_flatMap_ess {ps : List ℕ} {ess : ℕ → List ℕ} {i j : ℕ}
    (hi : i < ps.length) (hj : j < (ess ps[i]).length) :
    (ps.flatMap ess)[essOffset ps ess i + j]'(by
      rw [length_flatMap_ess]
      have h1 := essOffset_succ (ess := ess) hi
      have h2 := essOffset_le_essTotal ps ess (i + 1)
      omega) = (ess ps[i])[j] := by
  have hsplit : ps = ps.take i ++ ps[i] :: ps.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hflat : ps.flatMap ess =
      (ps.take i).flatMap ess ++ ess ps[i] ++ (ps.drop (i + 1)).flatMap ess := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hlen : ((ps.take i).flatMap ess).length = essOffset ps ess i := by
    simp only [essOffset, List.length_flatMap]
  have hlt1 : essOffset ps ess i + j < ((ps.take i).flatMap ess ++ ess ps[i]).length := by
    rw [List.length_append, hlen]; omega
  conv_lhs => simp only [hflat]
  rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
  simp only [hlen, Nat.add_sub_cancel_left]

/-! ## Memory predicates for split-assignment inputs and outputs -/

/-- Memory holds the non-terminal list `ps` at `psAddr` and the CSR table of essential-terminal
lists `ess` at `essOffAddr` (`ps.length + 1` words) and `essTgtAddr` (`essTotal ps ess` words). -/
structure HoldsEssCSR (mem : ℕ → ℕ) (psAddr essOffAddr essTgtAddr : ℕ)
    (ps : List ℕ) (ess : ℕ → List ℕ) : Prop where
  /-- Non-terminal list stored contiguously at `psAddr`. -/
  ps_holds : Block.HoldsList psAddr ps mem
  /-- Prefix offsets `essOffset ps ess i` for `0 ≤ i ≤ ps.length`. -/
  offs : ∀ i ≤ ps.length, mem (essOffAddr + i) = essOffset ps ess i
  /-- Flattened essential terminals `(ps.flatMap ess)[e]` for `e < essTotal ps ess`. -/
  tgts : ∀ e (he : e < (ps.flatMap ess).length), mem (essTgtAddr + e) = (ps.flatMap ess)[e]

/-- Direct lookup of `(ess ps[i])[j]` from a held essential-terminal CSR table. -/
theorem HoldsEssCSR.target_at {mem : ℕ → ℕ} {psAddr essOffAddr essTgtAddr : ℕ}
    {ps : List ℕ} {ess : ℕ → List ℕ} (h : HoldsEssCSR mem psAddr essOffAddr essTgtAddr ps ess)
    {i j : ℕ} (hi : i < ps.length) (hj : j < (ess ps[i]).length) :
    mem (essTgtAddr + (essOffset ps ess i + j)) = (ess ps[i])[j] := by
  have he : essOffset ps ess i + j < (ps.flatMap ess).length := by
    rw [length_flatMap_ess]
    have h1 := essOffset_succ (ess := ess) hi
    have h2 := essOffset_le_essTotal ps ess (i + 1)
    omega
  rw [h.tgts _ he, getElem_flatMap_ess hi hj]

/-- Frame rule for `HoldsEssCSR` when all three blocks lie below `fr`. -/
theorem HoldsEssCSR.frame_below {mem mem' : ℕ → ℕ} {psAddr essOffAddr essTgtAddr fr : ℕ}
    {ps : List ℕ} {ess : ℕ → List ℕ} (h : HoldsEssCSR mem psAddr essOffAddr essTgtAddr ps ess)
    (hps : psAddr + ps.length ≤ fr)
    (hoff : essOffAddr + (ps.length + 1) ≤ fr)
    (htgt : essTgtAddr + essTotal ps ess ≤ fr)
    (heq : ∀ a < fr, mem' a = mem a) :
    HoldsEssCSR mem' psAddr essOffAddr essTgtAddr ps ess where
  ps_holds := h.ps_holds.frame fun a _ ha => heq a (lt_of_lt_of_le ha hps)
  offs i hi := (heq _ (by omega)).trans (h.offs i hi)
  tgts e he := by
    have he' : e < essTotal ps ess := length_flatMap_ess ps ess ▸ he
    exact (heq _ (by omega)).trans (h.tgts e he)

/-- Memory at `[idxAddr, idxAddr + n)` maps every terminal `ts[i] < n` to its index `i`. -/
structure HoldsTermIdx (mem : ℕ → ℕ) (idxAddr n : ℕ) (ts : List ℕ) : Prop where
  /-- For every `i < ts.length` with `ts[i] < n`, `mem (idxAddr + ts[i]) = i`. -/
  idx_at : ∀ i (hi : i < ts.length), ts[i] < n → mem (idxAddr + ts[i]) = i

/-- When `ts` has elements `< n`, `mem (idxAddr + t) = ts.idxOf t` for every `t ∈ ts`. -/
theorem HoldsTermIdx.at_mem {mem : ℕ → ℕ} {idxAddr n : ℕ} {ts : List ℕ}
    (h : HoldsTermIdx mem idxAddr n ts) (hlt : ∀ t ∈ ts, t < n)
    {t : ℕ} (ht : t ∈ ts) : mem (idxAddr + t) = ts.idxOf t := by
  have hi : ts.idxOf t < ts.length := List.idxOf_lt_length_of_mem ht
  have hget : ts[ts.idxOf t]'hi = t := List.getElem_idxOf hi
  have h1 := h.idx_at (ts.idxOf t) hi (hget.symm ▸ hlt t ht)
  simpa only [hget] using h1

/-- Frame rule for `HoldsTermIdx` below a frontier `fr`. -/
theorem HoldsTermIdx.frame_below {mem mem' : ℕ → ℕ} {idxAddr n fr : ℕ} {ts : List ℕ}
    (h : HoldsTermIdx mem idxAddr n ts) (hle : idxAddr + n ≤ fr)
    (heq : ∀ a < fr, mem' a = mem a) :
    HoldsTermIdx mem' idxAddr n ts where
  idx_at i hi hlt := (heq _ (by omega)).trans (h.idx_at i hi hlt)

/-- Memory at `[capPtrAddr, capPtrAddr + caps.length)` holds pointers to base-`2 ^ ℓ` numbers
representing `caps`, all lying below `fr`. -/
structure HoldsCapPtrs (mem : ℕ → ℕ) (capPtrAddr ℓ fr : ℕ) (caps : List ℕ) : Prop where
  /-- The pointer array lies below `fr`. -/
  arr_le : capPtrAddr + caps.length ≤ fr
  /-- Each pointer points to `HoldsNum` for `caps[i]` lying below `fr`. -/
  at_idx : ∀ i (hi : i < caps.length),
    let a := mem (capPtrAddr + i)
    HoldsNum mem a ℓ caps[i] ∧ a + (encodeNum ℓ caps[i]).length ≤ fr

/-- Frame rule for `HoldsCapPtrs` when memory below `fr` is preserved and frontier advances. -/
theorem HoldsCapPtrs.frame_below {mem mem' : ℕ → ℕ} {capPtrAddr ℓ fr fr' : ℕ} {caps : List ℕ}
    (h : HoldsCapPtrs mem capPtrAddr ℓ fr caps) (hfr : fr ≤ fr')
    (heq : ∀ a < fr, mem' a = mem a) :
    HoldsCapPtrs mem' capPtrAddr ℓ fr' caps where
  arr_le := h.arr_le.trans hfr
  at_idx i hi := by
    have hptr : mem' (capPtrAddr + i) = mem (capPtrAddr + i) :=
      heq _ (lt_of_lt_of_le (by omega) h.arr_le)
    obtain ⟨hnum, hle⟩ := h.at_idx i hi
    dsimp only
    rw [hptr]
    exact ⟨hnum.frame fun p _ hp => heq p (lt_of_lt_of_le hp hle), hle.trans hfr⟩

/-- Memory at `wtPtrAddr` holds pointers `mem (wtPtrAddr + v)` to base-`2 ^ ℓ` numbers
representing `weight v` for every `v ∈ ps`, all lying below `fr`. -/
structure HoldsWtPtrs (mem : ℕ → ℕ) (wtPtrAddr n ℓ fr : ℕ) (ps : List ℕ) (weight : ℕ → ℕ) :
    Prop where
  /-- The pointer array `[wtPtrAddr, wtPtrAddr + n)` lies below `fr`. -/
  arr_le : wtPtrAddr + n ≤ fr
  /-- For every `v ∈ ps` with `v < n`, `wtPtrAddr + v` points to `weight v` below `fr`. -/
  at_mem : ∀ v ∈ ps, v < n →
    let a := mem (wtPtrAddr + v)
    HoldsNum mem a ℓ (weight v) ∧ a + (encodeNum ℓ (weight v)).length ≤ fr

/-- Frame rule for `HoldsWtPtrs` below `fr`. -/
theorem HoldsWtPtrs.frame_below {mem mem' : ℕ → ℕ} {wtPtrAddr n ℓ fr fr' : ℕ}
    {ps : List ℕ} {weight : ℕ → ℕ} (h : HoldsWtPtrs mem wtPtrAddr n ℓ fr ps weight)
    (hfr : fr ≤ fr') (heq : ∀ a < fr, mem' a = mem a) :
    HoldsWtPtrs mem' wtPtrAddr n ℓ fr' ps weight where
  arr_le := h.arr_le.trans hfr
  at_mem v hv hvlt := by
    have hptr : mem' (wtPtrAddr + v) = mem (wtPtrAddr + v) :=
      heq _ (lt_of_lt_of_le (by omega) h.arr_le)
    obtain ⟨hnum, hle⟩ := h.at_mem v hv hvlt
    dsimp only
    rw [hptr]
    exact ⟨hnum.frame fun p _ hp => heq p (lt_of_lt_of_le hp hle), hle.trans hfr⟩

/-- Memory at `[costPtrAddr, costPtrAddr + n * k)` holds pointers to base-`2 ^ ℓ` multiword costs
`crt v ts[i]` for every essential pair `(v, ts[i])`, all lying below `fr`. -/
structure HoldsMultiCosts (mem : ℕ → ℕ) (costPtrAddr n k ℓ fr : ℕ)
    (ps ts : List ℕ) (ess : ℕ → List ℕ) (crt : ℕ → ℕ → ℕ) : Prop where
  /-- The pointer table lies below `fr`. -/
  arr_le : costPtrAddr + n * k ≤ fr
  /-- Every essential pair `(v, ts[i])` points to `HoldsNum` for `crt v ts[i]` below `fr`. -/
  at_ess : ∀ v ∈ ps, v < n → ∀ i (hi : i < ts.length), i < k → ts[i] ∈ ess v →
    let a := mem (costPtrAddr + v * k + i)
    HoldsNum mem a ℓ (crt v ts[i]) ∧ a + (encodeNum ℓ (crt v ts[i])).length ≤ fr

/-- Memory at `[costAddr, costAddr + n * k)` holds single-word costs `crt v ts[i]` for every
essential pair `(v, ts[i])`. -/
structure HoldsWordCosts (mem : ℕ → ℕ) (costAddr n k : ℕ)
    (ps ts : List ℕ) (ess : ℕ → List ℕ) (crt : ℕ → ℕ → ℕ) : Prop where
  /-- For every `v ∈ ps` (`v < n`) and `i < ts.length` (`i < k`) with `ts[i] ∈ ess v`,
  cell `costAddr + v * k + i` holds `crt v ts[i]`. -/
  at_ess : ∀ v ∈ ps, v < n → ∀ i (hi : i < ts.length), i < k → ts[i] ∈ ess v →
    mem (costAddr + v * k + i) = crt v ts[i]

/-- Frame rule for `HoldsWordCosts` below `fr`. -/
theorem HoldsWordCosts.frame_below {mem mem' : ℕ → ℕ} {costAddr n k fr : ℕ}
    {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ}
    (h : HoldsWordCosts mem costAddr n k ps ts ess crt) (hle : costAddr + n * k ≤ fr)
    (heq : ∀ a < fr, mem' a = mem a) :
    HoldsWordCosts mem' costAddr n k ps ts ess crt where
  at_ess v hv hvlt i hi hik ht := by
    have hidx : v * k + i < n * k := by
      have h1 : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k hvlt
      rw [Nat.add_mul, one_mul] at h1
      omega
    exact (heq _ (by omega)).trans (h.at_ess v hv hvlt i hi hik ht)

/-- Memory at `[posAddr, posAddr + n * k)` holds the `0/1` positivity matrix of a split-assignment
`α` at `(v, ts[i])`: `1` iff `0 < entry α v ts[i]`, else `0`. -/
structure HoldsPosMatrix (mem : ℕ → ℕ) (posAddr n k : ℕ) (ts : List ℕ) (α : List (List ℕ)) :
    Prop where
  /-- Entry `(v, i)` equals `1` if `0 < entry α v ts[i]` and `0` otherwise. -/
  at_entry : ∀ v < n, ∀ i (hi : i < ts.length), i < k →
    mem (posAddr + v * k + i) = if 0 < MaxFlow.entry α v ts[i] then 1 else 0

/-- Memory at `[ptrAddr, ptrAddr + n * k)` holds pointers to the base-`2 ^ ℓ'` flow values
`edgeFlowOn edges vals v ts[i]` (with `0` representing zero flow on non-essential pairs). -/
structure HoldsFlowPtrMatrix (mem : ℕ → ℕ) (ptrAddr n k ℓ' fr : ℕ) (ts : List ℕ)
    (edges : List Edge) (vals : List ℤ) : Prop where
  /-- Every entry `(v, i)` is either `0` (when the flow is `0`) or a positive pointer below `fr`
  to a held nonnegative base-`2 ^ ℓ'` number equal to `edgeFlowOn edges vals v ts[i]`. -/
  at_entry : ∀ v < n, ∀ i (hi : i < ts.length), i < k →
    let a := mem (ptrAddr + v * k + i)
    (a = 0 ∧ edgeFlowOn edges vals v ts[i] = 0) ∨
      (0 < a ∧ HoldsNum mem a ℓ' (edgeFlowOn edges vals v ts[i]) ∧
        a + (encodeNum ℓ' (edgeFlowOn edges vals v ts[i])).length ≤ fr)

/-! ## Exact edge-index characterization of `edgeFlowOn` on `splitCostFlowInstance` -/

/-- Helper: middle edge block of `splitCostFlowInstance` mapped from `ps.flatMap ess`. -/
private theorem splitCost_mid_edges_getElem {ps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {i j : ℕ}
    (hi : i < ps.length) (hj : j < (ess ps[i]).length) :
    let mid := ps.flatMap (fun v => (ess v).map fun t => arc v t (weight v) (crt v t))
    mid[essOffset ps ess i + j]'(by
      have hlen : mid.length = essTotal ps ess := by
        simp only [mid, List.length_flatMap, List.length_map, essTotal]
      have h1 := essOffset_succ (ess := ess) hi
      have h2 := essOffset_le_essTotal ps ess (i + 1)
      omega) = arc ps[i] (ess ps[i])[j] (weight ps[i]) (crt ps[i] (ess ps[i])[j]) := by
  intro mid
  have hsplit : ps = ps.take i ++ ps[i] :: ps.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  let f : ℕ → List Edge := fun v => (ess v).map fun t => arc v t (weight v) (crt v t)
  have hflat : mid = (ps.take i).flatMap f ++ f ps[i] ++ (ps.drop (i + 1)).flatMap f := by
    dsimp only [mid, f]
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hlen : ((ps.take i).flatMap f).length = essOffset ps ess i := by
    simp only [f, essOffset, List.length_flatMap, List.length_map]
  have hlen_f : (f ps[i]).length = (ess ps[i]).length := List.length_map _
  have hlt1 : essOffset ps ess i + j < ((ps.take i).flatMap f ++ f ps[i]).length := by
    rw [List.length_append, hlen, hlen_f]; omega
  conv_lhs => simp only [hflat]
  rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
  simp only [hlen, Nat.add_sub_cancel_left, f, List.getElem_map]

/-- The edge of `splitCostFlowInstance` at index `ps.length + essOffset ps ess i + j` is the
middle arc `(ps[i], (ess ps[i])[j])`. -/
theorem splitCost_middle_edge_at {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {i j : ℕ}
    (hi : i < ps.length) (hj : j < (ess ps[i]).length) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let eIdx := ps.length + essOffset ps ess i + j
    eIdx < I.edges.length ∧
      ∀ (he : eIdx < I.edges.length),
        I.edges[eIdx]'he =
          arc ps[i] (ess ps[i])[j] (weight ps[i]) (crt ps[i] (ess ps[i])[j]) := by
  intro I eIdx
  let pre := ps.map (fun v => arc n v (weight v) 0)
  let mid := ps.flatMap (fun v => (ess v).map fun t => arc v t (weight v) (crt v t))
  let suf := (ts.zip caps).map (fun tc => arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0)
  have hpre_len : pre.length = ps.length := List.length_map _
  have hmid_len : mid.length = essTotal ps ess := by
    simp only [mid, List.length_flatMap, List.length_map, essTotal]
  have hmid_lt : essOffset ps ess i + j < mid.length := by
    rw [hmid_len]
    have h1 := essOffset_succ (ess := ess) hi
    have h2 := essOffset_le_essTotal ps ess (i + 1)
    omega
  have hedges : I.edges = pre ++ mid ++ suf := rfl
  have hlt1 : eIdx < (pre ++ mid).length := by rw [List.length_append, hpre_len]; omega
  refine ⟨by rw [hedges, List.length_append]; omega, fun he => ?_⟩
  have hget : (pre ++ mid ++ suf)[eIdx]'(hedges ▸ he) =
      mid[essOffset ps ess i + j]'hmid_lt := by
    rw [List.getElem_append_left hlt1, List.getElem_append_right (by rw [hpre_len]; omega)]
    congr 1
    rw [hpre_len]; omega
  exact hget.trans (splitCost_mid_edges_getElem hi hj)

/-- Helper: sum of a nonnegative indicator over `l.zip vals` vanishes if no edge matches `(u, w)`.
-/
private theorem edgeFlowOn_eq_zero_of_forall_ne {edges : List Edge} {vals : List ℤ} {u w : ℕ}
    (hne : ∀ e ∈ edges, ¬ (e.tail = u ∧ e.head = w)) :
    edgeFlowOn edges vals u w = 0 := by
  unfold edgeFlowOn
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨ef, hef, rfl⟩ := List.mem_map.mp hx
  have hne' := hne ef.1 (List.of_mem_zip hef).left
  simp only [hne', ↓reduceIte]

/-- On `splitCostFlowInstance`, if `u < n`, `w < n`, and `¬ (u ∈ ps ∧ w ∈ ess u)`, then
`edgeFlowOn I.edges vals u w = 0`. -/
theorem edgeFlowOn_splitCost_eq_zero {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {vals : List ℤ} {u w : ℕ}
    (hu : u < n) (hw : w < n) (hnot : ¬ (u ∈ ps ∧ w ∈ ess u)) :
    edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals u w = 0 := by
  refine edgeFlowOn_eq_zero_of_forall_ne fun e he hmatch => ?_
  unfold splitCostFlowInstance at he; dsimp only at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨v, _, rfl⟩ | ⟨v, hv, t, ht, rfl⟩) | ⟨tc, _, rfl⟩
  · simp only [arc] at hmatch; omega
  · simp only [arc] at hmatch
    exact hnot ⟨hmatch.left ▸ hv, hmatch.left ▸ hmatch.right ▸ ht⟩
  · simp only [arc] at hmatch; omega

/-- Helper: when a list of pairs has a unique matching index `idx`, the indicator sum picks out
`vals[idx].toNat`. -/
private theorem edgeFlowOn_eq_unique_getElem {edges : List Edge} {vals : List ℤ}
    (hlen : vals.length = edges.length) {u w idx : ℕ} (hidx : idx < edges.length)
    (hmatch : edges[idx].tail = u ∧ edges[idx].head = w)
    (huniq : ∀ k (hk : k < edges.length), edges[k].tail = u → edges[k].head = w → k = idx) :
    edgeFlowOn edges vals u w = (vals[idx]'(hlen ▸ hidx)).toNat := by
  unfold edgeFlowOn
  have hzip_len : (edges.zip vals).length = edges.length := by
    rw [List.length_zip, hlen, min_self]
  have hmap : ((edges.zip vals).map fun ef =>
      if ef.1.tail = u ∧ ef.1.head = w then ef.2.toNat else 0) =
      (List.range edges.length).map fun k =>
        if k = idx then (vals[idx]'(hlen ▸ hidx)).toNat else 0 := by
    refine List.ext_getElem (by simp only [List.length_map, hzip_len, List.length_range])
      fun k hk _ => ?_
    simp only [List.length_map, hzip_len] at hk
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    by_cases hkeq : k = idx
    · subst hkeq; simp only [hmatch, and_self, ↓reduceIte]
    · have hne : ¬ (edges[k].tail = u ∧ edges[k].head = w) := fun hm =>
        hkeq (huniq k hk hm.left hm.right)
      simp only [hne, hkeq, ↓reduceIte]
  rw [hmap]
  have hsum : ∀ (m : ℕ),
      ((List.range m).map fun k => if k = idx then (vals[idx]'(hlen ▸ hidx)).toNat else 0).sum =
      if idx < m then (vals[idx]'(hlen ▸ hidx)).toNat else 0 := by
    intro m; induction m with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.not_lt_zero, ↓reduceIte]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih]
      by_cases hm : idx = m
      · subst hm; simp only [lt_irrefl, ↓reduceIte, zero_add, Nat.lt_succ_self]
      · have hne : m ≠ idx := Ne.symm hm
        simp only [hne, ↓reduceIte, add_zero]
        by_cases hlt : idx < m
        · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
        · have hnot : ¬ (idx < m + 1) := by omega
          simp only [hlt, hnot, ↓reduceIte]
  rw [hsum edges.length, ite_eq_left hidx]

/-- Helper: every index `r < essTotal ps ess` decomposes as `essOffset ps ess i' + j'`. -/
private theorem exists_essOffset_add {ps : List ℕ} {ess : ℕ → List ℕ} {r : ℕ}
    (hr : r < essTotal ps ess) :
    ∃ i' j', ∃ (hi' : i' < ps.length), j' < (ess ps[i']).length ∧
      r = essOffset ps ess i' + j' := by
  have haux : ∀ m ≤ ps.length, r < essOffset ps ess m →
      ∃ i' j', ∃ (hi' : i' < ps.length), j' < (ess ps[i']).length ∧
        r = essOffset ps ess i' + j' := by
    intro m; induction m with
    | zero => intro _ h0; rw [essOffset_zero] at h0; omega
    | succ m ih =>
      intro hm hrm
      by_cases hlt : r < essOffset ps ess m
      · exact ih (by omega) hlt
      · have hm' : m < ps.length := by omega
        rw [essOffset_succ hm'] at hrm
        exact ⟨m, r - essOffset ps ess m, hm', by omega, by omega⟩
  exact haux ps.length le_rfl (by rw [essOffset_length]; exact hr)

/-- Helper: any edge of `splitCostFlowInstance` whose endpoints both lie below `n` must lie in the
middle block `[ps.length, ps.length + essTotal ps ess)`. -/
private theorem splitCost_middle_edge_range {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {k : ℕ}
    (hk : k < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (htail_lt : (splitCostFlowInstance n ps ts caps weight crt ess).edges[k].tail < n)
    (hhead_lt : (splitCostFlowInstance n ps ts caps weight crt ess).edges[k].head < n) :
    ps.length ≤ k ∧ k < ps.length + essTotal ps ess := by
  let pre := ps.map (fun v => arc n v (weight v) 0)
  let mid := ps.flatMap (fun v => (ess v).map fun t => arc v t (weight v) (crt v t))
  let suf := (ts.zip caps).map (fun tc => arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0)
  have hpre_len : pre.length = ps.length := List.length_map _
  have hmid_len : mid.length = essTotal ps ess := by
    simp only [mid, List.length_flatMap, List.length_map, essTotal]
  have hedges : (splitCostFlowInstance n ps ts caps weight crt ess).edges = pre ++ mid ++ suf := rfl
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hlt' : k < pre.length := by omega
    have hget : (splitCostFlowInstance n ps ts caps weight crt ess).edges[k]'hk = pre[k]'hlt' := by
      have h1 : (pre ++ mid ++ suf)[k]'(hedges ▸ hk) = pre[k]'hlt' := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left hlt']
      exact h1
    rw [hget] at htail_lt; simp only [pre, List.getElem_map, arc] at htail_lt; omega
  · by_contra hge
    have hge' : (pre ++ mid).length ≤ k := by rw [List.length_append, hpre_len]; omega
    have hget : (splitCostFlowInstance n ps ts caps weight crt ess).edges[k]'hk =
        suf[k - (pre ++ mid).length]'(by rw [hedges, List.length_append] at hk; omega) :=
      List.getElem_append_right hge'
    rw [hget] at hhead_lt; simp only [suf, List.getElem_map, arc] at hhead_lt; omega

/-- Helper: decomposing an index into `ps.flatMap ess` recovers `(pIdx, j)` uniquely under
`SplitCostNetValid`. -/
private theorem splitCost_middle_edge_unique {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} (hv : SplitCostNetValid n ps ts caps ess)
    {i j k : ℕ} (hi : i < ps.length) (hj : j < (ess ps[i]).length)
    (hk : k < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (htail : (splitCostFlowInstance n ps ts caps weight crt ess).edges[k].tail = ps[i])
    (hhead : (splitCostFlowInstance n ps ts caps weight crt ess).edges[k].head = (ess ps[i])[j]) :
    k = ps.length + essOffset ps ess i + j := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  have hpi_lt : ps[i] < n := hv.ps_lt ps[i] (List.getElem_mem hi)
  have htj_lt : (ess ps[i])[j] < n :=
    hv.ts_lt _ (hv.ess_subset ps[i] (List.getElem_mem hi) _ (List.getElem_mem hj))
  have ⟨hk_ge, hk_lt⟩ := splitCost_middle_edge_range hk (htail.symm ▸ hpi_lt) (hhead.symm ▸ htj_lt)
  obtain ⟨i', j', hi', hj', hr_eq⟩ :=
    exists_essOffset_add (ps := ps) (ess := ess) (r := k - ps.length) (by omega)
  have hk_eq : k = ps.length + essOffset ps ess i' + j' := by omega
  have hedge := (splitCost_middle_edge_at (n := n) (ts := ts) (caps := caps) (weight := weight)
    (crt := crt) hi' hj').right (hk_eq ▸ hk)
  have h1 : I.edges[k]'hk = I.edges[ps.length + essOffset ps ess i' + j']'(hk_eq ▸ hk) := by
    congr 1
  have htail' : ps[i'] = ps[i] := by rw [h1, hedge] at htail; exact htail
  have hi_eq : i' = i := (List.Nodup.getElem_inj_iff hv.ps_nodup).mp htail'
  subst hi_eq
  have hhead' : (ess ps[i'])[j'] = (ess ps[i'])[j] := by rw [h1, hedge] at hhead; exact hhead
  have hj_eq : j' = j :=
    (List.Nodup.getElem_inj_iff (hv.ess_nodup ps[i'] (List.getElem_mem hi'))).mp hhead'
  subst hj_eq
  exact hk_eq

/-- Exact edge-index formula for `edgeFlowOn` on `splitCostFlowInstance`: under
`SplitCostNetValid`, the flow on `(ps[i], (ess ps[i])[j])` equals
`vals[ps.length + essOffset ps ess i + j].toNat`. -/
theorem edgeFlowOn_splitCost_eq_getElem {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} (hv : SplitCostNetValid n ps ts caps ess)
    {vals : List ℤ} (hlen : vals.length = (splitCostFlowInstance n ps ts caps weight crt ess).m)
    {i j : ℕ} (hi : i < ps.length) (hj : j < (ess ps[i]).length) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let eIdx := ps.length + essOffset ps ess i + j
    edgeFlowOn I.edges vals ps[i] (ess ps[i])[j] =
      (vals[eIdx]'(by
        have hlt := (splitCost_middle_edge_at (n := n) (ts := ts) (caps := caps)
          (weight := weight) (crt := crt) hi hj).left
        exact hlen.symm ▸ hlt)).toNat := by
  intro I eIdx
  have hm := splitCost_middle_edge_at (n := n) (ts := ts) (caps := caps) (weight := weight)
    (crt := crt) hi hj
  refine edgeFlowOn_eq_unique_getElem hlen hm.left ?_ ?_
  · rw [hm.right hm.left]; exact ⟨rfl, rfl⟩
  · intro k hk ht hh
    exact splitCost_middle_edge_unique hv hi hj hk ht hh

/-! ## Announced routine specification structures -/

/-- Postcondition for the core split-assignment flow routine `splitCostFromEss` (used directly by
Algorithm 4's safe-edge step and by Proposition 3.6): given precomputed `HoldsEssCSR`, held
capacities/weights, and single-word costs `HoldsWordCosts`, it runs `callFlow F` on
`I = splitCostFlowInstance n ps ts caps weight crt ess` and extracts `HoldsPosMatrix` and
`HoldsFlowPtrMatrix` when feasible. -/
structure SplitCostFromEssPost (F : FlowOracle) (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) (mem₀ mem : ℕ → ℕ)
    (fr₀ fr' feasible ell' posMat ptrMat : ℕ) : Prop where
  /-- Frontier does not decrease. -/
  fr_le : fr₀ ≤ fr'
  /-- Memory strictly below `fr₀` is unchanged. -/
  mem_frame : ∀ a < fr₀, mem a = mem₀ a
  /-- Frontier invariant: all cells at or above `fr'` hold `0`. -/
  zero_above : ZeroAbove mem fr'
  /-- `feasible = 0` iff `I` is infeasible; `feasible = 1` iff `I` is feasible, in which case
  `posMat` holds the `0/1` positivity matrix of `splitMatrixOfFlow` and `ptrMat` holds pointers
  to the base-`2 ^ I.limbWidth` flow values. -/
  result :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    (feasible = 0 ∧ decodeFlowAnswer I (F.answer I) = none) ∨
    (feasible = 1 ∧ ell' = I.limbWidth ∧
      ∃ vals, decodeFlowAnswer I (F.answer I) = some vals ∧
        HoldsPosMatrix mem posMat n ts.length ts
          (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
        HoldsFlowPtrMatrix mem ptrMat n ts.length I.limbWidth fr' ts I.edges vals)

/-- Postcondition for the Proposition 3.6 output writer: produces the length-prefixed word list
`decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))` at `outAddr`, preserving
memory below `fr₀` and zeroing above `fr'`. -/
structure SplitCostOutputPost (F : FlowOracle) (x : SplitCostInput) (ess : ℕ → List ℕ)
    (mem₀ mem : ℕ → ℕ) (fr₀ fr' outAddr : ℕ) : Prop where
  /-- Frontier does not decrease. -/
  fr_le : fr₀ ≤ fr'
  /-- Memory strictly below `fr₀` is unchanged. -/
  mem_frame : ∀ a < fr₀, mem a = mem₀ a
  /-- Frontier invariant: all cells at or above `fr'` hold `0`. -/
  zero_above : ZeroAbove mem fr'
  /-- The output list lies below `fr'`. -/
  out_end_le : outAddr + 1 +
    (decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))).length ≤ fr'
  /-- The length-prefixed list at `outAddr` equals `decodedSplitCostOutput`. -/
  output_eq : outputList mem outAddr =
    decodedSplitCostOutput x ess (F.answer (splitCostInputInstance x ess))

/-! ## Register-index comparison helpers -/

/-- Lift a numeric bound `a < b` to `(⟨a, ha⟩ : Fin m).val < b`. -/
theorem fin_lt_of_val {m a b : ℕ} {ha : a < m} (h : a < b) : (⟨a, ha⟩ : Fin m).val < b := h

/-- Any `Fin m` register with index `< a` is distinct from `⟨a, ha⟩`. -/
theorem fin_ne_mk_of_lt {m a : ℕ} {ha : a < m} {r : Fin m} (hr : r.val < a) : r ≠ ⟨a, ha⟩ :=
  fun h => by subst h; exact Nat.lt_irrefl a hr

end Papers.arxiv_2608_30945.RAM.SplitCost

end
