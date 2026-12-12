/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
public import Papers.arxiv_2608_30945.Statement.Instance

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Register allocation and memory layout for the word-RAM DAG program

This file fixes the `40`-register file (`DAGProgram.Reg`), the contiguous memory layout above the
input `I.words` (`termBase` through `heapDataBase` and `topAddr`), the word-size envelope
(`FitsEnvelope`), and helper lemmas for reading `Data.init I.words` and checking `logWidth 4`.

## Memory map

On a valid weighted instance `I` with `n = I.n`, `k = I.terminals.length`, and `m = I.m`,
`I.words` has length `N = 2 + 2 k + 2 n + m`, so `Data.init I.words` stores `N` at address `0`,
`n` at `1`, `k` at `2`, the input arrays at `3 .. 2 + 2 k + 2 n + m`, and `0` at every address
`≥ outBase = 3 + 2 k + 2 n + m`.

Above `outBase`, the arrays are laid out contiguously:
* `outBase` (`1` word): output length header `n`;
* `partBase` (`n` words): output partition `part[0..n-1]`;
* `isTermBase` (`n` words): `0/1` terminal indicator;
* `fwdOffBase` (`n + 1` words): prefix sums of out-degrees (`fwdOff[n] = m`);
* `inDegBase` (`n` words): non-terminal in-degrees for Kahn's algorithm;
* `queueBase` (`n` words): FIFO queue for Kahn's algorithm;
* `rankBase` (`n` words): canonical topological rank of each vertex;
* `revOffBase` (`n + 1` words): reverse CSR offsets of non-terminal in-neighbours;
* `revCurBase` (`n` words): reverse CSR write cursors;
* `revEdgeBase` (`m` words): reverse CSR non-terminal in-neighbour edges;
* `usedBase` (`n` words): `0/1` used-vertex indicator `χ`;
* `remCapBase` (`k` words): residual capacities `ĉ`;
* `heapSizeBase` (`k` words): current sizes of the `k` binary min-heaps `H_0, …, H_{k-1}`;
* `inHeapBase` (`k * n` words): `0/1` deduplication table (zero-initialized for free);
* `heapDataBase` (`k * (n + 1)` words): 1-indexed binary min-heap storage, stride `n + 1`.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM

/-! ### Register file (`Fin 40`) -/

/- Named register indices for the 40-register word-RAM implementation of `GLDAGPartition`.
Band 0 (`0..25`) holds immutable constants and base addresses; Band 1 (`26..31`) holds outer-loop
state preserved by heap operations; Band 2 (`32..39`) holds heap and inner scratch registers. -/
namespace Reg

/-- Constant `0`. -/
abbrev cZero : Fin 40 := ⟨0, by decide⟩
/-- Constant `1`. -/
abbrev cOne : Fin 40 := ⟨1, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 40 := ⟨2, by decide⟩
/-- Terminal count `k`. -/
abbrev rK : Fin 40 := ⟨3, by decide⟩
/-- Edge count `m`. -/
abbrev rM : Fin 40 := ⟨4, by decide⟩
/-- Base address of input terminals (`3`). -/
abbrev rTermB : Fin 40 := ⟨5, by decide⟩
/-- Base address of input capacities (`3 + k`). -/
abbrev rCapB : Fin 40 := ⟨6, by decide⟩
/-- Base address of input weights (`3 + 2 k`). -/
abbrev rWtB : Fin 40 := ⟨7, by decide⟩
/-- Base address of input out-degrees (`3 + 2 k + n`). -/
abbrev rDegB : Fin 40 := ⟨8, by decide⟩
/-- Base address of input flat out-neighbour array (`3 + 2 k + 2 n`). -/
abbrev rEdgeB : Fin 40 := ⟨9, by decide⟩
/-- Output header address (`3 + 2 k + 2 n + m`). -/
abbrev rOutB : Fin 40 := ⟨10, by decide⟩
/-- Base address of output `part` array (`outBase + 1`). -/
abbrev rPartB : Fin 40 := ⟨11, by decide⟩
/-- Base address of `isTerm` array. -/
abbrev rIsTermB : Fin 40 := ⟨12, by decide⟩
/-- Base address of forward CSR offsets `fwdOff`. -/
abbrev rFwdOffB : Fin 40 := ⟨13, by decide⟩
/-- Base address of `inDeg` array. -/
abbrev rInDegB : Fin 40 := ⟨14, by decide⟩
/-- Base address of Kahn FIFO `queue` array. -/
abbrev rQueueB : Fin 40 := ⟨15, by decide⟩
/-- Base address of canonical topological `rank` array. -/
abbrev rRankB : Fin 40 := ⟨16, by decide⟩
/-- Base address of reverse CSR offsets `revOff`. -/
abbrev rRevOffB : Fin 40 := ⟨17, by decide⟩
/-- Base address of reverse CSR cursors `revCur`. -/
abbrev rRevCurB : Fin 40 := ⟨18, by decide⟩
/-- Base address of reverse CSR edges `revEdge`. -/
abbrev rRevEdgeB : Fin 40 := ⟨19, by decide⟩
/-- Base address of `used` array (`χ`). -/
abbrev rUsedB : Fin 40 := ⟨20, by decide⟩
/-- Base address of `remCap` array (`ĉ`). -/
abbrev rRemCapB : Fin 40 := ⟨21, by decide⟩
/-- Base address of `heapSize` array. -/
abbrev rHeapSzB : Fin 40 := ⟨22, by decide⟩
/-- Base address of `inHeap` 2D deduplication table. -/
abbrev rInHeapB : Fin 40 := ⟨23, by decide⟩
/-- Base address of `heapData` 2D 1-indexed binary heap storage. -/
abbrev rHeapDatB : Fin 40 := ⟨24, by decide⟩
/-- Heap row stride `n + 1`. -/
abbrev rStride : Fin 40 := ⟨25, by decide⟩

/-- Band 1: active terminal pointer `curTerm` (or Kahn `qHead`, or loop index). -/
abbrev rCurTerm : Fin 40 := ⟨26, by decide⟩
/-- Band 1: remaining non-terminal count `rem` (or Kahn `qTail`). -/
abbrev rRem : Fin 40 := ⟨27, by decide⟩
/-- Band 1: outer done flag (or Kahn `emitIdx`). -/
abbrev rOuterDone : Fin 40 := ⟨28, by decide⟩
/-- Band 1: edge-scan loop index `j`. -/
abbrev rJ : Fin 40 := ⟨29, by decide⟩
/-- Band 1: edge-scan loop upper bound `jEnd`. -/
abbrev rJEnd : Fin 40 := ⟨30, by decide⟩
/-- Band 1: vertex argument/result `p` for heap push/pop. -/
abbrev rP : Fin 40 := ⟨31, by decide⟩

/-- Band 2: current heap base `heapDataBase + i * (n + 1)`. -/
abbrev rHBase : Fin 40 := ⟨32, by decide⟩
/-- Band 2: current heap size `sz`. -/
abbrev rSz : Fin 40 := ⟨33, by decide⟩
/-- Band 2: sift position `pos` or scratch register. -/
abbrev rPos : Fin 40 := ⟨34, by decide⟩
/-- Band 2: parent/child index `best` or scratch register. -/
abbrev rBest : Fin 40 := ⟨35, by decide⟩
/-- Band 2: scratch value/address 1. -/
abbrev rVal1 : Fin 40 := ⟨36, by decide⟩
/-- Band 2: scratch value/address 2. -/
abbrev rVal2 : Fin 40 := ⟨37, by decide⟩
/-- Band 2: scratch key/address 1. -/
abbrev rKey1 : Fin 40 := ⟨38, by decide⟩
/-- Band 2: scratch key/address 2. -/
abbrev rKey2 : Fin 40 := ⟨39, by decide⟩

end Reg

/-! ### Memory layout addresses -/

/-- Base address of the input terminals list in `Data.init I.words`. -/
@[expose] def termBase (_n _k _m : ℕ) : ℕ := 3
/-- Base address of the input capacities list in `Data.init I.words`. -/
@[expose] def capBase (_n k _m : ℕ) : ℕ := 3 + k
/-- Base address of the input weights list in `Data.init I.words`. -/
@[expose] def wtBase (_n k _m : ℕ) : ℕ := 3 + 2 * k
/-- Base address of the input out-degrees list in `Data.init I.words`. -/
@[expose] def degBase (n k _m : ℕ) : ℕ := 3 + 2 * k + n
/-- Base address of the input flat out-neighbour list in `Data.init I.words`. -/
@[expose] def edgeBase (n k _m : ℕ) : ℕ := 3 + 2 * k + 2 * n
/-- Output header address (`1 + I.words.length`). -/
@[expose] def outBase (n k m : ℕ) : ℕ := 3 + 2 * k + 2 * n + m
/-- Base address of the output `part` array (`outBase + 1`). -/
@[expose] def partBase (n k m : ℕ) : ℕ := outBase n k m + 1
/-- Base address of the `isTerm` indicator array. -/
@[expose] def isTermBase (n k m : ℕ) : ℕ := partBase n k m + n
/-- Base address of the forward CSR offset array `fwdOff` (`n + 1` words). -/
@[expose] def fwdOffBase (n k m : ℕ) : ℕ := isTermBase n k m + n
/-- Base address of the Kahn `inDeg` array (`n` words). -/
@[expose] def inDegBase (n k m : ℕ) : ℕ := fwdOffBase n k m + (n + 1)
/-- Base address of the Kahn FIFO `queue` array (`n` words). -/
@[expose] def queueBase (n k m : ℕ) : ℕ := inDegBase n k m + n
/-- Base address of the canonical topological `rank` array (`n` words). -/
@[expose] def rankBase (n k m : ℕ) : ℕ := queueBase n k m + n
/-- Base address of the reverse CSR offset array `revOff` (`n + 1` words). -/
@[expose] def revOffBase (n k m : ℕ) : ℕ := rankBase n k m + n
/-- Base address of the reverse CSR cursor array `revCur` (`n` words). -/
@[expose] def revCurBase (n k m : ℕ) : ℕ := revOffBase n k m + (n + 1)
/-- Base address of the reverse CSR edge array `revEdge` (`m` words). -/
@[expose] def revEdgeBase (n k m : ℕ) : ℕ := revCurBase n k m + n
/-- Base address of the `used` indicator array `χ` (`n` words). -/
@[expose] def usedBase (n k m : ℕ) : ℕ := revEdgeBase n k m + m
/-- Base address of the residual capacity array `remCap` (`k` words). -/
@[expose] def remCapBase (n k m : ℕ) : ℕ := usedBase n k m + n
/-- Base address of the `heapSize` array (`k` words). -/
@[expose] def heapSizeBase (n k m : ℕ) : ℕ := remCapBase n k m + k
/-- Base address of the `inHeap` deduplication table (`k * n` words). -/
@[expose] def inHeapBase (n k m : ℕ) : ℕ := heapSizeBase n k m + k
/-- Base address of the 1-indexed binary heap storage `heapData` (`k * (n + 1)` words). -/
@[expose] def heapDataBase (n k m : ℕ) : ℕ := inHeapBase n k m + k * n
/-- One past the highest address accessed by the program. -/
@[expose] def topAddr (n k m : ℕ) : ℕ := heapDataBase n k m + k * (n + 1)

/-- Closed form of `topAddr n k m`. -/
theorem topAddr_eq (n k m : ℕ) :
    topAddr n k m = 6 + 5 * k + 11 * n + 2 * m + 2 * (k * n) := by
  unfold topAddr heapDataBase inHeapBase heapSizeBase remCapBase usedBase revEdgeBase
    revCurBase revOffBase rankBase queueBase inDegBase fwdOffBase isTermBase partBase outBase
  linarith

/-! ### Band-0 register invariant and input-memory invariant -/

/-- Band 0 registers (`0..25`) hold the constants and layout bases for `(n, k, m)`. -/
structure LayoutRegs (n k m : ℕ) (x : Data 40) : Prop where
  /-- `cZero = 0`. -/
  regs_cZero_eq : x.regs Reg.cZero = 0
  /-- `cOne = 1`. -/
  regs_cOne_eq : x.regs Reg.cOne = 1
  /-- `rN = n`. -/
  regs_rN_eq : x.regs Reg.rN = n
  /-- `rK = k`. -/
  regs_rK_eq : x.regs Reg.rK = k
  /-- `rM = m`. -/
  regs_rM_eq : x.regs Reg.rM = m
  /-- `rTermB = termBase`. -/
  regs_rTermB_eq : x.regs Reg.rTermB = termBase n k m
  /-- `rCapB = capBase`. -/
  regs_rCapB_eq : x.regs Reg.rCapB = capBase n k m
  /-- `rWtB = wtBase`. -/
  regs_rWtB_eq : x.regs Reg.rWtB = wtBase n k m
  /-- `rDegB = degBase`. -/
  regs_rDegB_eq : x.regs Reg.rDegB = degBase n k m
  /-- `rEdgeB = edgeBase`. -/
  regs_rEdgeB_eq : x.regs Reg.rEdgeB = edgeBase n k m
  /-- `rOutB = outBase`. -/
  regs_rOutB_eq : x.regs Reg.rOutB = outBase n k m
  /-- `rPartB = partBase`. -/
  regs_rPartB_eq : x.regs Reg.rPartB = partBase n k m
  /-- `rIsTermB = isTermBase`. -/
  regs_rIsTermB_eq : x.regs Reg.rIsTermB = isTermBase n k m
  /-- `rFwdOffB = fwdOffBase`. -/
  regs_rFwdOffB_eq : x.regs Reg.rFwdOffB = fwdOffBase n k m
  /-- `rInDegB = inDegBase`. -/
  regs_rInDegB_eq : x.regs Reg.rInDegB = inDegBase n k m
  /-- `rQueueB = queueBase`. -/
  regs_rQueueB_eq : x.regs Reg.rQueueB = queueBase n k m
  /-- `rRankB = rankBase`. -/
  regs_rRankB_eq : x.regs Reg.rRankB = rankBase n k m
  /-- `rRevOffB = revOffBase`. -/
  regs_rRevOffB_eq : x.regs Reg.rRevOffB = revOffBase n k m
  /-- `rRevCurB = revCurBase`. -/
  regs_rRevCurB_eq : x.regs Reg.rRevCurB = revCurBase n k m
  /-- `rRevEdgeB = revEdgeBase`. -/
  regs_rRevEdgeB_eq : x.regs Reg.rRevEdgeB = revEdgeBase n k m
  /-- `rUsedB = usedBase`. -/
  regs_rUsedB_eq : x.regs Reg.rUsedB = usedBase n k m
  /-- `rRemCapB = remCapBase`. -/
  regs_rRemCapB_eq : x.regs Reg.rRemCapB = remCapBase n k m
  /-- `rHeapSzB = heapSizeBase`. -/
  regs_rHeapSzB_eq : x.regs Reg.rHeapSzB = heapSizeBase n k m
  /-- `rInHeapB = inHeapBase`. -/
  regs_rInHeapB_eq : x.regs Reg.rInHeapB = inHeapBase n k m
  /-- `rHeapDatB = heapDataBase`. -/
  regs_rHeapDatB_eq : x.regs Reg.rHeapDatB = heapDataBase n k m
  /-- `rStride = n + 1`. -/
  regs_rStride_eq : x.regs Reg.rStride = n + 1

/-- `LayoutRegs` transfers along any execution that preserves Band 0 (`r.val < 26`). -/
theorem LayoutRegs.of_eq {n k m : ℕ} {x y : Data 40} (h : LayoutRegs n k m x)
    (heq : ∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) : LayoutRegs n k m y where
  regs_cZero_eq := (heq _ (by decide)).trans h.regs_cZero_eq
  regs_cOne_eq := (heq _ (by decide)).trans h.regs_cOne_eq
  regs_rN_eq := (heq _ (by decide)).trans h.regs_rN_eq
  regs_rK_eq := (heq _ (by decide)).trans h.regs_rK_eq
  regs_rM_eq := (heq _ (by decide)).trans h.regs_rM_eq
  regs_rTermB_eq := (heq _ (by decide)).trans h.regs_rTermB_eq
  regs_rCapB_eq := (heq _ (by decide)).trans h.regs_rCapB_eq
  regs_rWtB_eq := (heq _ (by decide)).trans h.regs_rWtB_eq
  regs_rDegB_eq := (heq _ (by decide)).trans h.regs_rDegB_eq
  regs_rEdgeB_eq := (heq _ (by decide)).trans h.regs_rEdgeB_eq
  regs_rOutB_eq := (heq _ (by decide)).trans h.regs_rOutB_eq
  regs_rPartB_eq := (heq _ (by decide)).trans h.regs_rPartB_eq
  regs_rIsTermB_eq := (heq _ (by decide)).trans h.regs_rIsTermB_eq
  regs_rFwdOffB_eq := (heq _ (by decide)).trans h.regs_rFwdOffB_eq
  regs_rInDegB_eq := (heq _ (by decide)).trans h.regs_rInDegB_eq
  regs_rQueueB_eq := (heq _ (by decide)).trans h.regs_rQueueB_eq
  regs_rRankB_eq := (heq _ (by decide)).trans h.regs_rRankB_eq
  regs_rRevOffB_eq := (heq _ (by decide)).trans h.regs_rRevOffB_eq
  regs_rRevCurB_eq := (heq _ (by decide)).trans h.regs_rRevCurB_eq
  regs_rRevEdgeB_eq := (heq _ (by decide)).trans h.regs_rRevEdgeB_eq
  regs_rUsedB_eq := (heq _ (by decide)).trans h.regs_rUsedB_eq
  regs_rRemCapB_eq := (heq _ (by decide)).trans h.regs_rRemCapB_eq
  regs_rHeapSzB_eq := (heq _ (by decide)).trans h.regs_rHeapSzB_eq
  regs_rInHeapB_eq := (heq _ (by decide)).trans h.regs_rInHeapB_eq
  regs_rHeapDatB_eq := (heq _ (by decide)).trans h.regs_rHeapDatB_eq
  regs_rStride_eq := (heq _ (by decide)).trans h.regs_rStride_eq

/-- Forward CSR prefix offset: sum of out-degrees of vertices `0, …, u - 1`. -/
@[expose] def fwdOffset (adj : List (List ℕ)) (u : ℕ) : ℕ :=
  ((adj.take u).map List.length).sum

/-- `fwdOffset adj 0 = 0`. -/
theorem fwdOffset_zero (adj : List (List ℕ)) : fwdOffset adj 0 = 0 := by
  simp only [fwdOffset, List.take_zero, List.map_nil, List.sum_nil]

/-- `fwdOffset adj (u + 1) = fwdOffset adj u + adj[u].length` for `u < adj.length`. -/
theorem fwdOffset_succ {adj : List (List ℕ)} {u : ℕ} (hu : u < adj.length) :
    fwdOffset adj (u + 1) = fwdOffset adj u + adj[u].length := by
  simp only [fwdOffset, List.take_succ_eq_append_getElem hu, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- `fwdOffset adj adj.length = (adj.map List.length).sum`. -/
theorem fwdOffset_length (adj : List (List ℕ)) :
    fwdOffset adj adj.length = (adj.map List.length).sum := by
  simp only [fwdOffset, List.take_length]

/-- `fwdOffset adj` is monotone. -/
theorem fwdOffset_mono (adj : List (List ℕ)) {u v : ℕ} (huv : u ≤ v) :
    fwdOffset adj u ≤ fwdOffset adj v := by
  induction huv with
  | refl => exact le_rfl
  | @step b hle ih =>
    by_cases hb : b < adj.length
    · rw [fwdOffset_succ hb]; omega
    · have h1 : adj.take (b + 1) = adj := List.take_of_length_le (by omega)
      have h2 : adj.take b = adj := List.take_of_length_le (by omega)
      simpa only [fwdOffset, h1, h2] using ih

/-- Indexing into `adj.flatten` at `fwdOffset adj u + j` gives `adj[u][j]`. -/
theorem getElem_flatten_fwdOffset {adj : List (List ℕ)} {u j : ℕ}
    (hu : u < adj.length) (hj : j < adj[u].length) :
    have hlt : fwdOffset adj u + j < adj.flatten.length := by
      rw [List.length_flatten]
      have h1 := fwdOffset_succ hu
      have h2 := fwdOffset_mono adj (by omega : u + 1 ≤ adj.length)
      rw [fwdOffset_length] at h2
      omega
    adj.flatten[fwdOffset adj u + j]'hlt = adj[u][j] := by
  have hsplit : adj = adj.take u ++ adj[u] :: adj.drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u adj]
    rw [List.drop_eq_getElem_cons hu]
  have hlen : (adj.take u).flatten.length = fwdOffset adj u := by
    rw [List.length_flatten, fwdOffset]
  have hflat : adj.flatten = (adj.take u).flatten ++ adj[u] ++ (adj.drop (u + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  intro hlt
  have hlt1 : fwdOffset adj u + j < ((adj.take u).flatten ++ adj[u]).length := by
    rw [List.length_append, hlen]; omega
  calc adj.flatten[fwdOffset adj u + j]'hlt
      = ((adj.take u).flatten ++ adj[u] ++ (adj.drop (u + 1)).flatten)[fwdOffset adj u + j]'(by
          rw [← hflat]; exact hlt) := by simp only [hflat]
    _ = ((adj.take u).flatten ++ adj[u])[fwdOffset adj u + j]'hlt1 :=
        List.getElem_append_left hlt1
    _ = adj[u][fwdOffset adj u + j - (adj.take u).flatten.length]'(by omega) :=
        List.getElem_append_right (by omega)
    _ = adj[u][j] := by simp only [hlen, Nat.add_sub_cancel_left]

/-! ### Reading `Data.init I.words` -/

/-- For a valid `WeightedInstance`, `I.terminals.length ≤ I.n`. -/
theorem terminals_length_le_n {I : WeightedInstance} (h : I.IsValid) :
    I.terminals.length ≤ I.n := by
  have hsub : I.terminals.toFinset ⊆ Finset.range I.n := by
    intro t ht
    rw [List.mem_toFinset] at ht
    exact Finset.mem_range.mpr (h.data.terminals_lt t ht)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.data.terminals_nodup, Finset.card_range] at hcard
  exact hcard

/-- For a valid `WeightedInstance`, `I.words.length = 2 + 2 * k + 2 * n + m`. -/
theorem words_length_eq {I : WeightedInstance} (h : I.IsValid) :
    I.words.length = 2 + 2 * I.terminals.length + 2 * I.n + I.m := by
  simp only [WeightedInstance.words, WeightedInstance.m, WeightedInstance.n, List.length_cons,
    List.length_append, List.length_map, List.length_flatten, h.data.capacities_length,
    h.weights_length]
  omega

/-- The word-size envelope sufficient for every address and intermediate value of the program. -/
@[expose] def FitsEnvelope (I : WeightedInstance) (w : ℕ) : Prop :=
  Fits w (topAddr I.n I.terminals.length I.m + 10)

/-- At word width `w ≥ logWidth 4 I.words.length`, `FitsEnvelope I w` holds for any valid
weighted instance `I`. -/
theorem fitsEnvelope_of_logWidth {I : WeightedInstance} {w : ℕ}
    (h : I.IsValid) (hw : logWidth 4 I.words.length ≤ w) :
    FitsEnvelope I w := by
  have hlen : I.words.length = 2 + 2 * I.terminals.length + 2 * I.n + I.m := words_length_eq h
  set N := I.words.length
  have hN2 : 2 ≤ N := by omega
  have hk : I.terminals.length ≤ N := by omega
  have hn : I.n ≤ N := by omega
  have hm : I.m ≤ N := by omega
  have hkn : I.terminals.length * I.n ≤ N * N := Nat.mul_le_mul hk hn
  have htop : topAddr I.n I.terminals.length I.m + 10 < (N + 1) ^ 4 := by
    rw [topAddr_eq]
    have hsq : 9 * (N + 1) ^ 2 ≤ (N + 1) ^ 4 := by
      have h3 : 9 ≤ (N + 1) ^ 2 := by nlinarith
      calc 9 * (N + 1) ^ 2 ≤ (N + 1) ^ 2 * (N + 1) ^ 2 := Nat.mul_le_mul_right _ h3
        _ = (N + 1) ^ 4 := by ring
    nlinarith
  exact (fits_of_lt_pow htop).trans_le (Nat.pow_le_pow_right Nat.two_pos hw)

/-- Read-only input memory invariant: addresses `1 .. outBase - 1` still hold `I.words`. -/
structure InputMem (I : WeightedInstance) (mem : ℕ → ℕ) : Prop where
  /-- Input terminals at `termBase`. -/
  term : ∀ i (hi : i < I.terminals.length),
    mem (termBase I.n I.terminals.length I.m + i) = I.terminals[i]
  /-- Input capacities at `capBase`. -/
  cap : ∀ i, i < I.terminals.length →
    mem (capBase I.n I.terminals.length I.m + i) = I.capacities.getD i 0
  /-- Input weights at `wtBase`. -/
  wt : ∀ v, v < I.n →
    mem (wtBase I.n I.terminals.length I.m + v) = I.weights.getD v 0
  /-- Input out-degrees at `degBase`. -/
  deg : ∀ v (hv : v < I.n),
    mem (degBase I.n I.terminals.length I.m + v) = I.adj[v].length
  /-- Input flat edges at `edgeBase`. -/
  edge : ∀ j (hj : j < I.m),
    mem (edgeBase I.n I.terminals.length I.m + j) =
      I.adj.flatten[j]'(by simpa only [List.length_flatten, WeightedInstance.m] using hj)

/-- `InputMem` is preserved whenever memory below `outBase` is untouched. -/
theorem InputMem.of_eq_below {I : WeightedInstance} {mem₁ mem₂ : ℕ → ℕ}
    (h : InputMem I mem₁)
    (heq : ∀ a, a < outBase I.n I.terminals.length I.m → mem₂ a = mem₁ a) :
    InputMem I mem₂ where
  term i hi := (heq _ (by unfold termBase outBase; omega)).trans (h.term i hi)
  cap i hi := (heq _ (by unfold capBase outBase; omega)).trans (h.cap i hi)
  wt v hv := (heq _ (by unfold wtBase outBase; omega)).trans (h.wt v hv)
  deg v hv := (heq _ (by unfold degBase outBase; omega)).trans (h.deg v hv)
  edge j hj := (heq _ (by unfold edgeBase outBase; omega)).trans (h.edge j hj)

/-- Helper to index into a 5-part append list. -/
private theorem getElem_init_mem {I : WeightedInstance} {idx : ℕ} (hi : idx < I.words.length) :
    (Data.init I.words : Data 40).mem (idx + 1) = I.words[idx] := by
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Indexing into the five-part tail of `I.words` starting at address `3`. -/
private theorem getElem_init_tail {I : WeightedInstance} {j : ℕ}
    (hj : j < (I.terminals ++ I.capacities ++ I.weights ++ I.adj.map List.length ++
      I.adj.flatten).length) :
    (Data.init I.words : Data 40).mem (3 + j) =
      (I.terminals ++ I.capacities ++ I.weights ++ I.adj.map List.length ++ I.adj.flatten)[j] := by
  have hlt : j + 2 < I.words.length := by
    simp only [WeightedInstance.words, List.length_cons]
    omega
  rw [show 3 + j = (j + 2) + 1 by omega, getElem_init_mem (I := I) hlt]
  rfl

/-- `Data.init I.words` satisfies `InputMem I` for every valid weighted instance `I`. -/
theorem inputMem_init {I : WeightedInstance} (h : I.IsValid) :
    InputMem I (Data.init I.words : Data 40).mem := by
  have hcaplen := h.data.capacities_length
  have hwtlen := h.weights_length
  have hn : I.n = I.adj.length := rfl
  have hm : I.m = I.adj.flatten.length := (List.length_flatten (L := I.adj)).symm
  have htail_len :
      (I.terminals ++ I.capacities ++ I.weights ++ I.adj.map List.length ++ I.adj.flatten).length =
        2 * I.terminals.length + 2 * I.n + I.m := by
    simp only [List.length_append, List.length_map, hcaplen, hwtlen, hn, hm]
    omega
  constructor
  · intro i hi
    rw [show termBase I.n I.terminals.length I.m + i = 3 + i from rfl,
      getElem_init_tail (by omega)]
    simp only [List.append_assoc]; rw [List.getElem_append_left hi]
  · intro i hi
    have hic : i < I.capacities.length := hcaplen ▸ hi
    rw [show capBase I.n I.terminals.length I.m + i = 3 + (I.terminals.length + i) by
        unfold capBase; omega, getElem_init_tail (by omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hic, Option.getD_some]
    congr 1; omega
  · intro v hv
    have hvw : v < I.weights.length := hwtlen ▸ hv
    rw [show wtBase I.n I.terminals.length I.m + v = 3 + (2 * I.terminals.length + v) by
        unfold wtBase; omega, getElem_init_tail (by omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hvw, Option.getD_some]
    congr 1; omega
  · intro v hv
    rw [show degBase I.n I.terminals.length I.m + v =
        3 + (2 * I.terminals.length + I.n + v) by unfold degBase; omega,
      getElem_init_tail (by omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      List.getElem_append_right (by omega),
      List.getElem_append_left (by simp only [List.length_map]; omega), List.getElem_map]
    congr 2; omega
  · intro j hj
    rw [show edgeBase I.n I.terminals.length I.m + j =
        3 + (2 * I.terminals.length + 2 * I.n + j) by unfold edgeBase; omega,
      getElem_init_tail (by omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      List.getElem_append_right (by omega),
      List.getElem_append_right (by simp only [List.length_map]; omega)]
    simp only [List.length_map]; congr 1; omega

/-- Every memory address at or above `outBase` starts at `0` in `Data.init I.words`. -/
theorem init_mem_eq_zero_of_ge_outBase {I : WeightedInstance} (h : I.IsValid) {a : ℕ}
    (ha : outBase I.n I.terminals.length I.m ≤ a) :
    (Data.init I.words : Data 40).mem a = 0 := by
  have hlen := words_length_eq h
  have hpos : 0 < a := by unfold outBase at ha; omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [Data.init_mem_succ, List.getD_eq_default]
  unfold outBase at ha
  omega

/-- Initial memory reads at addresses `0`, `1`, `2`. -/
theorem init_mem_zero (I : WeightedInstance) :
    (Data.init I.words : Data 40).mem 0 = I.words.length :=
  Data.init_mem_zero I.words

/-- Initial memory read at address `1` is `I.n`. -/
theorem init_mem_one (I : WeightedInstance) :
    (Data.init I.words : Data 40).mem 1 = I.n := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Data.init_mem_succ]
  rfl

/-- Initial memory read at address `2` is `I.terminals.length`. -/
theorem init_mem_two (I : WeightedInstance) :
    (Data.init I.words : Data 40).mem 2 = I.terminals.length := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Data.init_mem_succ]
  rfl

end Papers.arxiv_2608_30945.DAGProgram

end
