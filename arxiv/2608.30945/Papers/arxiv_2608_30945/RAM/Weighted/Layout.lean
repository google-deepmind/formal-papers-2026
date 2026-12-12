/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.RAM.Weighted.Num

import Mathlib.Data.List.Nodup

/-!
# Memory layout and state predicate for Algorithm 4 on the word RAM

Fixes the contiguous memory block `[st, stateEnd st n capE)` that represents an
`Algorithm.GLWState` on the word RAM:

* Header (`16` words at `st + 0 .. st + 15`): `n`, `ℓ`, `alive.length`, `aliveBase`, `isAliveBase`,
  `k`, `termBase`, `isTermBase`, `capPtrBase`, `wtPtrBase`, `partBase`, `offBase`, `edgeBase`,
  `seenBase`, `stamp`, and `capE`.
* Mutable arrays inside `[st + 16, stateEnd st n capE)`: `alive`, `isAlive`, `term`, `isTerm`,
  `capPtr`, `wtPtr`, `part`, `seen` (each `n` words), `off` (`n + 1` words), and `edge`
  (`capE` words).
* Multiword numbers (`HoldsNum`) for capacities and weights live strictly outside
  `[st, stateEnd st n capE)`, either in the input region `[0, st)` or in `[stateEnd, fr)`.
  In-place updates to the mutable arrays therefore never overwrite any held multiword number, and
  allocations at `[fr, fr')` never overwrite the state block or existing numbers.

Also defines CSR helpers (`csrOffset`, `HoldsCSR`), `GraphView`/`HoldsGraphView` (matching the CSR
graph layout of Proposition 3.2), `StateWellFormed`, and `HoldsState` with frame lemmas.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM

/-! ## Header offsets and buffer addresses -/

/-- Offset of vertex count `n` in the state header. -/
abbrev hdrN : ℕ := 0
/-- Offset of limb width `ℓ` in the state header. -/
abbrev hdrLimbW : ℕ := 1
/-- Offset of `alive.length` in the state header. -/
abbrev hdrAliveLen : ℕ := 2
/-- Offset of `alive` array base pointer in the state header. -/
abbrev hdrAlivePtr : ℕ := 3
/-- Offset of `isAlive` flag array base pointer in the state header. -/
abbrev hdrIsAlivePtr : ℕ := 4
/-- Offset of terminal count `k` in the state header. -/
abbrev hdrK : ℕ := 5
/-- Offset of `terminals` array base pointer in the state header. -/
abbrev hdrTermPtr : ℕ := 6
/-- Offset of `isTerm` flag array base pointer in the state header. -/
abbrev hdrIsTermPtr : ℕ := 7
/-- Offset of `capPtr` array base pointer in the state header. -/
abbrev hdrCapPtr : ℕ := 8
/-- Offset of `wtPtr` array base pointer in the state header. -/
abbrev hdrWtPtr : ℕ := 9
/-- Offset of `part` array base pointer in the state header. -/
abbrev hdrPartPtr : ℕ := 10
/-- Offset of CSR `off` array base pointer in the state header. -/
abbrev hdrOffPtr : ℕ := 11
/-- Offset of CSR `edge` array base pointer in the state header. -/
abbrev hdrEdgePtr : ℕ := 12
/-- Offset of timestamp `seen` array base pointer in the state header. -/
abbrev hdrSeenPtr : ℕ := 13
/-- Offset of current timestamp `stamp` in the state header. -/
abbrev hdrStamp : ℕ := 14
/-- Offset of edge buffer capacity `capE` in the state header. -/
abbrev hdrCapEdges : ℕ := 15

/-- Base address of the `alive` array (`n` words). -/
abbrev aliveBase (st : ℕ) : ℕ := st + 16
/-- Base address of the `isAlive` flag array (`n` words). -/
abbrev isAliveBase (st n : ℕ) : ℕ := st + 16 + n
/-- Base address of the `terminals` array (`n` words). -/
abbrev termBase (st n : ℕ) : ℕ := st + 16 + 2 * n
/-- Base address of the `isTerm` flag array (`n` words). -/
abbrev isTermBase (st n : ℕ) : ℕ := st + 16 + 3 * n
/-- Base address of the `capPtr` array (`n` words). -/
abbrev capPtrBase (st n : ℕ) : ℕ := st + 16 + 4 * n
/-- Base address of the `wtPtr` array (`n` words). -/
abbrev wtPtrBase (st n : ℕ) : ℕ := st + 16 + 5 * n
/-- Base address of the `part` array (`n` words). -/
abbrev partBase (st n : ℕ) : ℕ := st + 16 + 6 * n
/-- Base address of the `seen` timestamp array (`n` words). -/
abbrev seenBase (st n : ℕ) : ℕ := st + 16 + 7 * n
/-- Base address of the CSR `off` array (`n + 1` words). -/
abbrev offBase (st n : ℕ) : ℕ := st + 16 + 8 * n
/-- Base address of the CSR `edge` array (`capE` words). -/
abbrev edgeBase (st n : ℕ) : ℕ := st + 17 + 9 * n
/-- End address (exclusive) of the contiguous state block. -/
abbrev stateEnd (st n capE : ℕ) : ℕ := st + 17 + 9 * n + capE

/-! ## CSR offsets and representation -/

/-- CSR offset of vertex `u`: the total number of edges in rows `0, …, u - 1`. -/
@[expose] def csrOffset (adj : List (List ℕ)) (u : ℕ) : ℕ :=
  ((adj.take u).map List.length).sum

/-- `csrOffset adj 0 = 0`. -/
theorem csrOffset_zero (adj : List (List ℕ)) : csrOffset adj 0 = 0 := by
  simp only [csrOffset, List.take_zero, List.map_nil, List.sum_nil]

/-- Stepping `csrOffset` from `u` to `u + 1` adds `adj[u].length`. -/
theorem csrOffset_succ {adj : List (List ℕ)} {u : ℕ} (hu : u < adj.length) :
    csrOffset adj (u + 1) = csrOffset adj u + adj[u].length := by
  simp only [csrOffset, List.take_succ_eq_append_getElem hu, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

/-- `csrOffset adj adj.length = Algorithm.numEdges adj`. -/
theorem csrOffset_length (adj : List (List ℕ)) :
    csrOffset adj adj.length = Algorithm.numEdges adj := by
  simp only [csrOffset, List.take_length, Algorithm.numEdges]

/-- `csrOffset` is monotone in `u`. -/
theorem csrOffset_mono {adj : List (List ℕ)} {u v : ℕ} (huv : u ≤ v) (hv : v ≤ adj.length) :
    csrOffset adj u ≤ csrOffset adj v := by
  induction hv_diff : v - u generalizing v with
  | zero =>
    have : u = v := by omega
    subst this; exact le_refl _
  | succ d ih =>
    have hv1 : v - 1 < adj.length := by omega
    have heq : v = (v - 1) + 1 := by omega
    rw [heq, csrOffset_succ hv1]
    exact Nat.le_trans (ih (by omega) (by omega) (by omega)) (Nat.le_add_right _ _)

/-- Every `csrOffset` is at most `Algorithm.numEdges adj`. -/
theorem csrOffset_le_numEdges {adj : List (List ℕ)} {u : ℕ} (hu : u ≤ adj.length) :
    csrOffset adj u ≤ Algorithm.numEdges adj := by
  rw [← csrOffset_length adj]
  exact csrOffset_mono hu (le_refl _)

/-- `adj.flatten` has length `Algorithm.numEdges adj`. -/
theorem length_flatten_eq_numEdges (adj : List (List ℕ)) :
    adj.flatten.length = Algorithm.numEdges adj := by
  simp only [List.length_flatten, Algorithm.numEdges]

/-- Reading `adj.flatten` at `csrOffset adj u + j` yields `adj[u][j]`. -/
theorem getElem_flatten_csrOffset {adj : List (List ℕ)} {u j : ℕ}
    (hu : u < adj.length) (hj : j < adj[u].length) :
    adj.flatten[csrOffset adj u + j]'(by
      rw [length_flatten_eq_numEdges, ← csrOffset_length]
      have h1 := csrOffset_succ hu
      have h2 := csrOffset_mono (u := u + 1) (v := adj.length) (by omega) (le_refl _)
      omega) = adj[u][j] := by
  induction adj generalizing u with
  | nil => simp only [List.length_nil] at hu; omega
  | cons row rest ih =>
    cases u with
    | zero =>
      simp only [csrOffset_zero, zero_add, List.flatten_cons, List.getElem_cons_zero]
      exact List.getElem_append_left hj
    | succ u' =>
      have hu' : u' < rest.length := by simp only [List.length_cons] at hu; omega
      have hoff : csrOffset (row :: rest) (u' + 1) = row.length + csrOffset rest u' := by
        simp only [csrOffset, List.take_succ_cons, List.map_cons, List.sum_cons]
      have hge : row.length ≤ csrOffset (row :: rest) (u' + 1) + j := by omega
      simp only [List.flatten_cons, List.getElem_append_right hge, List.getElem_cons_succ]
      have hidx : csrOffset (row :: rest) (u' + 1) + j - row.length = csrOffset rest u' + j := by
        omega
      simpa only [hidx] using ih hu' hj

/-- Memory holds `adj` in CSR format with offset array at `offPtr` and edge array at `edgePtr`. -/
structure HoldsCSR (mem : ℕ → ℕ) (offPtr edgePtr : ℕ) (adj : List (List ℕ)) : Prop where
  /-- `off[u] = csrOffset adj u` for `0 ≤ u ≤ adj.length`. -/
  off : ∀ u ≤ adj.length, mem (offPtr + u) = csrOffset adj u
  /-- `edge[csrOffset adj u + j] = adj[u][j]`. -/
  edge : ∀ u (hu : u < adj.length) j (hj : j < adj[u].length),
    mem (edgePtr + csrOffset adj u + j) = adj[u][j]

/-- Frame rule for `HoldsCSR`. -/
theorem HoldsCSR.frame {mem mem' : ℕ → ℕ} {offPtr edgePtr : ℕ} {adj : List (List ℕ)}
    (h : HoldsCSR mem offPtr edgePtr adj)
    (hoff : ∀ u ≤ adj.length, mem' (offPtr + u) = mem (offPtr + u))
    (hedge : ∀ p < Algorithm.numEdges adj, mem' (edgePtr + p) = mem (edgePtr + p)) :
    HoldsCSR mem' offPtr edgePtr adj where
  off u hu := (hoff u hu).trans (h.off u hu)
  edge u hu j hj := by
    have hlt : csrOffset adj u + j < Algorithm.numEdges adj := by
      have h1 := csrOffset_succ hu
      have h2 := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
      omega
    have haddr : edgePtr + csrOffset adj u + j = edgePtr + (csrOffset adj u + j) := by omega
    rw [haddr, hedge _ hlt, ← haddr]
    exact h.edge u hu j hj

/-! ## Graph view (CSR snapshot for Proposition 3.2 / 3.6 calls) -/

/-- Pointers describing a graph with terminals in CSR layout. -/
structure GraphView where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of terminals `k`. -/
  k : ℕ
  /-- Base address of the terminal list (`k` words). -/
  termPtr : ℕ
  /-- Base address of the `0/1` terminal indicator array (`n` words). -/
  isTermPtr : ℕ
  /-- Base address of the CSR offset array (`n + 1` words). -/
  offPtr : ℕ
  /-- Base address of the CSR target array (`numEdges adj` words). -/
  edgePtr : ℕ

/-- Memory holds the graph `(adj, ts)` at the addresses of `g`. -/
structure HoldsGraphView (mem : ℕ → ℕ) (g : GraphView) (adj : List (List ℕ))
    (ts : List ℕ) : Prop where
  /-- Vertex count matches `adj.length`. -/
  n_eq : g.n = adj.length
  /-- Terminal count matches `ts.length`. -/
  k_eq : g.k = ts.length
  /-- Terminal list stored at `g.termPtr`. -/
  terms : Block.HoldsList g.termPtr ts mem
  /-- Terminal `0/1` indicator array stored at `g.isTermPtr`. -/
  is_term : ∀ v < adj.length, mem (g.isTermPtr + v) = if v ∈ ts then 1 else 0
  /-- Adjacency lists stored in CSR format at `g.offPtr`, `g.edgePtr`. -/
  csr : HoldsCSR mem g.offPtr g.edgePtr adj

/-! ## Multiword number placement and state invariants -/

/-- A multiword number occupying `[a, a + len)` lies outside `[st, stEnd)` and below `fr`. -/
@[expose] def NumOutsideState (a len st stEnd fr : ℕ) : Prop :=
  a + len ≤ st ∨ (stEnd ≤ a ∧ a + len ≤ fr)

/-- Increasing the frontier preserves `NumOutsideState`. -/
theorem NumOutsideState.mono_fr {a len st stEnd fr fr' : ℕ}
    (h : NumOutsideState a len st stEnd fr) (hfr : fr ≤ fr') :
    NumOutsideState a len st stEnd fr' := by
  rcases h with h1 | ⟨h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, le_trans h3 hfr⟩

/-- A cell in `[a, a + len)` for a number outside `[st, stEnd)` does not lie in `[st, stEnd)`. -/
theorem NumOutsideState.not_in_state {a len st stEnd fr p : ℕ}
    (h : NumOutsideState a len st stEnd fr) (hp1 : a ≤ p) (hp2 : p < a + len) :
    p < st ∨ stEnd ≤ p := by
  rcases h with h1 | ⟨h2, _⟩ <;> omega

/-- A cell in `[a, a + len)` for a number outside `[st, stEnd)` lies below `fr`. -/
theorem NumOutsideState.lt_fr {a len st stEnd fr p : ℕ}
    (h : NumOutsideState a len st stEnd fr) (hse : st ≤ stEnd) (hfr : stEnd ≤ fr)
    (hp2 : p < a + len) : p < fr := by
  rcases h with h1 | ⟨_, h3⟩ <;> omega

/-- Lightweight structural well-formedness of a `GLWState` needed by the word-RAM routines. -/
structure StateWellFormed (S : Algorithm.GLWState) : Prop where
  /-- Live vertex list has no duplicates. -/
  alive_nodup : S.alive.Nodup
  /-- Every live vertex is `< S.adj.length`. -/
  alive_lt : ∀ v ∈ S.alive, v < S.adj.length
  /-- Terminal list has no duplicates. -/
  terminals_nodup : S.terminals.Nodup
  /-- Every terminal is `< S.adj.length`. -/
  terminals_lt : ∀ t ∈ S.terminals, t < S.adj.length
  /-- One capacity per terminal. -/
  capacities_len : S.capacities.length = S.terminals.length
  /-- One weight per vertex. -/
  weights_len : S.weights.length = S.adj.length
  /-- One part entry per vertex. -/
  part_len : S.part.length = S.adj.length
  /-- Every adjacency entry is `< S.adj.length`. -/
  adj_lt : ∀ l ∈ S.adj, ∀ u ∈ l, u < S.adj.length

/-- Helper: a duplicate-free list with elements `< n` has length at most `n`. -/
theorem length_le_of_nodup_lt {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

/-- `alive.length ≤ adj.length` for a well-formed state. -/
theorem StateWellFormed.alive_length_le {S : Algorithm.GLWState} (h : StateWellFormed S) :
    S.alive.length ≤ S.adj.length :=
  length_le_of_nodup_lt h.alive_nodup h.alive_lt

/-- `terminals.length ≤ adj.length` for a well-formed state. -/
theorem StateWellFormed.terminals_length_le {S : Algorithm.GLWState} (h : StateWellFormed S) :
    S.terminals.length ≤ S.adj.length :=
  length_le_of_nodup_lt h.terminals_nodup h.terminals_lt

/-- Every state satisfying `GLWInv I S` on a valid instance `I` is `StateWellFormed`. -/
theorem GLWInv.toStateWellFormed {I : WeightedInstance} {S : Algorithm.GLWState}
    (hvalid : I.IsValid) (h : GLWInv I S) : StateWellFormed S where
  alive_nodup := h.alive_nodup
  alive_lt v hv := h.adj_len.symm ▸ h.alive_lt v hv
  terminals_nodup := h.terminals_nodup
  terminals_lt t ht := h.terminals_lt ht
  capacities_len := h.capacities_len
  weights_len := by rw [h.weights_eq, h.adj_len, hvalid.weights_length]
  part_len := by rw [h.part_len, h.adj_len]
  adj_lt l hl u hu := h.isNormalized.adj_lt l hl u hu

/-- The state header cells at `st + 0 .. st + 15` match `(st, ℓ, capE, S)`. -/
structure HoldsHeader (mem : ℕ → ℕ) (st ℓ capE : ℕ) (S : Algorithm.GLWState) : Prop where
  n_eq : mem (st + hdrN) = S.adj.length
  limb_width_eq : mem (st + hdrLimbW) = ℓ
  alive_len_eq : mem (st + hdrAliveLen) = S.alive.length
  alive_ptr_eq : mem (st + hdrAlivePtr) = aliveBase st
  is_alive_ptr_eq : mem (st + hdrIsAlivePtr) = isAliveBase st S.adj.length
  k_eq : mem (st + hdrK) = S.terminals.length
  term_ptr_eq : mem (st + hdrTermPtr) = termBase st S.adj.length
  is_term_ptr_eq : mem (st + hdrIsTermPtr) = isTermBase st S.adj.length
  cap_ptr_eq : mem (st + hdrCapPtr) = capPtrBase st S.adj.length
  wt_ptr_eq : mem (st + hdrWtPtr) = wtPtrBase st S.adj.length
  part_ptr_eq : mem (st + hdrPartPtr) = partBase st S.adj.length
  off_ptr_eq : mem (st + hdrOffPtr) = offBase st S.adj.length
  edge_ptr_eq : mem (st + hdrEdgePtr) = edgeBase st S.adj.length
  seen_ptr_eq : mem (st + hdrSeenPtr) = seenBase st S.adj.length
  cap_edges_eq : mem (st + hdrCapEdges) = capE

/-- Full memory predicate: `mem` represents `S : Algorithm.GLWState` with header at `st`, limb
width `ℓ`, edge buffer capacity `capE`, and frontier `fr` (all cells `≥ fr` are `0`). -/
structure HoldsState (mem : ℕ → ℕ) (st ℓ capE fr : ℕ) (S : Algorithm.GLWState) : Prop where
  /-- Limb width is at least `1`. -/
  one_le_limb_width : 1 ≤ ℓ
  /-- Current edges fit in the fixed edge buffer. -/
  edges_le_cap : Algorithm.numEdges S.adj ≤ capE
  /-- The state block lies strictly below the frontier `fr`. -/
  state_end_le : stateEnd st S.adj.length capE ≤ fr
  /-- Header cells match the layout. -/
  header : HoldsHeader mem st ℓ capE S
  /-- Live vertex list at `aliveBase st`. -/
  alive : Block.HoldsList (aliveBase st) S.alive mem
  /-- Live vertex `0/1` flag array at `isAliveBase st n`. -/
  is_alive : ∀ v < S.adj.length, mem (isAliveBase st S.adj.length + v) =
    if v ∈ S.alive then 1 else 0
  /-- Terminal list at `termBase st n`. -/
  terms : Block.HoldsList (termBase st S.adj.length) S.terminals mem
  /-- Terminal `0/1` flag array at `isTermBase st n`. -/
  is_term : ∀ v < S.adj.length, mem (isTermBase st S.adj.length + v) =
    if v ∈ S.terminals then 1 else 0
  /-- Capacity pointers hold multiword numbers outside `[st, stateEnd)`. -/
  cap : ∀ i (hi : i < S.capacities.length),
    let a := mem (capPtrBase st S.adj.length + i)
    HoldsNum mem a ℓ S.capacities[i] ∧
      NumOutsideState a (encodeNum ℓ S.capacities[i]).length st
        (stateEnd st S.adj.length capE) fr
  /-- Weight pointers hold multiword numbers outside `[st, stateEnd)`. -/
  wt : ∀ v (hv : v < S.weights.length),
    let a := mem (wtPtrBase st S.adj.length + v)
    HoldsNum mem a ℓ S.weights[v] ∧
      NumOutsideState a (encodeNum ℓ S.weights[v]).length st
        (stateEnd st S.adj.length capE) fr
  /-- Partial partition array at `partBase st n`. -/
  part : Block.HoldsList (partBase st S.adj.length) S.part mem
  /-- Adjacency lists in CSR format at `offBase`, `edgeBase`. -/
  csr : HoldsCSR mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj
  /-- Every timestamp entry in `seen` is at most the header `stamp`. -/
  seen_le : ∀ v < S.adj.length, mem (seenBase st S.adj.length + v) ≤ mem (st + hdrStamp)
  /-- Frontier invariant: every cell at or above `fr` holds `0`. -/
  zero_above : ∀ p, fr ≤ p → mem p = 0

/-- The in-place `GraphView` extracted from a held state. -/
@[expose] def stateGraphView (st n k : ℕ) : GraphView where
  n := n
  k := k
  termPtr := termBase st n
  isTermPtr := isTermBase st n
  offPtr := offBase st n
  edgePtr := edgeBase st n

/-- A held state directly provides a `HoldsGraphView` of its current graph and terminals. -/
theorem HoldsState.toGraphView {mem : ℕ → ℕ} {st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    (h : HoldsState mem st ℓ capE fr S) :
    HoldsGraphView mem (stateGraphView st S.adj.length S.terminals.length) S.adj S.terminals where
  n_eq := rfl
  k_eq := rfl
  terms := h.terms
  is_term := h.is_term
  csr := h.csr

/-- Transfers `HoldsHeader` when all 16 header cells at `[st, st + 16)` are unchanged. -/
private theorem HoldsHeader.of_mem_eq {mem mem' : ℕ → ℕ} {st ℓ capE : ℕ} {S : Algorithm.GLWState}
    (h : HoldsHeader mem st ℓ capE S) (hhdr : ∀ d < 16, mem' (st + d) = mem (st + d)) :
    HoldsHeader mem' st ℓ capE S :=
  ⟨(hhdr _ (by decide)).trans h.n_eq, (hhdr _ (by decide)).trans h.limb_width_eq,
    (hhdr _ (by decide)).trans h.alive_len_eq, (hhdr _ (by decide)).trans h.alive_ptr_eq,
    (hhdr _ (by decide)).trans h.is_alive_ptr_eq, (hhdr _ (by decide)).trans h.k_eq,
    (hhdr _ (by decide)).trans h.term_ptr_eq, (hhdr _ (by decide)).trans h.is_term_ptr_eq,
    (hhdr _ (by decide)).trans h.cap_ptr_eq, (hhdr _ (by decide)).trans h.wt_ptr_eq,
    (hhdr _ (by decide)).trans h.part_ptr_eq, (hhdr _ (by decide)).trans h.off_ptr_eq,
    (hhdr _ (by decide)).trans h.edge_ptr_eq, (hhdr _ (by decide)).trans h.seen_ptr_eq,
    (hhdr _ (by decide)).trans h.cap_edges_eq⟩

/-- Frame lemma: writes exclusively at addresses `≥ fr` (advancing `fr` to `fr'` with zeros
above `fr'`) preserve `HoldsState` on any well-formed state. -/
theorem HoldsState.frame_above_fr {mem mem' : ℕ → ℕ} {st ℓ capE fr fr' : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (h : HoldsState mem st ℓ capE fr S)
    (hfr : fr ≤ fr') (hpre : ∀ p < fr, mem' p = mem p) (hzero' : ∀ p, fr' ≤ p → mem' p = 0) :
    HoldsState mem' st ℓ capE fr' S := by
  have hst : stateEnd st S.adj.length capE ≤ fr := h.state_end_le
  have hbelow : ∀ p < stateEnd st S.adj.length capE, mem' p = mem p :=
    fun p hp => hpre p (lt_of_lt_of_le hp hst)
  have hse : st ≤ stateEnd st S.adj.length capE := by dsimp only [stateEnd]; omega
  have hAlLen := hwf.alive_length_le
  have hTLen := hwf.terminals_length_le
  have hCLen : S.capacities.length ≤ S.adj.length := hwf.capacities_len ▸ hTLen
  have hWLen : S.weights.length ≤ S.adj.length := le_of_eq hwf.weights_len
  have hPLen : S.part.length ≤ S.adj.length := le_of_eq hwf.part_len
  have hhdr : ∀ d < 16, mem' (st + d) = mem (st + d) :=
    fun d hd => hbelow _ (by dsimp only [stateEnd]; omega)
  refine ⟨h.one_le_limb_width, h.edges_le_cap, le_trans hst hfr, h.header.of_mem_eq hhdr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzero'⟩
  · exact h.alive.frame fun p _ hp => hbelow p (by dsimp only [aliveBase, stateEnd] at hp ⊢; omega)
  · intro v hv
    exact (hbelow _ (by dsimp only [isAliveBase, stateEnd]; omega)).trans (h.is_alive v hv)
  · exact h.terms.frame fun p _ hp => hbelow p (by dsimp only [termBase, stateEnd] at hp ⊢; omega)
  · intro v hv
    exact (hbelow _ (by dsimp only [isTermBase, stateEnd]; omega)).trans (h.is_term v hv)
  · intro i hi
    have hptr : mem' (capPtrBase st S.adj.length + i) = mem (capPtrBase st S.adj.length + i) :=
      hbelow _ (by dsimp only [capPtrBase, stateEnd]; omega)
    dsimp only; rw [hptr]
    obtain ⟨hnum, hout⟩ := h.cap i hi
    exact ⟨hnum.frame fun p _ hp => hpre p (hout.lt_fr hse hst hp), hout.mono_fr hfr⟩
  · intro v hv
    have hptr : mem' (wtPtrBase st S.adj.length + v) = mem (wtPtrBase st S.adj.length + v) :=
      hbelow _ (by dsimp only [wtPtrBase, stateEnd]; omega)
    dsimp only; rw [hptr]
    obtain ⟨hnum, hout⟩ := h.wt v hv
    exact ⟨hnum.frame fun p _ hp => hpre p (hout.lt_fr hse hst hp), hout.mono_fr hfr⟩
  · exact h.part.frame fun p _ hp => hbelow p (by dsimp only [partBase, stateEnd] at hp ⊢; omega)
  · exact h.csr.frame (fun u hu => hbelow _ (by dsimp only [offBase, stateEnd]; omega))
      (fun p hp => hbelow _ (by dsimp only [edgeBase, stateEnd]; have := h.edges_le_cap; omega))
  · intro v hv
    rw [hbelow _ (by dsimp only [seenBase, stateEnd]; omega),
      hbelow _ (by dsimp only [hdrStamp, stateEnd]; omega)]
    exact h.seen_le v hv

/-- Writes exclusively inside `[st, stateEnd)` preserve any `HoldsNum` satisfying
`NumOutsideState`. -/
theorem _root_.Papers.arxiv_2608_30945.RAM.Lib.HoldsNum.frame_of_inside
    {mem mem' : ℕ → ℕ} {a ℓ x st stEnd fr : ℕ}
    (hnum : HoldsNum mem a ℓ x) (hout : NumOutsideState a (encodeNum ℓ x).length st stEnd fr)
    (houtside : ∀ p, p < st ∨ stEnd ≤ p → mem' p = mem p) :
    HoldsNum mem' a ℓ x :=
  hnum.frame fun p hp1 hp2 => houtside p (hout.not_in_state hp1 hp2)

/-- Helper: `HoldsGraphView` is preserved by writes outside its six regions. -/
theorem HoldsGraphView.frame {mem mem' : ℕ → ℕ} {g : GraphView} {adj : List (List ℕ)}
    {ts : List ℕ} (h : HoldsGraphView mem g adj ts)
    (hterm : ∀ p, g.termPtr ≤ p → p < g.termPtr + ts.length → mem' p = mem p)
    (hisTerm : ∀ v < adj.length, mem' (g.isTermPtr + v) = mem (g.isTermPtr + v))
    (hoff : ∀ u ≤ adj.length, mem' (g.offPtr + u) = mem (g.offPtr + u))
    (hedge : ∀ p < Algorithm.numEdges adj, mem' (g.edgePtr + p) = mem (g.edgePtr + p)) :
    HoldsGraphView mem' g adj ts where
  n_eq := h.n_eq
  k_eq := h.k_eq
  terms := h.terms.frame hterm
  is_term v hv := (hisTerm v hv).trans (h.is_term v hv)
  csr := h.csr.frame hoff hedge

end Papers.arxiv_2608_30945.RAM.Weighted

end
