/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.Statement.RunningTime
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# In-memory CSR graph layout for the word-RAM programs

This file fixes the contiguous compressed-sparse-row (CSR) memory layout of a directed graph with
terminals `(adj, ts)` used by the essential-terminals routine and its callers (Propositions 3.2,
3.6, and 5.9).

## Memory layout at base address `g`

For `n = adj.length`, `k = ts.length`, and `m = edgeCount adj = (adj.map List.length).sum`, a graph
held at address `g` occupies the contiguous interval `[g, g + graphSize n k m)` of
`4 + k + 2 * n + m` words:

* `g + 0`: vertex count `n`;
* `g + 1`: terminal count `k`;
* `g + 2`: edge count `m`;
* `termAddr g = g + 3` (`k` words): the terminals `ts[0 .. k - 1]`;
* `isTermAddr g k = g + 3 + k` (`n` words): terminal indicator (`1` if `u ∈ ts`, `0` otherwise);
* `offAddr g n k = g + 3 + k + n` (`n + 1` words): prefix sums of out-degrees (`offsets[0] = 0`,
  `offsets[n] = m`);
* `tgtAddr g n k = g + 3 + k + 2 * n + 1` (`m` words): flattened out-neighbour list `adj.flatten`.

## Main definitions and results

* `HoldsGraph`: memory predicate asserting that `[g, g + graphSize n k m)` holds `(adj, ts)`.
* `HoldsGraph.frame`, `HoldsGraph.frame_below`: memory framing for writes outside the graph.
* `GraphValid`: validity of `(adj, ts)` (in-bounds edges/terminals, distinct terminals, terminals
  have no outgoing edges).
* `buildGraphFromInputCode` and `buildGraphFromInputCode_spec`: builds `HoldsGraph` at
  `g = x.words.length + 1` from `Data.init x.words` in `O(n + k + m)` instructions while keeping
  every cell at or above the new frontier equal to `0`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM

/-! ## CSR list helpers -/

/-- Total number of edges counted as entries of the out-neighbour lists. -/
@[expose] def edgeCount (adj : List (List ℕ)) : ℕ :=
  (adj.map List.length).sum

/-- Prefix sum of out-degrees of the vertices `0, …, u - 1`. -/
@[expose] def fwdOffset (adj : List (List ℕ)) (u : ℕ) : ℕ :=
  ((adj.take u).map List.length).sum

/-- `fwdOffset adj 0 = 0`. -/
theorem fwdOffset_zero (adj : List (List ℕ)) : fwdOffset adj 0 = 0 := by
  simp only [fwdOffset, List.take_zero, List.map_nil, List.sum_nil]

/-- Recurrence for `fwdOffset` at `u + 1` when `u < adj.length`. -/
theorem fwdOffset_succ {adj : List (List ℕ)} {u : ℕ} (hu : u < adj.length) :
    fwdOffset adj (u + 1) = fwdOffset adj u + adj[u].length := by
  simp only [fwdOffset, List.take_succ_eq_append_getElem hu, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

/-- `fwdOffset adj adj.length = edgeCount adj`. -/
theorem fwdOffset_length (adj : List (List ℕ)) : fwdOffset adj adj.length = edgeCount adj := by
  simp only [fwdOffset, edgeCount, List.take_length]

/-- `fwdOffset` is monotone in the vertex index. -/
theorem fwdOffset_mono (adj : List (List ℕ)) {u v : ℕ} (h : u ≤ v) :
    fwdOffset adj u ≤ fwdOffset adj v := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle : fwdOffset adj u ≤ fwdOffset adj v := ih (Nat.lt_succ_iff.mp hlt)
      by_cases hv : v < adj.length
      · rw [fwdOffset_succ hv]; exact Nat.le_add_right_of_le hle
      · have hge : adj.length ≤ v := Nat.le_of_not_lt hv
        simp only [fwdOffset, List.take_of_length_le hge,
          List.take_of_length_le (Nat.le_succ_of_le hge)] at hle ⊢
        exact hle

/-- Every prefix offset is at most `edgeCount adj`. -/
theorem fwdOffset_le_edgeCount (adj : List (List ℕ)) (u : ℕ) :
    fwdOffset adj u ≤ edgeCount adj := by
  by_cases hu : u ≤ adj.length
  · rw [← fwdOffset_length adj]; exact fwdOffset_mono adj hu
  · simp only [fwdOffset, edgeCount, List.take_of_length_le (Nat.le_of_not_le hu), le_refl]

/-- The length of `adj.flatten` equals `edgeCount adj`. -/
theorem length_flatten_eq_edgeCount (adj : List (List ℕ)) :
    adj.flatten.length = edgeCount adj := by
  simp only [edgeCount, List.length_flatten]

/-- Looking up `adj.flatten` at `fwdOffset adj u + j` returns `adj[u][j]`. -/
theorem getElem_flatten_fwdOffset {adj : List (List ℕ)} {u j : ℕ}
    (hu : u < adj.length) (hj : j < adj[u].length) :
    adj.flatten[fwdOffset adj u + j]'(by
      rw [length_flatten_eq_edgeCount]
      have h1 := fwdOffset_succ hu
      have h2 := fwdOffset_le_edgeCount adj (u + 1)
      omega) = adj[u][j] := by
  have hsplit : adj = adj.take u ++ adj[u] :: adj.drop (u + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hflat : adj.flatten =
      (adj.take u).flatten ++ adj[u] ++ (adj.drop (u + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  have hlen : (adj.take u).flatten.length = fwdOffset adj u := by
    simp only [fwdOffset, List.length_flatten]
  have hlt1 : fwdOffset adj u + j < ((adj.take u).flatten ++ adj[u]).length := by
    rw [List.length_append, hlen]; omega
  conv_lhs => simp only [hflat]
  rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
  simp only [hlen, Nat.add_sub_cancel_left]

/-! ## Graph memory layout -/

/-- Base address of the terminals array `ts[0 .. k - 1]` inside a graph at `g`. -/
@[expose] def termAddr (g : ℕ) : ℕ := g + 3

/-- Base address of the terminal-flag array `isTerm[0 .. n - 1]` inside a graph at `g`. -/
@[expose] def isTermAddr (g k : ℕ) : ℕ := g + 3 + k

/-- Base address of the CSR offsets array `offsets[0 .. n]` inside a graph at `g`. -/
@[expose] def offAddr (g n k : ℕ) : ℕ := g + 3 + k + n

/-- Base address of the CSR targets array `targets[0 .. m - 1]` inside a graph at `g`. -/
@[expose] def tgtAddr (g n k : ℕ) : ℕ := g + 3 + k + 2 * n + 1

/-- Total number of words occupied by a graph with `n` vertices, `k` terminals, and `m` edges. -/
@[expose] def graphSize (n k m : ℕ) : ℕ := 4 + k + 2 * n + m

/-- Memory starting at address `g` holds the graph `(adj, ts)` in contiguous CSR layout on
`[g, g + graphSize adj.length ts.length (edgeCount adj))`. -/
structure HoldsGraph (mem : ℕ → ℕ) (g : ℕ) (adj : List (List ℕ)) (ts : List ℕ) : Prop where
  /-- Word `g + 0` holds the vertex count `n = adj.length`. -/
  header_n : mem g = adj.length
  /-- Word `g + 1` holds the terminal count `k = ts.length`. -/
  header_k : mem (g + 1) = ts.length
  /-- Word `g + 2` holds the edge count `m = edgeCount adj`. -/
  header_m : mem (g + 2) = edgeCount adj
  /-- Words `termAddr g + i` hold `ts[i]` for `i < ts.length`. -/
  terms : ∀ i (hi : i < ts.length), mem (termAddr g + i) = ts[i]
  /-- Words `isTermAddr g k + u` hold `1` if `u ∈ ts` and `0` otherwise, for `u < n`. -/
  isTerm : ∀ u, u < adj.length → mem (isTermAddr g ts.length + u) = if u ∈ ts then 1 else 0
  /-- Words `offAddr g n k + u` hold `fwdOffset adj u` for `u ≤ n`. -/
  offsets : ∀ u, u ≤ adj.length → mem (offAddr g adj.length ts.length + u) = fwdOffset adj u
  /-- Words `tgtAddr g n k + e` hold `adj.flatten[e]` for `e < adj.flatten.length`. -/
  targets : ∀ e (he : e < adj.flatten.length),
    mem (tgtAddr g adj.length ts.length + e) = adj.flatten[e]

/-- Framing for `HoldsGraph`: any memory agreeing on `[g, g + graphSize n k m)` still holds the
same graph. -/
theorem HoldsGraph.frame {mem mem' : ℕ → ℕ} {g : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    (hg : HoldsGraph mem g adj ts)
    (heq : ∀ a, g ≤ a → a < g + graphSize adj.length ts.length (edgeCount adj) → mem' a = mem a) :
    HoldsGraph mem' g adj ts where
  header_n := (heq g (by omega) (by unfold graphSize; omega)).trans hg.header_n
  header_k := (heq (g + 1) (by omega) (by unfold graphSize; omega)).trans hg.header_k
  header_m := (heq (g + 2) (by omega) (by unfold graphSize; omega)).trans hg.header_m
  terms i hi :=
    (heq (termAddr g + i) (by unfold termAddr; omega)
      (by unfold termAddr graphSize; omega)).trans (hg.terms i hi)
  isTerm u hu :=
    (heq (isTermAddr g ts.length + u) (by unfold isTermAddr; omega)
      (by unfold isTermAddr graphSize; omega)).trans (hg.isTerm u hu)
  offsets u hu :=
    (heq (offAddr g adj.length ts.length + u) (by unfold offAddr; omega)
      (by unfold offAddr graphSize; omega)).trans (hg.offsets u hu)
  targets e he := by
    have he' : e < edgeCount adj := length_flatten_eq_edgeCount adj ▸ he
    exact (heq (tgtAddr g adj.length ts.length + e) (by unfold tgtAddr; omega)
      (by unfold tgtAddr graphSize; omega)).trans (hg.targets e he)

/-- Framing for `HoldsGraph` below a frontier `fr`: writes at addresses `≥ fr` preserve a graph
lying strictly below `fr`. -/
theorem HoldsGraph.frame_below {mem mem' : ℕ → ℕ} {g fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    (hg : HoldsGraph mem g adj ts)
    (hle : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (heq : ∀ a, a < fr → mem' a = mem a) :
    HoldsGraph mem' g adj ts :=
  hg.frame fun a _ ha => heq a (Nat.lt_of_lt_of_le ha hle)

/-- Reading the `j`-th out-neighbour of vertex `u` directly from a held graph. -/
theorem HoldsGraph.target_at {mem : ℕ → ℕ} {g : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    (hg : HoldsGraph mem g adj ts) {u j : ℕ} (hu : u < adj.length) (hj : j < adj[u].length) :
    mem (tgtAddr g adj.length ts.length + (fwdOffset adj u + j)) = adj[u][j] := by
  have he : fwdOffset adj u + j < adj.flatten.length := by
    rw [length_flatten_eq_edgeCount]
    have h1 := fwdOffset_succ hu
    have h2 := fwdOffset_le_edgeCount adj (u + 1)
    omega
  rw [hg.targets _ he, getElem_flatten_fwdOffset hu hj]

/-- Validity of a graph with terminals `(adj, ts)`: all out-neighbours and terminals are vertices,
terminals are distinct, and terminals have no outgoing edges. -/
structure GraphValid (adj : List (List ℕ)) (ts : List ℕ) : Prop where
  /-- Every out-neighbour is a vertex. -/
  adj_lt : ∀ l ∈ adj, ∀ u ∈ l, u < adj.length
  /-- The terminals are distinct. -/
  terminals_nodup : ts.Nodup
  /-- Every terminal is a vertex. -/
  terminals_lt : ∀ t ∈ ts, t < adj.length
  /-- Terminals have no outgoing edges. -/
  terminals_sink : ∀ t ∈ ts, adj.getD t [] = []

/-- Every valid `EssentialInput` has a valid underlying graph `(x.adj, x.terminals)`. -/
theorem EssentialInput.IsValid.graphValid {x : EssentialInput} (hx : x.IsValid) :
    GraphValid x.adj x.terminals where
  adj_lt := hx.adj_lt
  terminals_nodup := hx.terminals_nodup
  terminals_lt := hx.terminals_lt
  terminals_sink := hx.terminals_sink

/-! ## Building `HoldsGraph` from `EssentialInput.words` -/

/- Register names for `buildGraphFromInputCode` (`Fin 12`). -/
namespace BuildGraphReg

/-- Constant `0`. -/
abbrev rZero : Fin 12 := ⟨0, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 12 := ⟨1, by decide⟩
/-- Output: base address `g = N + 1` of the built graph. -/
abbrev rG : Fin 12 := ⟨2, by decide⟩
/-- Output: query vertex `v = x.vertex`. -/
abbrev rV : Fin 12 := ⟨3, by decide⟩
/-- Output: new frontier `g + graphSize n k m`. -/
abbrev rFr : Fin 12 := ⟨4, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 12 := ⟨5, by decide⟩
/-- Terminal count `k`. -/
abbrev rK : Fin 12 := ⟨6, by decide⟩
/-- Edge count `m`. -/
abbrev rM : Fin 12 := ⟨7, by decide⟩
/-- Loop index. -/
abbrev rIdx : Fin 12 := ⟨8, by decide⟩
/-- Source read cursor. -/
abbrev rSrc : Fin 12 := ⟨9, by decide⟩
/-- Destination write cursor. -/
abbrev rDst : Fin 12 := ⟨10, by decide⟩
/-- Scratch value / prefix sum. -/
abbrev rTmp : Fin 12 := ⟨11, by decide⟩

end BuildGraphReg

open BuildGraphReg

/-- Phase 1 of building a graph from `EssentialInput.words`: load `n`, `k`, `v`, `N`, compute `g`
and `m`, and write the 3-word header `[n, k, m]` at `g`. -/
@[expose] def buildHeaderCode : Code .standard 12 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rN ← *rOne;
    rTmp ← #2;
    rK ← *rTmp;
    rTmp ← #3;
    rV ← *rTmp;
    rSrc ← *rZero;
    rG ← rSrc + rOne;
    rTmp ← #3;
    rTmp ← rTmp + rK;
    rTmp ← rTmp + rN;
    rM ← rSrc - rTmp;
    *rG ← rN;
    rDst ← rG + rOne;
    *rDst ← rK;
    rDst ← rDst + rOne;
    *rDst ← rM
  ]

/-- Loop copying terminals `ts[0 .. k - 1]` and setting `isTerm[t] = 1`. -/
@[expose] def buildTermsLoop : Code .standard 12 :=
  ram[
    while rIdx < rK do [
      rTmp ← *rSrc;
      *rDst ← rTmp;
      rTmp ← rFr + rTmp;
      *rTmp ← rOne;
      rSrc ← rSrc + rOne;
      rDst ← rDst + rOne;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Loop computing forward CSR prefix sums `offsets[1 .. n]`. -/
@[expose] def buildOffsetsLoop : Code .standard 12 :=
  ram[
    while rIdx < rN do [
      rFr ← *rSrc;
      rTmp ← rTmp + rFr;
      *rDst ← rTmp;
      rSrc ← rSrc + rOne;
      rDst ← rDst + rOne;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Loop copying `adj.flatten[0 .. m - 1]` into the CSR targets array. -/
@[expose] def buildTargetsLoop : Code .standard 12 :=
  ram[
    while rIdx < rM do [
      rTmp ← *rSrc;
      *rDst ← rTmp;
      rSrc ← rSrc + rOne;
      rDst ← rDst + rOne;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Phases 1–2: header, terminals, and terminal flags. -/
@[expose] def buildHeaderAndTermsCode : Code .standard 12 :=
  ram[
    ⟪buildHeaderCode⟫;
    rIdx ← rZero;
    rSrc ← #4;
    rDst ← rDst + rOne;
    rFr ← rDst + rK;
    ⟪buildTermsLoop⟫
  ]

/-- Phase 3: initialize `offsets[0] = 0` and compute CSR offsets. -/
@[expose] def buildOffsetsPhaseCode : Code .standard 12 :=
  ram[
    rDst ← rFr + rN;
    *rDst ← rZero;
    rDst ← rDst + rOne;
    rTmp ← rZero;
    rIdx ← rZero;
    ⟪buildOffsetsLoop⟫
  ]

/-- Phase 4: copy CSR targets and set the new frontier `rFr`. -/
@[expose] def buildTargetsPhaseCode : Code .standard 12 :=
  ram[
    rIdx ← rZero;
    ⟪buildTargetsLoop⟫;
    rFr ← rDst
  ]

/-- Complete routine building a contiguous CSR graph `HoldsGraph` at `g = x.words.length + 1` from
`Data.init x.words`, returning `g` in `rG`, `x.vertex` in `rV`, and the new frontier in `rFr`. -/
@[expose] def buildGraphFromInputCode : Code .standard 12 :=
  ram[
    ⟪buildHeaderAndTermsCode⟫;
    ⟪buildOffsetsPhaseCode⟫;
    ⟪buildTargetsPhaseCode⟫
  ]

/-- `buildGraphFromInputCode` is `rand`-free. -/
theorem isRandFree_buildGraphFromInputCode : buildGraphFromInputCode.IsRandFree := by
  decide +kernel

/-! ### Input-memory reading lemmas for `EssentialInput.words` -/

/-- Length of `x.words` in terms of `n`, `k`, and `m`. -/
theorem essentialInput_words_length (x : EssentialInput) :
    x.words.length = 3 + x.terminals.length + x.n + x.m := by
  simp only [EssentialInput.words, EssentialInput.n, EssentialInput.m, List.length_cons,
    List.length_append, List.length_map, List.length_flatten]
  omega

private theorem init_mem_eq_getElem {r : ℕ} (input : List ℕ) {i : ℕ} (hi : i < input.length) :
    (Data.init input : Data r).mem (1 + i) = input[i] := by
  have h := Block.holdsList_init (r := r) input ⟨i, hi⟩
  exact h

private theorem init_mem_words_0 (x : EssentialInput) :
    (Data.init x.words : Data 12).mem 0 = 3 + x.terminals.length + x.n + x.m := by
  rw [Data.init_mem_zero]
  exact essentialInput_words_length x

private theorem init_mem_words_1 (x : EssentialInput) :
    (Data.init x.words : Data 12).mem 1 = x.n := by
  have h := init_mem_eq_getElem (r := 12) x.words (i := 0)
    (by simp only [EssentialInput.words, List.length_cons]; omega)
  simpa only [EssentialInput.words, List.getElem_cons_zero] using h

private theorem init_mem_words_2 (x : EssentialInput) :
    (Data.init x.words : Data 12).mem 2 = x.terminals.length := by
  have h := init_mem_eq_getElem (r := 12) x.words (i := 1)
    (by simp only [EssentialInput.words, List.length_cons]; omega)
  simpa only [EssentialInput.words, List.getElem_cons_succ, List.getElem_cons_zero] using h

private theorem init_mem_words_3 (x : EssentialInput) :
    (Data.init x.words : Data 12).mem 3 = x.vertex := by
  have h := init_mem_eq_getElem (r := 12) x.words (i := 2)
    (by simp only [EssentialInput.words, List.length_cons]; omega)
  simpa only [EssentialInput.words, List.getElem_cons_succ, List.getElem_cons_zero] using h

private theorem getElem_words_shift (x : EssentialInput) {idx : ℕ}
    (hidx : idx < (x.terminals ++ x.adj.map List.length ++ x.adj.flatten).length) :
    x.words[3 + idx]'(by simp only [EssentialInput.words, List.length_cons]; omega) =
      (x.terminals ++ x.adj.map List.length ++ x.adj.flatten)[idx] := by
  have h3 : 3 + idx = idx + 1 + 1 + 1 := by omega
  simp only [EssentialInput.words, h3, List.getElem_cons_succ]

private theorem init_mem_words_term (x : EssentialInput) {i : ℕ} (hi : i < x.terminals.length) :
    (Data.init x.words : Data 12).mem (4 + i) = x.terminals[i] := by
  have hi' : 3 + i < x.words.length := by rw [essentialInput_words_length x]; omega
  have h := init_mem_eq_getElem (r := 12) x.words hi'
  have haddr : 1 + (3 + i) = 4 + i := by omega
  rw [haddr] at h
  rw [h, getElem_words_shift x (by simp only [List.length_append]; omega)]
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_left hi]

private theorem init_mem_words_deg (x : EssentialInput) {u : ℕ} (hu : u < x.n) :
    (Data.init x.words : Data 12).mem (4 + x.terminals.length + u) = x.adj[u].length := by
  have hu' : 3 + x.terminals.length + u < x.words.length := by
    rw [essentialInput_words_length x]; omega
  have h := init_mem_eq_getElem (r := 12) x.words hu'
  have haddr : 1 + (3 + x.terminals.length + u) = 4 + x.terminals.length + u := by omega
  have h3 : 3 + x.terminals.length + u = 3 + (x.terminals.length + u) := by omega
  rw [haddr] at h
  rw [h]
  simp only [h3]
  have hlt1 : x.terminals.length + u < (x.terminals ++ x.adj.map List.length).length := by
    simp only [List.length_append, List.length_map]; dsimp only [EssentialInput.n] at hu; omega
  rw [getElem_words_shift x (by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _))]
  rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem_map]

private theorem init_mem_words_edge (x : EssentialInput) {e : ℕ} (he : e < x.adj.flatten.length) :
    (Data.init x.words : Data 12).mem (4 + x.terminals.length + x.n + e) = x.adj.flatten[e] := by
  have he' : 3 + x.terminals.length + x.n + e < x.words.length := by
    rw [essentialInput_words_length x, EssentialInput.m, ← List.length_flatten]; omega
  have h := init_mem_eq_getElem (r := 12) x.words he'
  have haddr : 1 + (3 + x.terminals.length + x.n + e) = 4 + x.terminals.length + x.n + e := by
    omega
  have h3 : 3 + x.terminals.length + x.n + e = 3 + (x.terminals.length + x.n + e) := by omega
  rw [haddr] at h
  rw [h]
  simp only [h3]
  have hlen1 : (x.terminals ++ x.adj.map List.length).length = x.terminals.length + x.n := by
    simp only [List.length_append, List.length_map, EssentialInput.n]
  rw [getElem_words_shift x (by rw [List.length_append, hlen1]; omega)]
  rw [List.getElem_append_right (by rw [hlen1]; omega)]
  have hsub : x.terminals.length + x.n + e - (x.terminals ++ x.adj.map List.length).length = e := by
    rw [hlen1]; omega
  simp only [hsub]

private theorem init_mem_words_zero_above (x : EssentialInput) {a : ℕ}
    (ha : x.words.length + 1 ≤ a) : (Data.init x.words : Data 12).mem a = 0 := by
  cases a with
  | zero => omega
  | succ b =>
    rw [Data.init_mem_succ]
    simp only [List.getD, List.getElem?_eq_none (by omega : x.words.length ≤ b), Option.getD_none]

/-! ### Phase specifications for `buildGraphFromInputCode` -/

/-- Specification of `buildHeaderCode`: 18 instructions from `Data.init x.words`. -/
private theorem buildHeaderCode_spec {x : EssentialInput} {w : ℕ}
    (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m)) :
    ∃ y, ExecWithin w buildHeaderCode (Data.init x.words) y 18 ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = x.n ∧ y.regs rK = x.terminals.length ∧
      y.regs rM = x.m ∧ y.regs rV = x.vertex ∧ y.regs rG = x.words.length + 1 ∧
      y.regs rDst = x.words.length + 3 ∧
      y.mem (x.words.length + 1) = x.n ∧
      y.mem (x.words.length + 2) = x.terminals.length ∧
      y.mem (x.words.length + 3) = x.m ∧
      (∀ a, a < x.words.length + 1 → y.mem a = (Data.init x.words : Data 12).mem a) ∧
      (∀ a, x.words.length + 4 ≤ a → y.mem a = 0) := by
  have hlen := essentialInput_words_length x
  have hm0 := init_mem_words_0 x
  have hm1 := init_mem_words_1 x
  have hm2 := init_mem_words_2 x
  have hm3 := init_mem_words_3 x
  have hgs : graphSize x.n x.terminals.length x.m = 4 + x.terminals.length + 2 * x.n + x.m := rfl
  have hf : ∀ v, v ≤ x.words.length + 1 + graphSize x.n x.terminals.length x.m → Fits w v :=
    fun v hv => hfit.of_le hv
  have hf_g3 : Fits w (3 + x.terminals.length + x.n + x.m + 1 + 1 + 1) := hf _ (by omega)
  unfold buildHeaderCode
  wram_exec [hm0, hm1, hm2, hm3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp [hlen]
  · wram_simp [hlen]
  · wram_simp [hlen]
  · wram_simp [hlen]
  · wram_simp [hlen]
  · intro a ha
    wram_simp [show a ≠ 3 + x.terminals.length + x.n + x.m + 1 by omega,
      show a ≠ 3 + x.terminals.length + x.n + x.m + 1 + 1 by omega,
      show a ≠ 3 + x.terminals.length + x.n + x.m + 1 + 1 + 1 by omega]
  · intro a ha
    wram_simp [show a ≠ 3 + x.terminals.length + x.n + x.m + 1 by omega,
      show a ≠ 3 + x.terminals.length + x.n + x.m + 1 + 1 by omega,
      show a ≠ 3 + x.terminals.length + x.n + x.m + 1 + 1 + 1 by omega]
    exact init_mem_words_zero_above x (by omega)

/-- Loop invariant for `buildTermsLoop` after processing `i ≤ k` terminals. -/
private structure TermsInv (x : EssentialInput) (g : ℕ) (i : ℕ) (d : Data 12) : Prop where
  regs_base : d.regs rZero = 0 ∧ d.regs rOne = 1 ∧ d.regs rN = x.n ∧
    d.regs rK = x.terminals.length ∧ d.regs rM = x.m ∧ d.regs rV = x.vertex ∧ d.regs rG = g
  regs_cur : d.regs rIdx = i ∧ d.regs rSrc = 4 + i ∧ d.regs rDst = termAddr g + i ∧
    d.regs rFr = isTermAddr g x.terminals.length
  terms : ∀ j, j < i → ∀ (hjlt : j < x.terminals.length), d.mem (termAddr g + j) = x.terminals[j]
  isTerm : ∀ u, u < x.n →
    d.mem (isTermAddr g x.terminals.length + u) = if u ∈ x.terminals.take i then 1 else 0
  mem_below : ∀ a, a < termAddr g → d.mem a = (if a < g then (Data.init x.words : Data 12).mem a
    else if a = g then x.n else if a = g + 1 then x.terminals.length else x.m)
  mem_above : ∀ a, offAddr g x.n x.terminals.length ≤ a → d.mem a = 0

/-- Memory preservation part of `buildTermsBody_step` after writing terminal `x.terminals[i]` and
marking its `isTerm` flag. -/
private theorem buildTermsBody_mem {x : EssentialInput} {d : Data 12} {i : ℕ}
    (hI : TermsInv x (x.words.length + 1) i d) (hilt : i < x.terminals.length)
    (ht_lt : x.terminals[i] < x.n) :
    let m := Function.update
      (Function.update d.mem (termAddr (x.words.length + 1) + i) x.terminals[i])
      (isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i]) 1
    (∀ j, j < i + 1 → (hj : j < x.terminals.length) →
      m (termAddr (x.words.length + 1) + j) = x.terminals[j]) ∧
    (∀ u, u < x.n → m (isTermAddr (x.words.length + 1) x.terminals.length + u) =
      if u ∈ x.terminals.take (i + 1) then 1 else 0) ∧
    (∀ a, a < termAddr (x.words.length + 1) → m a =
      if a < x.words.length + 1 then (Data.init x.words : Data 12).mem a
      else if a = x.words.length + 1 then x.n
      else if a = x.words.length + 1 + 1 then x.terminals.length else x.m) ∧
    (∀ a, offAddr (x.words.length + 1) x.n x.terminals.length ≤ a → m a = 0) := by
  intro m
  refine ⟨fun j hj hjlt => ?_, fun u hu => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have hne_flag : termAddr (x.words.length + 1) + j ≠
        isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i] := by
      unfold termAddr isTermAddr; omega
    simp only [m, Function.update_of_ne hne_flag]
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
    · rw [Function.update_of_ne (show termAddr (x.words.length + 1) + j ≠
        termAddr (x.words.length + 1) + i by omega)]
      exact hI.terms j (by omega) hjlt
  · have hne_dst : isTermAddr (x.words.length + 1) x.terminals.length + u ≠
        termAddr (x.words.length + 1) + i := by simp only [termAddr, isTermAddr]; omega
    rw [List.take_succ_eq_append_getElem hilt]
    by_cases hut : u = x.terminals[i]
    · subst hut
      simp only [m, Function.update_self, List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
    · have hne_flag : isTermAddr (x.words.length + 1) x.terminals.length + u ≠
          isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i] := by omega
      simp only [m, Function.update_of_ne hne_flag, Function.update_of_ne hne_dst,
        List.mem_append, List.mem_singleton, hut, or_false]
      exact hI.isTerm u hu
  · have hne_dst : a ≠ termAddr (x.words.length + 1) + i := by omega
    have hne_flag : a ≠ isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i] := by
      simp only [termAddr, isTermAddr] at ha ⊢; omega
    simp only [m, Function.update_of_ne hne_flag, Function.update_of_ne hne_dst]
    exact hI.mem_below a ha
  · have hne_dst : a ≠ termAddr (x.words.length + 1) + i := by
      simp only [offAddr, termAddr] at ha ⊢; omega
    have hne_flag : a ≠ isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i] := by
      simp only [offAddr, isTermAddr] at ha ⊢; omega
    simp only [m, Function.update_of_ne hne_flag, Function.update_of_ne hne_dst]
    exact hI.mem_above a ha

/-- Single iteration of `buildTermsLoop`. -/
private theorem buildTermsBody_step {x : EssentialInput} {w : ℕ}
    (hv : x.IsValid) (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d : Data 12} (hI : TermsInv x (x.words.length + 1) (d.regs rIdx) d)
    (hc : (Cond.lt rIdx rK).Holds d) :
    ∃ z, ExecWithin w ram[
        rTmp ← *rSrc; *rDst ← rTmp; rTmp ← rFr + rTmp; *rTmp ← rOne;
        rSrc ← rSrc + rOne; rDst ← rDst + rOne; rIdx ← rIdx + rOne] d z 7 ∧
      (z.regs rIdx ≤ x.terminals.length ∧ TermsInv x (x.words.length + 1) (z.regs rIdx) z) ∧
      x.terminals.length - z.regs rIdx < x.terminals.length - d.regs rIdx := by
  have hlen := essentialInput_words_length x
  have hgs : graphSize x.n x.terminals.length x.m = 4 + x.terminals.length + 2 * x.n + x.m := rfl
  obtain ⟨h0, h1, hn, hk, hm, hvr, hg⟩ := hI.regs_base
  obtain ⟨hidx, hsrc, hdst, hfr⟩ := hI.regs_cur
  have hilt : d.regs rIdx < x.terminals.length := by simpa only [Cond.holds_lt, hk] using hc
  set i := d.regs rIdx
  have ht_eq : d.mem (4 + i) = x.terminals[i] := by
    rw [hI.mem_below (4 + i) (by unfold termAddr; omega), ite_eq_left (by omega)]
    exact init_mem_words_term x hilt
  have ht_lt : x.terminals[i] < x.n := hv.terminals_lt _ (List.getElem_mem hilt)
  have hf_flag : Fits w (isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i]) :=
    hfit.of_le (by unfold isTermAddr; omega)
  have hf_dst1 : Fits w (termAddr (x.words.length + 1) + i + 1) :=
    hfit.of_le (by unfold termAddr; omega)
  have hf_src1 : Fits w (4 + i + 1) := hfit.of_le (by omega)
  obtain ⟨hm_t, hm_it, hm_lo, hm_hi⟩ := buildTermsBody_mem hI hilt ht_lt
  wram_exec [h0, h1, hn, hk, hm, hvr, hg, hsrc, hdst, hfr, ht_eq]
  refine ⟨⟨by wram_simp; omega, ?_⟩, by wram_simp; omega⟩
  have hidx' : (d.set rTmp x.terminals[i]
      |>.write (termAddr (x.words.length + 1) + i) x.terminals[i]
      |>.set rTmp (isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i])
      |>.write (isTermAddr (x.words.length + 1) x.terminals.length + x.terminals[i]) 1
      |>.set rSrc (4 + i + 1) |>.set rDst (termAddr (x.words.length + 1) + i + 1)
      |>.set rIdx (i + 1)).regs rIdx = i + 1 := by wram_simp
  rw [hidx']
  exact ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hn], by wram_simp [hk],
      by wram_simp [hm], by wram_simp [hvr], by wram_simp [hg]⟩,
    ⟨by wram_simp; rfl, by wram_simp; omega, by wram_simp; omega, by wram_simp [hfr]⟩,
    hm_t, hm_it, hm_lo, hm_hi⟩

/-- Specification of `buildTermsLoop`: `9 * k + 2` instructions. -/
private theorem buildTermsLoop_spec {x : EssentialInput} {w : ℕ}
    (hv : x.IsValid) (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d₀ : Data 12} (hinv : TermsInv x (x.words.length + 1) 0 d₀) :
    ∃ y, ExecWithin w buildTermsLoop d₀ y (9 * x.terminals.length + 2) ∧
      TermsInv x (x.words.length + 1) x.terminals.length y := by
  let I (d : Data 12) : Prop :=
    d.regs rIdx ≤ x.terminals.length ∧ TermsInv x (x.words.length + 1) (d.regs rIdx) d
  obtain ⟨hidx0, _, _, _⟩ := hinv.regs_cur
  have hI0 : I d₀ := ⟨by rw [hidx0]; exact Nat.zero_le _, by rw [hidx0]; exact hinv⟩
  obtain ⟨y, hy, ⟨hle, hI⟩, hnc⟩ := ExecWithin.loop_invariant (T := 7) I
    (fun d => x.terminals.length - d.regs rIdx)
    (fun _ ⟨_, hI⟩ hc => buildTermsBody_step hv hfit hI hc) hI0
  obtain ⟨_, _, _, hk_y, _, _, _⟩ := hI.regs_base
  have hge : x.terminals.length ≤ y.regs rIdx := by
    simpa only [Cond.holds_lt, hk_y, not_lt] using hnc
  have heq : y.regs rIdx = x.terminals.length := Nat.le_antisymm hle hge
  refine ⟨y, hy.mono ?_, heq ▸ hI⟩
  rw [hidx0, Nat.sub_zero]; omega

/-- Loop invariant for `buildOffsetsLoop`. -/
private structure OffsetsInv (x : EssentialInput) (d₀ d : Data 12) : Prop where
  idx_le : d.regs rIdx ≤ x.n
  regs_base : d.regs rZero = 0 ∧ d.regs rOne = 1 ∧ d.regs rN = x.n ∧
    d.regs rK = x.terminals.length ∧ d.regs rM = x.m ∧ d.regs rV = x.vertex ∧
    d.regs rG = x.words.length + 1
  src_eq : d.regs rSrc = 4 + x.terminals.length + d.regs rIdx
  dst_eq : d.regs rDst = offAddr (x.words.length + 1) x.n x.terminals.length + (d.regs rIdx + 1)
  tmp_eq : d.regs rTmp = fwdOffset x.adj (d.regs rIdx)
  offs : ∀ q, q ≤ d.regs rIdx →
    d.mem (offAddr (x.words.length + 1) x.n x.terminals.length + q) = fwdOffset x.adj q
  mem_below : ∀ a, a < offAddr (x.words.length + 1) x.n x.terminals.length → d.mem a = d₀.mem a
  mem_above : ∀ a, tgtAddr (x.words.length + 1) x.n x.terminals.length ≤ a → d.mem a = 0

/-- Single iteration of `buildOffsetsLoop`. -/
private theorem buildOffsetsBody_step {x : EssentialInput} {w : ℕ}
    (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d₀ d : Data 12}
    (horig : ∀ a, a < x.words.length + 1 → d₀.mem a = (Data.init x.words : Data 12).mem a)
    (hI : OffsetsInv x d₀ d) (hc : (Cond.lt rIdx rN).Holds d) :
    ∃ z, ExecWithin w ram[
        rFr ← *rSrc; rTmp ← rTmp + rFr; *rDst ← rTmp;
        rSrc ← rSrc + rOne; rDst ← rDst + rOne; rIdx ← rIdx + rOne] d z 6 ∧
      OffsetsInv x d₀ z ∧ x.n - z.regs rIdx < x.n - d.regs rIdx := by
  have hlen := essentialInput_words_length x
  have hgs : graphSize x.n x.terminals.length x.m = 4 + x.terminals.length + 2 * x.n + x.m := rfl
  obtain ⟨h0, h1, hn, hk, hm, hvr, hg⟩ := hI.regs_base
  have hult : d.regs rIdx < x.n := by simpa only [Cond.holds_lt, hn] using hc
  set u := d.regs rIdx
  have hdeg_eq : d.mem (4 + x.terminals.length + u) = x.adj[u].length := by
    rw [hI.mem_below _ (by unfold offAddr; omega), horig _ (by omega)]
    exact init_mem_words_deg x hult
  have hsum_eq : fwdOffset x.adj u + x.adj[u].length = fwdOffset x.adj (u + 1) :=
    (fwdOffset_succ hult).symm
  have hsum_le : fwdOffset x.adj (u + 1) ≤ x.m := fwdOffset_le_edgeCount x.adj (u + 1)
  have hf_sum : Fits w (fwdOffset x.adj u + x.adj[u].length) := hfit.of_le (by omega)
  have hf_dst1 : Fits w (offAddr (x.words.length + 1) x.n x.terminals.length + (u + 1) + 1) :=
    hfit.of_le (by unfold offAddr; omega)
  have hf_src1 : Fits w (4 + x.terminals.length + u + 1) := hfit.of_le (by omega)
  have hsrc : d.regs rSrc = 4 + x.terminals.length + u := hI.src_eq
  have hdst : d.regs rDst = offAddr (x.words.length + 1) x.n x.terminals.length + (u + 1) :=
    hI.dst_eq
  have htmp : d.regs rTmp = fwdOffset x.adj u := hI.tmp_eq
  wram_exec [h0, h1, hn, hk, hm, hvr, hg, hsrc, hdst, htmp, hdeg_eq]
  refine ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hn], by wram_simp [hk],
      by wram_simp [hm], by wram_simp [hvr], by wram_simp [hg]⟩,
    by wram_simp; omega, by wram_simp; omega, by wram_simp [hsum_eq]; rfl, ?_, ?_, ?_⟩,
    by wram_simp; omega⟩
  · intro q hq
    have hq' : q ≤ u + 1 := by wram_simp at hq; omega
    by_cases hqu : q = u + 1
    · subst hqu; wram_simp [hsum_eq]
    · have hne : offAddr (x.words.length + 1) x.n x.terminals.length + q ≠
          offAddr (x.words.length + 1) x.n x.terminals.length + (u + 1) := by omega
      wram_simp [hne]; exact hI.offs q (by omega)
  · intro a ha
    have hne : a ≠ offAddr (x.words.length + 1) x.n x.terminals.length + (u + 1) := by omega
    wram_simp [hne]; exact hI.mem_below a ha
  · intro a ha
    have hne : a ≠ offAddr (x.words.length + 1) x.n x.terminals.length + (u + 1) := by
      simp only [tgtAddr, offAddr] at ha ⊢; omega
    wram_simp [hne]; exact hI.mem_above a ha

/-- Specification of `buildOffsetsLoop`: `8 * n + 2` instructions, preserving memory outside
`[offAddr g n k + 1, tgtAddr g n k)`. -/
private theorem buildOffsetsLoop_spec {x : EssentialInput} {w : ℕ}
    (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d₀ : Data 12}
    (hregs : d₀.regs rZero = 0 ∧ d₀.regs rOne = 1 ∧ d₀.regs rN = x.n ∧
      d₀.regs rK = x.terminals.length ∧ d₀.regs rM = x.m ∧ d₀.regs rV = x.vertex ∧
      d₀.regs rG = x.words.length + 1)
    (hcur : d₀.regs rIdx = 0 ∧ d₀.regs rSrc = 4 + x.terminals.length ∧
      d₀.regs rDst = offAddr (x.words.length + 1) x.n x.terminals.length + 1 ∧
      d₀.regs rTmp = 0)
    (hoff0 : d₀.mem (offAddr (x.words.length + 1) x.n x.terminals.length) = 0)
    (horig : ∀ a, a < x.words.length + 1 → d₀.mem a = (Data.init x.words : Data 12).mem a)
    (habove : ∀ a, tgtAddr (x.words.length + 1) x.n x.terminals.length ≤ a → d₀.mem a = 0) :
    ∃ y, ExecWithin w buildOffsetsLoop d₀ y (8 * x.n + 2) ∧
      (y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = x.n ∧
        y.regs rK = x.terminals.length ∧ y.regs rM = x.m ∧ y.regs rV = x.vertex ∧
        y.regs rG = x.words.length + 1) ∧
      y.regs rSrc = 4 + x.terminals.length + x.n ∧
      y.regs rDst = tgtAddr (x.words.length + 1) x.n x.terminals.length ∧
      (∀ q, q ≤ x.n →
        y.mem (offAddr (x.words.length + 1) x.n x.terminals.length + q) = fwdOffset x.adj q) ∧
      (∀ a, a < offAddr (x.words.length + 1) x.n x.terminals.length → y.mem a = d₀.mem a) ∧
      (∀ a, tgtAddr (x.words.length + 1) x.n x.terminals.length ≤ a → y.mem a = 0) := by
  obtain ⟨hidx0, hsrc0, hdst0, htmp0⟩ := hcur
  have hI0 : OffsetsInv x d₀ d₀ :=
    ⟨by rw [hidx0]; exact Nat.zero_le _, hregs, by rw [hidx0, hsrc0, Nat.add_zero],
      by rw [hidx0, hdst0], by rw [hidx0, htmp0, fwdOffset_zero],
      fun q hq => by
        obtain rfl : q = 0 := by omega
        simpa only [Nat.add_zero, fwdOffset_zero] using hoff0,
      fun _ _ => rfl, habove⟩
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 6) (OffsetsInv x d₀)
    (fun d => x.n - d.regs rIdx) (fun _ hI hc => buildOffsetsBody_step hfit horig hI hc) hI0
  obtain ⟨_, _, hn_y, _, _, _, _⟩ := hIy.regs_base
  have hge : x.n ≤ y.regs rIdx := by
    simpa only [Cond.holds_lt, hn_y, not_lt] using hnc
  have heq : y.regs rIdx = x.n := Nat.le_antisymm hIy.idx_le hge
  refine ⟨y, hy.mono (by rw [hidx0, Nat.sub_zero]; omega), hIy.regs_base,
    by rw [hIy.src_eq, heq], by rw [hIy.dst_eq, heq]; unfold offAddr tgtAddr; omega,
    fun q hq => hIy.offs q (by omega), hIy.mem_below, hIy.mem_above⟩

/-- Loop invariant for `buildTargetsLoop`. -/
private structure TargetsInv (x : EssentialInput) (d₀ d : Data 12) : Prop where
  idx_le : d.regs rIdx ≤ x.m
  regs_base : d.regs rZero = 0 ∧ d.regs rOne = 1 ∧ d.regs rN = x.n ∧
    d.regs rK = x.terminals.length ∧ d.regs rM = x.m ∧ d.regs rV = x.vertex ∧
    d.regs rG = x.words.length + 1
  src_eq : d.regs rSrc = 4 + x.terminals.length + x.n + d.regs rIdx
  dst_eq : d.regs rDst = tgtAddr (x.words.length + 1) x.n x.terminals.length + d.regs rIdx
  tgts : ∀ e, e < d.regs rIdx → ∀ (he : e < x.adj.flatten.length),
    d.mem (tgtAddr (x.words.length + 1) x.n x.terminals.length + e) = x.adj.flatten[e]
  mem_below : ∀ a, a < tgtAddr (x.words.length + 1) x.n x.terminals.length → d.mem a = d₀.mem a
  mem_above : ∀ a, x.words.length + 1 + graphSize x.n x.terminals.length x.m ≤ a → d.mem a = 0

/-- Single iteration of `buildTargetsLoop`. -/
private theorem buildTargetsBody_step {x : EssentialInput} {w : ℕ}
    (hv : x.IsValid) (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d₀ d : Data 12}
    (horig : ∀ a, a < x.words.length + 1 → d₀.mem a = (Data.init x.words : Data 12).mem a)
    (hI : TargetsInv x d₀ d) (hc : (Cond.lt rIdx rM).Holds d) :
    ∃ z, ExecWithin w ram[
        rTmp ← *rSrc; *rDst ← rTmp;
        rSrc ← rSrc + rOne; rDst ← rDst + rOne; rIdx ← rIdx + rOne] d z 5 ∧
      TargetsInv x d₀ z ∧ x.m - z.regs rIdx < x.m - d.regs rIdx := by
  have hlen := essentialInput_words_length x
  have hmlen : x.adj.flatten.length = x.m := length_flatten_eq_edgeCount x.adj
  have hgs : graphSize x.n x.terminals.length x.m = 4 + x.terminals.length + 2 * x.n + x.m := rfl
  obtain ⟨h0, h1, hn, hk, hm, hvr, hg⟩ := hI.regs_base
  have helt : d.regs rIdx < x.m := by simpa only [Cond.holds_lt, hm] using hc
  set e := d.regs rIdx
  have heflat : e < x.adj.flatten.length := by omega
  have hval_eq : d.mem (4 + x.terminals.length + x.n + e) = x.adj.flatten[e] := by
    rw [hI.mem_below _ (by unfold tgtAddr; omega), horig _ (by omega)]
    exact init_mem_words_edge x heflat
  have hval_lt : x.adj.flatten[e] < x.n := by
    obtain ⟨row, hrow, hu⟩ := List.mem_flatten.mp (List.getElem_mem heflat)
    exact hv.adj_lt row hrow _ hu
  have hf_val : Fits w x.adj.flatten[e] := hfit.of_le (by omega)
  have hf_dst1 : Fits w (tgtAddr (x.words.length + 1) x.n x.terminals.length + e + 1) :=
    hfit.of_le (by unfold tgtAddr; omega)
  have hf_src1 : Fits w (4 + x.terminals.length + x.n + e + 1) := hfit.of_le (by omega)
  have hsrc : d.regs rSrc = 4 + x.terminals.length + x.n + e := hI.src_eq
  have hdst : d.regs rDst = tgtAddr (x.words.length + 1) x.n x.terminals.length + e := hI.dst_eq
  wram_exec [h0, h1, hn, hk, hm, hvr, hg, hsrc, hdst, hval_eq]
  refine ⟨⟨by wram_simp; omega,
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hn], by wram_simp [hk],
      by wram_simp [hm], by wram_simp [hvr], by wram_simp [hg]⟩,
    by wram_simp; omega, by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp; omega⟩
  · intro q hq hqflat
    have hq' : q < e + 1 := by wram_simp at hq; omega
    by_cases hqe : q = e
    · subst hqe; wram_simp
    · have hne : tgtAddr (x.words.length + 1) x.n x.terminals.length + q ≠
          tgtAddr (x.words.length + 1) x.n x.terminals.length + e := by omega
      wram_simp [hne]; exact hI.tgts q (by omega) hqflat
  · intro a ha
    have hne : a ≠ tgtAddr (x.words.length + 1) x.n x.terminals.length + e := by omega
    wram_simp [hne]; exact hI.mem_below a ha
  · intro a ha
    have hne : a ≠ tgtAddr (x.words.length + 1) x.n x.terminals.length + e := by
      simp only [tgtAddr, graphSize] at ha ⊢; omega
    wram_simp [hne]; exact hI.mem_above a ha

/-- Specification of `buildTargetsLoop`: `7 * m + 2` instructions, copying `adj.flatten`. -/
private theorem buildTargetsLoop_spec {x : EssentialInput} {w : ℕ}
    (hv : x.IsValid) (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d₀ : Data 12}
    (hregs : d₀.regs rZero = 0 ∧ d₀.regs rOne = 1 ∧ d₀.regs rN = x.n ∧
      d₀.regs rK = x.terminals.length ∧ d₀.regs rM = x.m ∧ d₀.regs rV = x.vertex ∧
      d₀.regs rG = x.words.length + 1)
    (hcur : d₀.regs rIdx = 0 ∧ d₀.regs rSrc = 4 + x.terminals.length + x.n ∧
      d₀.regs rDst = tgtAddr (x.words.length + 1) x.n x.terminals.length)
    (horig : ∀ a, a < x.words.length + 1 → d₀.mem a = (Data.init x.words : Data 12).mem a)
    (habove : ∀ a, tgtAddr (x.words.length + 1) x.n x.terminals.length ≤ a → d₀.mem a = 0) :
    ∃ y, ExecWithin w buildTargetsLoop d₀ y (7 * x.m + 2) ∧
      (y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = x.n ∧
        y.regs rK = x.terminals.length ∧ y.regs rM = x.m ∧ y.regs rV = x.vertex ∧
        y.regs rG = x.words.length + 1) ∧
      y.regs rDst = x.words.length + 1 + graphSize x.n x.terminals.length x.m ∧
      (∀ e (he : e < x.adj.flatten.length),
        y.mem (tgtAddr (x.words.length + 1) x.n x.terminals.length + e) = x.adj.flatten[e]) ∧
      (∀ a, a < tgtAddr (x.words.length + 1) x.n x.terminals.length → y.mem a = d₀.mem a) ∧
      (∀ a, x.words.length + 1 + graphSize x.n x.terminals.length x.m ≤ a → y.mem a = 0) := by
  have hmlen : x.adj.flatten.length = x.m := length_flatten_eq_edgeCount x.adj
  obtain ⟨hidx0, hsrc0, hdst0⟩ := hcur
  have hI0 : TargetsInv x d₀ d₀ :=
    ⟨by rw [hidx0]; exact Nat.zero_le _, hregs, by rw [hidx0, hsrc0, Nat.add_zero],
      by rw [hidx0, hdst0]; exact (Nat.add_zero _).symm, fun e he => by omega, fun _ _ => rfl,
      fun a ha => habove a (by simp only [tgtAddr, graphSize] at ha ⊢; omega)⟩
  obtain ⟨y, hy, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 5) (TargetsInv x d₀)
    (fun d => x.m - d.regs rIdx) (fun _ hI hc => buildTargetsBody_step hv hfit horig hI hc) hI0
  obtain ⟨_, _, _, _, hm_y, _, _⟩ := hIy.regs_base
  have hge : x.m ≤ y.regs rIdx := by
    simpa only [Cond.holds_lt, hm_y, not_lt] using hnc
  have heq : y.regs rIdx = x.m := Nat.le_antisymm hIy.idx_le hge
  refine ⟨y, hy.mono (by rw [hidx0, Nat.sub_zero]; omega), hIy.regs_base,
    by rw [hIy.dst_eq, heq]; unfold tgtAddr graphSize; omega,
    fun e he => hIy.tgts e (by omega) he, hIy.mem_below, hIy.mem_above⟩

/-- Phases 1–2 of `buildGraphFromInputCode`: build header, terminals, and terminal flags. -/
private theorem buildHeaderAndTerms_spec {x : EssentialInput} {w : ℕ}
    (hv : x.IsValid)
    (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m)) :
    ∃ y, ExecWithin w buildHeaderAndTermsCode (Data.init x.words) y
        (9 * x.terminals.length + 24) ∧
      TermsInv x (x.words.length + 1) x.terminals.length y := by
  have hgs : graphSize x.n x.terminals.length x.m = 4 + x.terminals.length + 2 * x.n + x.m := rfl
  have hlen := essentialInput_words_length x
  obtain ⟨d₁, hd₁, h0, h1, hn, hk, hm, hvr, hg, hdst, hmn, hmk, hmm, hbel, habv⟩ :=
    buildHeaderCode_spec hfit
  unfold buildHeaderAndTermsCode
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hd₁ ?_)
  have hf_isT : Fits w (x.words.length + 3 + 1 + x.terminals.length) := hfit.of_le (by omega)
  have hf_dst0 : Fits w (x.words.length + 3 + 1) := hfit.of_le (by omega)
  wram_exec [h0, h1, hn, hk, hm, hvr, hg, hdst]
  refine WP.name fun d₁' hd₁' => ?_
  have hT0 : TermsInv x (x.words.length + 1) 0 d₁' := by
    rw [hd₁']
    refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hn], by wram_simp [hk],
        by wram_simp [hm], by wram_simp [hvr], by wram_simp [hg]⟩,
      ⟨by wram_simp, by wram_simp, by wram_simp; unfold termAddr; omega,
        by wram_simp; unfold isTermAddr; omega⟩,
      fun _ hj => by omega, ?_, ?_, ?_⟩
    · intro u hu
      have hge4 : x.words.length + 4 ≤ isTermAddr (x.words.length + 1) x.terminals.length + u := by
        unfold isTermAddr; omega
      wram_simp [habv _ hge4, List.take_zero, List.not_mem_nil]
    · intro a ha
      wram_simp
      by_cases hag : a < x.words.length + 1
      · rw [ite_eq_left hag]; exact hbel a hag
      · rw [ite_eq_right hag]
        by_cases ha0 : a = x.words.length + 1
        · rw [ite_eq_left ha0, ha0]; exact hmn
        · rw [ite_eq_right ha0]
          by_cases ha1 : a = x.words.length + 2
          · rw [ite_eq_left ha1, ha1]; exact hmk
          · rw [ite_eq_right ha1]
            have ha2 : a = x.words.length + 3 := by unfold termAddr at ha; omega
            rw [ha2]; exact hmm
    · intro a ha
      wram_simp
      exact habv a (by unfold offAddr at ha; omega)
  obtain ⟨d₂, hd₂, hT₂⟩ := buildTermsLoop_spec hv hfit hT0
  exact WP.of_execWithin hd₂ ⟨by omega, hT₂⟩

/-- Phase 3 of `buildGraphFromInputCode`: initialize `offsets[0] = 0` and compute CSR offsets. -/
private theorem buildOffsetsPhase_spec {x : EssentialInput} {w : ℕ}
    (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
    {d₂ : Data 12} (hT₂ : TermsInv x (x.words.length + 1) x.terminals.length d₂) :
    ∃ d₃, ExecWithin w buildOffsetsPhaseCode d₂ d₃ (8 * x.n + 7) ∧
      (d₃.regs rZero = 0 ∧ d₃.regs rOne = 1 ∧ d₃.regs rN = x.n ∧
        d₃.regs rK = x.terminals.length ∧ d₃.regs rM = x.m ∧ d₃.regs rV = x.vertex ∧
        d₃.regs rG = x.words.length + 1) ∧
      d₃.regs rSrc = 4 + x.terminals.length + x.n ∧
      d₃.regs rDst = tgtAddr (x.words.length + 1) x.n x.terminals.length ∧
      (∀ q, q ≤ x.n →
        d₃.mem (offAddr (x.words.length + 1) x.n x.terminals.length + q) = fwdOffset x.adj q) ∧
      (∀ a, a < offAddr (x.words.length + 1) x.n x.terminals.length → d₃.mem a = d₂.mem a) ∧
      (∀ a, tgtAddr (x.words.length + 1) x.n x.terminals.length ≤ a → d₃.mem a = 0) := by
  have hgs : graphSize x.n x.terminals.length x.m = 4 + x.terminals.length + 2 * x.n + x.m := rfl
  obtain ⟨h20, h21, h2n, h2k, h2m, h2v, h2g⟩ := hT₂.regs_base
  obtain ⟨_, h2src, _, h2fr⟩ := hT₂.regs_cur
  have hoff_eq : isTermAddr (x.words.length + 1) x.terminals.length + x.n =
      offAddr (x.words.length + 1) x.n x.terminals.length := by
    unfold isTermAddr offAddr; omega
  have hf_off1 : Fits w (isTermAddr (x.words.length + 1) x.terminals.length + x.n + 1) :=
    hfit.of_le (by unfold isTermAddr; omega)
  unfold buildOffsetsPhaseCode
  refine WP.exists_execWithin ?_
  wram_exec [h20, h21, h2n, h2k, h2m, h2v, h2g, h2src, h2fr]
  refine WP.name fun d₂' hd₂' => ?_
  have hbel' : ∀ a, a < offAddr (x.words.length + 1) x.n x.terminals.length →
      d₂'.mem a = d₂.mem a := by
    intro a ha
    rw [hd₂']
    have hne : a ≠ isTermAddr (x.words.length + 1) x.terminals.length + x.n := by
      rw [hoff_eq]; omega
    wram_simp [hne]
  have horig : ∀ a, a < x.words.length + 1 → d₂'.mem a = (Data.init x.words : Data 12).mem a := by
    intro a ha
    rw [hbel' a (by unfold offAddr; omega)]
    have h1 := hT₂.mem_below a (by unfold termAddr; omega)
    rw [ite_eq_left ha] at h1
    exact h1
  have habv' : ∀ a, tgtAddr (x.words.length + 1) x.n x.terminals.length ≤ a → d₂'.mem a = 0 := by
    intro a ha
    rw [hd₂']
    have hne : a ≠ isTermAddr (x.words.length + 1) x.terminals.length + x.n := by
      rw [hoff_eq]; simp only [tgtAddr, offAddr] at ha ⊢; omega
    wram_simp [hne]
    exact hT₂.mem_above a (by simp only [tgtAddr, offAddr] at ha ⊢; omega)
  have hregs' : d₂'.regs rZero = 0 ∧ d₂'.regs rOne = 1 ∧ d₂'.regs rN = x.n ∧
      d₂'.regs rK = x.terminals.length ∧ d₂'.regs rM = x.m ∧ d₂'.regs rV = x.vertex ∧
      d₂'.regs rG = x.words.length + 1 := by
    rw [hd₂']; exact ⟨by wram_simp [h20], by wram_simp [h21], by wram_simp [h2n],
      by wram_simp [h2k], by wram_simp [h2m], by wram_simp [h2v], by wram_simp [h2g]⟩
  have hcur' : d₂'.regs rIdx = 0 ∧ d₂'.regs rSrc = 4 + x.terminals.length ∧
      d₂'.regs rDst = offAddr (x.words.length + 1) x.n x.terminals.length + 1 ∧
      d₂'.regs rTmp = 0 := by
    rw [hd₂']; exact ⟨by wram_simp, by wram_simp [h2src], by wram_simp [hoff_eq], by wram_simp⟩
  have hoff0 : d₂'.mem (offAddr (x.words.length + 1) x.n x.terminals.length) = 0 := by
    rw [hd₂']; wram_simp [← hoff_eq]
  obtain ⟨d₃, hd₃, hr3, hs3, hd3, ho3, hb3, ha3⟩ :=
    buildOffsetsLoop_spec hfit hregs' hcur' hoff0 horig habv'
  exact WP.of_execWithin hd₃ ⟨by omega, hr3, hs3, hd3, ho3,
    fun a ha => (hb3 a ha).trans (hbel' a ha), ha3⟩

/-- Assemble `HoldsGraph` from the final memory of `buildGraphFromInputCode`. -/
private theorem buildGraph_holdsGraph {x : EssentialInput} {d₂ d₃ d₄ : Data 12}
    (hT₂ : TermsInv x (x.words.length + 1) x.terminals.length d₂)
    (h3offs : ∀ q, q ≤ x.n →
      d₃.mem (offAddr (x.words.length + 1) x.n x.terminals.length + q) = fwdOffset x.adj q)
    (h3bel : ∀ a, a < offAddr (x.words.length + 1) x.n x.terminals.length → d₃.mem a = d₂.mem a)
    (h4tgts : ∀ e (he : e < x.adj.flatten.length),
      d₄.mem (tgtAddr (x.words.length + 1) x.n x.terminals.length + e) = x.adj.flatten[e])
    (h4bel : ∀ a, a < tgtAddr (x.words.length + 1) x.n x.terminals.length → d₄.mem a = d₃.mem a) :
    HoldsGraph d₄.mem (x.words.length + 1) x.adj x.terminals := by
  have hmem_bel_off : ∀ a, a < offAddr (x.words.length + 1) x.n x.terminals.length →
      d₄.mem a = d₂.mem a := fun a ha =>
    (h4bel a (by simp only [offAddr, tgtAddr] at ha ⊢; omega)).trans (h3bel a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h4tgts⟩
  · rw [hmem_bel_off _ (by unfold offAddr; omega)]
    have h := hT₂.mem_below (x.words.length + 1) (by unfold termAddr; omega)
    simpa only [lt_irrefl, ↓reduceIte] using h
  · rw [hmem_bel_off _ (by unfold offAddr; omega)]
    have h := hT₂.mem_below (x.words.length + 1 + 1) (by unfold termAddr; omega)
    simpa only [show ¬ x.words.length + 1 + 1 < x.words.length + 1 by omega,
      show x.words.length + 1 + 1 ≠ x.words.length + 1 by omega, ↓reduceIte] using h
  · rw [hmem_bel_off _ (by unfold offAddr; omega)]
    have h := hT₂.mem_below (x.words.length + 1 + 2) (by unfold termAddr; omega)
    simpa only [show ¬ x.words.length + 1 + 2 < x.words.length + 1 by omega,
      show x.words.length + 1 + 2 ≠ x.words.length + 1 by omega,
      show x.words.length + 1 + 2 ≠ x.words.length + 1 + 1 by omega, ↓reduceIte,
      EssentialInput.m, edgeCount] using h
  · intro i hi
    rw [hmem_bel_off _ (by unfold termAddr offAddr; omega)]
    exact hT₂.terms i hi hi
  · intro u hu
    rw [hmem_bel_off _ (by unfold isTermAddr offAddr; dsimp only [EssentialInput.n]; omega)]
    simpa only [List.take_length] using hT₂.isTerm u hu
  · intro u hu
    rw [h4bel _ (by unfold offAddr tgtAddr; dsimp only [EssentialInput.n]; omega)]
    exact h3offs u hu

/-- Postcondition of `buildGraphFromInputCode`: records the output graph base, query vertex,
frontier, held CSR graph, and zeroed memory above the frontier. -/
structure BuildGraphPost (x : EssentialInput) (y : Data 12) : Prop where
  /-- Register `rG` holds the graph base address `x.words.length + 1`. -/
  regs_rG_eq : y.regs rG = x.words.length + 1
  /-- Register `rV` holds the query vertex `x.vertex`. -/
  regs_rV_eq : y.regs rV = x.vertex
  /-- Register `rFr` holds the new frontier immediately after the graph block. -/
  regs_rFr_eq : y.regs rFr = x.words.length + 1 + graphSize x.n x.terminals.length x.m
  /-- Memory holds the CSR graph `(x.adj, x.terminals)` at `x.words.length + 1`. -/
  holdsGraph : HoldsGraph y.mem (x.words.length + 1) x.adj x.terminals
  /-- Every memory cell at or above the new frontier is `0`. -/
  zero_above : ∀ a, x.words.length + 1 + graphSize x.n x.terminals.length x.m ≤ a → y.mem a = 0

/-- Full specification of `buildGraphFromInputCode`: from `Data.init x.words` on a valid
`EssentialInput`, builds `HoldsGraph y.mem (x.words.length + 1) x.adj x.terminals` in
`8 * x.n + 9 * x.terminals.length + 7 * x.m + 35` instructions, leaving `g` in `rG`, `x.vertex` in
`rV`, the new frontier `g + graphSize n k m` in `rFr`, and `0` in every cell at or above `rFr`. -/
theorem buildGraphFromInputCode_spec {x : EssentialInput} {w : ℕ}
    (hv : x.IsValid)
    (hfit : Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m)) :
    ∃ y, ExecWithin w buildGraphFromInputCode (Data.init x.words) y
        (8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) ∧
      BuildGraphPost x y := by
  obtain ⟨d₂, hd₂, hT₂⟩ := buildHeaderAndTerms_spec hv hfit
  obtain ⟨d₃, hd₃, ⟨h30, h31, h3n, h3k, h3m, h3v, h3g⟩, h3src, h3dst, h3offs, h3bel, h3abv⟩ :=
    buildOffsetsPhase_spec hfit hT₂
  have hstep3 : ExecWithin (B := .standard) w ram[rIdx ← rZero] d₃ (d₃.set rIdx 0) 1 :=
    (Exec.op (B := .standard) (w := w) (o := Op.copy rIdx rZero) (x := d₃) (y := d₃.set rIdx 0)
      (by simp only [Op.eval, h30])).within
  have horig3 : ∀ a, a < x.words.length + 1 →
      (d₃.set rIdx 0).mem a = (Data.init x.words : Data 12).mem a := fun a ha => by
    rw [Data.set_mem_apply, h3bel a (by unfold offAddr; omega)]
    have h1 := hT₂.mem_below a (by unfold termAddr; omega)
    rwa [ite_eq_left ha] at h1
  obtain ⟨d₄, hd₄, ⟨_, _, _, _, _, h4v, h4g⟩, h4dst, h4tgts, h4bel, h4abv⟩ :=
    buildTargetsLoop_spec hv hfit
      ⟨by wram_simp [h30], by wram_simp [h31], by wram_simp [h3n], by wram_simp [h3k],
        by wram_simp [h3m], by wram_simp [h3v], by wram_simp [h3g]⟩
      ⟨by wram_simp, by wram_simp [h3src], by wram_simp [h3dst]⟩ horig3 h3abv
  have hstep4 : ExecWithin (B := .standard) w ram[rFr ← rDst] d₄
      (d₄.set rFr (x.words.length + 1 + graphSize x.n x.terminals.length x.m)) 1 :=
    (Exec.op (B := .standard) (w := w) (o := Op.copy rFr rDst) (x := d₄)
      (y := d₄.set rFr (x.words.length + 1 + graphSize x.n x.terminals.length x.m))
      (by simp only [Op.eval, h4dst])).within
  exact ⟨d₄.set rFr (x.words.length + 1 + graphSize x.n x.terminals.length x.m),
    (hd₂.seq (hd₃.seq (hstep3.seq (hd₄.seq hstep4)))).mono (by omega),
    ⟨by wram_simp [h4g], by wram_simp [h4v], by wram_simp,
      buildGraph_holdsGraph hT₂ h3offs h3bel h4tgts h4bel,
      fun a ha => by wram_simp [h4abv a ha]⟩⟩

end Papers.arxiv_2608_30945.RAM

end
