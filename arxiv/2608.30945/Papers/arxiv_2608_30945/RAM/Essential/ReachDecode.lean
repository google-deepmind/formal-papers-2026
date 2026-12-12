/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Bridge.Essential
import Papers.arxiv_2608_30945.RAM.Essential.NetworkMath

/-!
# Decoding flow answers and extracting non-return arcs for Proposition 3.2

This file defines the register bank (`ReachReg`, 20 registers) and contiguous scratch-memory layout
starting at frontier `fr` for the linear-time residual-reachability postprocessing of
Proposition 3.2, and implements the first half (`decodeAndEmitCode`):

1. `initReachRegsCode`: reads `n`, `k`, `m` from `HoldsGraph`, computes `M_H = n + 1 + m + k`,
   `N_H = 2 * n + 2`, and `rOne = 1`.
2. `decodeFlowsCode`: decodes the first `M_H` flow values from `outputList mem ansAddr` (each flow
   value lies in `[0, k + 1]` and thus occupies `[0, 0]` or `[0, 1, u]`) into
   `[flowBase, flowBase + M_H)`.
3. `emitArcsCode`: writes the `M_H` non-return arcs of `essentialFlowInstance adj ts v` into
   parallel arrays `tail`, `head`, `cap` in `O(n + m + k)` time.

Memory below `fr` is preserved and memory at or above `revDegBase fr n m k` remains zero.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Register bank and scratch layout -/

namespace ReachReg

/-- Graph base address `g` (input, preserved). -/
@[expose] def rG : Fin 20 := ⟨0, by decide⟩
/-- Query vertex `v` (input, preserved). -/
@[expose] def rV : Fin 20 := ⟨1, by decide⟩
/-- Flow answer address `ansAddr` (input, preserved). -/
@[expose] def rAns : Fin 20 := ⟨2, by decide⟩
/-- Scratch frontier `fr` (input; updated to new frontier at end of `reachEssentialCode`). -/
@[expose] def rFr : Fin 20 := ⟨3, by decide⟩
/-- Output list address `outAddr` (output of `reachEssentialCode`). -/
@[expose] def rOut : Fin 20 := ⟨4, by decide⟩
/-- Vertex count `n`. -/
@[expose] def rN : Fin 20 := ⟨5, by decide⟩
/-- Terminal count `k`. -/
@[expose] def rK : Fin 20 := ⟨6, by decide⟩
/-- Edge count `m`. -/
@[expose] def rM : Fin 20 := ⟨7, by decide⟩
/-- Non-return arc count `M_H = n + 1 + m + k`. -/
@[expose] def rMH : Fin 20 := ⟨8, by decide⟩
/-- Network vertex count `N_H = 2 * n + 2`. -/
@[expose] def rNH : Fin 20 := ⟨9, by decide⟩
/-- Constant `1`. -/
@[expose] def rOne : Fin 20 := ⟨10, by decide⟩
/-- Scratch register `A`. -/
@[expose] def rA : Fin 20 := ⟨11, by decide⟩
/-- Scratch register `B`. -/
@[expose] def rB : Fin 20 := ⟨12, by decide⟩
/-- Scratch register `C`. -/
@[expose] def rC : Fin 20 := ⟨13, by decide⟩
/-- Scratch register `D`. -/
@[expose] def rD : Fin 20 := ⟨14, by decide⟩
/-- Scratch register `E`. -/
@[expose] def rE : Fin 20 := ⟨15, by decide⟩
/-- Scratch register `F`. -/
@[expose] def rF : Fin 20 := ⟨16, by decide⟩
/-- Scratch register `P`. -/
@[expose] def rP : Fin 20 := ⟨17, by decide⟩
/-- Scratch register `Q`. -/
@[expose] def rQ : Fin 20 := ⟨18, by decide⟩
/-- Scratch register `S`. -/
@[expose] def rS : Fin 20 := ⟨19, by decide⟩

end ReachReg

/-- Number of non-return arcs in `essentialFlowInstance`: `n + 1 + m + k`. -/
@[expose] def reachMH (n m k : ℕ) : ℕ := n + 1 + m + k

/-- Number of vertices in `essentialFlowInstance`: `2 * n + 2`. -/
@[expose] def reachNH (n : ℕ) : ℕ := 2 * n + 2

/-- Base address of decoded flow array `flow[0 .. M_H - 1]`. -/
@[expose] def flowBase (fr : ℕ) : ℕ := fr

/-- Base address of arc tail array `tail[0 .. M_H - 1]`. -/
@[expose] def tailBase (fr n m k : ℕ) : ℕ := fr + reachMH n m k

/-- Base address of arc head array `head[0 .. M_H - 1]`. -/
@[expose] def headBase (fr n m k : ℕ) : ℕ := fr + 2 * reachMH n m k

/-- Base address of arc capacity array `cap[0 .. M_H - 1]`. -/
@[expose] def capBase (fr n m k : ℕ) : ℕ := fr + 3 * reachMH n m k

/-- Base address of reverse-residual degree array `revDeg[0 .. N_H - 1]`. -/
@[expose] def revDegBase (fr n m k : ℕ) : ℕ := fr + 4 * reachMH n m k

/-- Base address of reverse-residual CSR offsets `revOff[0 .. N_H]`. -/
@[expose] def revOffBase (fr n m k : ℕ) : ℕ := fr + 4 * reachMH n m k + reachNH n

/-- Base address of reverse-residual CSR cursors `revCur[0 .. N_H - 1]`. -/
@[expose] def revCurBase (fr n m k : ℕ) : ℕ := fr + 4 * reachMH n m k + 2 * reachNH n + 1

/-- Base address of reverse-residual CSR targets `revTgt[0 .. 2 * M_H - 1]`. -/
@[expose] def revTgtBase (fr n m k : ℕ) : ℕ := fr + 4 * reachMH n m k + 3 * reachNH n + 1

/-- Base address of reachability flags `reach[0 .. N_H - 1]`. -/
@[expose] def reachArrBase (fr n m k : ℕ) : ℕ := fr + 6 * reachMH n m k + 3 * reachNH n + 1

/-- Base address of BFS queue `queue[0 .. N_H - 1]`. -/
@[expose] def queueBase (fr n m k : ℕ) : ℕ := fr + 6 * reachMH n m k + 4 * reachNH n + 1

/-- Base address of the output essential-terminals list at the frontier. -/
@[expose] def outListBase (fr n m k : ℕ) : ℕ := fr + 6 * reachMH n m k + 5 * reachNH n + 1

/-- Total scratch words before the output list (`16 * n + 6 * m + 6 * k + 17`). -/
@[expose] def reachScratchSize (n m k : ℕ) : ℕ := 6 * reachMH n m k + 5 * reachNH n + 1

/-- Base registers held throughout the residual-reachability phases. -/
structure ReachBaseRegs (d : Data 20) (g v ansAddr fr n k m : ℕ) : Prop where
  /-- Graph base address `g`. -/
  reg_g : d.regs ReachReg.rG = g
  /-- Query vertex `v`. -/
  reg_v : d.regs ReachReg.rV = v
  /-- Flow answer address `ansAddr`. -/
  reg_ans : d.regs ReachReg.rAns = ansAddr
  /-- Scratch frontier `fr`. -/
  reg_fr : d.regs ReachReg.rFr = fr
  /-- Vertex count `n`. -/
  reg_n : d.regs ReachReg.rN = n
  /-- Terminal count `k`. -/
  reg_k : d.regs ReachReg.rK = k
  /-- Edge count `m`. -/
  reg_m : d.regs ReachReg.rM = m
  /-- Non-return arc count `M_H = n + 1 + m + k`. -/
  reg_mh : d.regs ReachReg.rMH = reachMH n m k
  /-- Network vertex count `N_H = 2 * n + 2`. -/
  reg_nh : d.regs ReachReg.rNH = reachNH n
  /-- Constant `1`. -/
  reg_one : d.regs ReachReg.rOne = 1

/-- Memory holds the `M_H` non-return arcs `edges` in `tailBase`, `headBase`, `capBase`. -/
structure HoldsNonRetArcs (mem : ℕ → ℕ) (fr n m k : ℕ) (edges : List Edge) : Prop where
  /-- Exact number of non-return arcs. -/
  len_eq : edges.length = reachMH n m k
  /-- Arc tails stored at `tailBase`. -/
  tail_eq : ∀ j (hj : j < edges.length), mem (tailBase fr n m k + j) = edges[j].tail
  /-- Arc heads stored at `headBase`. -/
  head_eq : ∀ j (hj : j < edges.length), mem (headBase fr n m k + j) = edges[j].head
  /-- Arc upper capacities stored at `capBase`. -/
  cap_eq : ∀ j (hj : j < edges.length), (mem (capBase fr n m k + j) : ℤ) = edges[j].upper
  /-- All arc endpoints are strictly less than `reachNH n`. -/
  ends_lt : ∀ j (hj : j < edges.length),
    edges[j].tail < reachNH n ∧ edges[j].head < reachNH n

/-- Memory holds the first `M_H` integer flow values at `flowBase fr`. -/
structure HoldsNonRetFlows (mem : ℕ → ℕ) (fr n m k : ℕ) (flows : List ℤ) : Prop where
  /-- At least `M_H` flow entries are present. -/
  len_ge : reachMH n m k ≤ flows.length
  /-- Each stored word equals the corresponding integer flow value. -/
  flow_eq : ∀ j, j < reachMH n m k → (mem (flowBase fr + j) : ℤ) = flows.getD j 0

/-! ## Pure properties of non-return edges and single-digit flow encodings -/

/-- The non-return edges of `essentialFlowInstance adj ts v`. -/
@[expose] def nonRetEdges (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : List Edge :=
  (essentialFlowInstance adj ts v).edges.dropLast

private theorem nonRetEdges_eq (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    nonRetEdges adj ts v =
      (List.range adj.length).map (fun x =>
        arc (2 * x) (2 * x + 1) (if x = v then ts.length + 1 else 1) 0) ++
      [arc (2 * adj.length) (2 * v) (ts.length + 1) 0] ++
      (List.range adj.length).flatMap (fun x =>
        (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) (ts.length + 1) 0) ++
      ts.map (fun t => arc (2 * t + 1) (2 * adj.length + 1) (ts.length + 1) 0) := by
  unfold nonRetEdges essentialFlowInstance
  simp only [List.dropLast_concat]

/-- Length of `nonRetEdges adj ts v` equals `reachMH n m k`. -/
theorem length_nonRetEdges (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (nonRetEdges adj ts v).length = reachMH adj.length (edgeCount adj) ts.length := by
  have hm : (essentialFlowInstance adj ts v).edges.length =
      adj.length + 1 + edgeCount adj + ts.length + 1 := essentialFlowInstance_m adj ts v
  simp only [nonRetEdges, List.length_dropLast, hm, reachMH]
  omega

private theorem length_graphArcs (adj : List (List ℕ)) (K : ℕ) :
    ((List.range adj.length).flatMap fun x =>
      (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) K 0).length = edgeCount adj := by
  rw [List.length_flatMap]
  have hmap : ((List.range adj.length).map fun x =>
      ((adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) K 0).length) =
      adj.map List.length := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
    have hi' : i < adj.length := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  rw [hmap, edgeCount]

private theorem graphArcs_getElem {adj : List (List ℕ)} {K x j : ℕ}
    (hx : x < adj.length) (hj : j < adj[x].length) :
    ((List.range adj.length).flatMap fun u =>
      (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) K 0)[fwdOffset adj x + j]'(by
        rw [length_graphArcs]
        have h1 := fwdOffset_succ hx
        have h2 := fwdOffset_le_edgeCount adj (x + 1)
        omega) =
      arc (2 * x + 1) (2 * adj[x][j]) K 0 := by
  have hsplit : List.range adj.length =
      List.range x ++ x :: (List.range adj.length).drop (x + 1) := by
    have h1 := (List.take_append_drop x (List.range adj.length)).symm
    have htake : (List.range adj.length).take x = List.range x := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hx)]
    have hdrop : (List.range adj.length).drop x = x :: (List.range adj.length).drop (x + 1) := by
      have hx' : x < (List.range adj.length).length := by simp only [List.length_range]; exact hx
      rw [← List.cons_getElem_drop_succ (h := hx'), List.getElem_range]
    rw [htake, hdrop] at h1
    exact h1
  let f : ℕ → List Edge := fun u => (adj.getD u []).map fun y => arc (2 * u + 1) (2 * y) K 0
  have hflat : (List.range adj.length).flatMap f =
      (List.range x).flatMap f ++ f x ++ ((List.range adj.length).drop (x + 1)).flatMap f := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpre_len : ((List.range x).flatMap f).length = fwdOffset adj x := by
    rw [List.length_flatMap]
    have hmap : (List.range x).map (fun u => (f u).length) = (adj.take x).map List.length := by
      refine List.ext_getElem
        (by simp only [List.length_map, List.length_range, List.length_take]; omega)
        fun i hi _ => ?_
      have hi' : i < x := by simpa only [List.length_map, List.length_range] using hi
      have hix : i < adj.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, f, List.length_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix, Option.getD_some]
    rw [hmap, fwdOffset]
  have hfx_eq : f x = adj[x].map fun y => arc (2 * x + 1) (2 * y) K 0 := by
    simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
  have hlt1 : fwdOffset adj x + j < ((List.range x).flatMap f ++ f x).length := by
    rw [List.length_append, hpre_len, hfx_eq, List.length_map]; omega
  have hget : ((List.range adj.length).flatMap f)[fwdOffset adj x + j]'(by
      rw [length_graphArcs]; have := fwdOffset_succ hx; have := fwdOffset_le_edgeCount adj (x + 1)
      omega) = (f x)[j]'(by rw [hfx_eq, List.length_map]; exact hj) := by
    simp only [hflat]
    rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
    simp only [hpre_len, Nat.add_sub_cancel_left]
  rw [hget]
  simp only [hfx_eq, List.getElem_map]

/-- Indexing into the split-arc prefix (`j < n`) of `nonRetEdges`. -/
theorem nonRetEdges_split {adj : List (List ℕ)} {ts : List ℕ} {v x : ℕ} (hx : x < adj.length) :
    (nonRetEdges adj ts v)[x]'(by rw [length_nonRetEdges]; unfold reachMH; omega) =
      arc (2 * x) (2 * x + 1) (if x = v then ts.length + 1 else 1) 0 := by
  simp only [nonRetEdges_eq]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton]; omega),
    List.getElem_append_left (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton]; omega),
    List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hx),
    List.getElem_map, List.getElem_range]

/-- Indexing into the source arc (`j = n`) of `nonRetEdges`. -/
theorem nonRetEdges_src (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (nonRetEdges adj ts v)[adj.length]'(by rw [length_nonRetEdges]; unfold reachMH; omega) =
      arc (2 * adj.length) (2 * v) (ts.length + 1) 0 := by
  simp only [nonRetEdges_eq]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton]; omega),
    List.getElem_append_left (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton]; omega),
    List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
  simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]

/-- Indexing into the graph-arc segment (`n + 1 + e`) of `nonRetEdges`. -/
theorem nonRetEdges_graph {adj : List (List ℕ)} {ts : List ℕ} {v x e : ℕ}
    (hx : x < adj.length) (he₁ : fwdOffset adj x ≤ e) (he₂ : e < fwdOffset adj (x + 1)) :
    (nonRetEdges adj ts v)[adj.length + 1 + e]'(by
      rw [length_nonRetEdges]; unfold reachMH
      have := fwdOffset_le_edgeCount adj (x + 1); omega) =
      arc (2 * x + 1) (2 * adj.flatten[e]'(by
        rw [length_flatten_eq_edgeCount]
        have := fwdOffset_le_edgeCount adj (x + 1); omega)) (ts.length + 1) 0 := by
  have hj_lt : e - fwdOffset adj x < adj[x].length := by
    have := fwdOffset_succ hx; omega
  have he_eq : e = fwdOffset adj x + (e - fwdOffset adj x) := by omega
  have hflat_eq : adj.flatten[e]'(by
      rw [length_flatten_eq_edgeCount]
      have := fwdOffset_le_edgeCount adj (x + 1); omega) = adj[x][e - fwdOffset adj x] := by
    have h := getElem_flatten_fwdOffset hx hj_lt
    simpa only [← he_eq] using h
  rw [hflat_eq]
  simp only [nonRetEdges_eq]
  have hglen := length_graphArcs adj (ts.length + 1)
  have hle_m : e < edgeCount adj := lt_of_lt_of_le he₂ (fwdOffset_le_edgeCount adj (x + 1))
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton, hglen]; omega),
    List.getElem_append_right (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton]; omega)]
  have hidx : adj.length + 1 + e -
      (((List.range adj.length).map fun x =>
          arc (2 * x) (2 * x + 1) (if x = v then ts.length + 1 else 1) 0) ++
        [arc (2 * adj.length) (2 * v) (ts.length + 1) 0]).length =
      fwdOffset adj x + (e - fwdOffset adj x) := by
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
    omega
  simp only [hidx]
  exact graphArcs_getElem hx hj_lt

/-- Indexing into the terminal-arc suffix (`n + 1 + m + i`) of `nonRetEdges`. -/
theorem nonRetEdges_term {adj : List (List ℕ)} {ts : List ℕ} {v i : ℕ} (hi : i < ts.length) :
    (nonRetEdges adj ts v)[adj.length + 1 + edgeCount adj + i]'(by
      rw [length_nonRetEdges]; unfold reachMH; omega) =
      arc (2 * ts[i] + 1) (2 * adj.length + 1) (ts.length + 1) 0 := by
  simp only [nonRetEdges_eq]
  have hglen := length_graphArcs adj (ts.length + 1)
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_map,
      List.length_range, List.length_singleton, hglen]; omega)]
  have hidx : adj.length + 1 + edgeCount adj + i -
      (((List.range adj.length).map fun x =>
          arc (2 * x) (2 * x + 1) (if x = v then ts.length + 1 else 1) 0) ++
        [arc (2 * adj.length) (2 * v) (ts.length + 1) 0] ++
        (List.range adj.length).flatMap (fun x =>
          (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) (ts.length + 1) 0)).length = i := by
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton, hglen]
    omega
  simp only [hidx, List.getElem_map]

/-- Word offset of the `j`-th encoded flow value inside the payload of `F.answer I`. -/
@[expose] def flowEncOffset (I : MinCostFlow.Instance) (f : Fin I.m → ℤ) (j : ℕ) : ℕ :=
  (((List.finRange I.m).take j).flatMap fun i => encodeInt I.limbWidth (f i)).length

private theorem flowEncOffset_zero (I : MinCostFlow.Instance) (f : Fin I.m → ℤ) :
    flowEncOffset I f 0 = 0 := by
  simp only [flowEncOffset, List.take_zero, List.flatMap_nil, List.length_nil]

private theorem flowEncOffset_succ {I : MinCostFlow.Instance} (f : Fin I.m → ℤ)
    {j : ℕ} (hj : j < I.m) :
    flowEncOffset I f (j + 1) =
      flowEncOffset I f j + (encodeInt I.limbWidth (f ⟨j, hj⟩)).length := by
  have hj' : j < (List.finRange I.m).length := by simp only [List.length_finRange]; exact hj
  simp only [flowEncOffset, List.take_succ_eq_append_getElem hj', List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.getElem_finRange, Fin.cast_mk]

private theorem flowEncOffset_le_length {I : MinCostFlow.Instance} (f : Fin I.m → ℤ) (j : ℕ) :
    flowEncOffset I f j ≤
      ((List.finRange I.m).flatMap fun i => encodeInt I.limbWidth (f i)).length := by
  have h := congrArg (fun l => (l.flatMap fun i => encodeInt I.limbWidth (f i)).length)
    (List.take_append_drop j (List.finRange I.m))
  simp only [List.flatMap_append, List.length_append] at h
  unfold flowEncOffset
  omega

private theorem getElem_encoded_flow {I : MinCostFlow.Instance} (f : Fin I.m → ℤ)
    {j r : ℕ} (hj : j < I.m) (hr : r < (encodeInt I.limbWidth (f ⟨j, hj⟩)).length) :
    let out := 1 :: (List.finRange I.m).flatMap fun i => encodeInt I.limbWidth (f i)
    out[1 + flowEncOffset I f j + r]'(by
      have h1 := flowEncOffset_succ f hj
      have h2 := flowEncOffset_le_length f (j + 1)
      simp only [out, List.length_cons]; omega) =
      (encodeInt I.limbWidth (f ⟨j, hj⟩))[r] := by
  intro out
  have hj' : j < (List.finRange I.m).length := by simp only [List.length_finRange]; exact hj
  have hsplit : List.finRange I.m =
      (List.finRange I.m).take j ++ ⟨j, hj⟩ :: (List.finRange I.m).drop (j + 1) := by
    have h := (List.take_append_drop j (List.finRange I.m)).symm
    rw [← List.cons_getElem_drop_succ (h := hj'), List.getElem_finRange] at h
    exact h
  have hflat : (List.finRange I.m).flatMap (fun i => encodeInt I.limbWidth (f i)) =
      ((List.finRange I.m).take j).flatMap (fun i => encodeInt I.limbWidth (f i)) ++
      encodeInt I.limbWidth (f ⟨j, hj⟩) ++
      ((List.finRange I.m).drop (j + 1)).flatMap (fun i => encodeInt I.limbWidth (f i)) := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hidx : 1 + flowEncOffset I f j + r = (flowEncOffset I f j + r) + 1 := by omega
  simp only [out, hidx, List.getElem_cons_succ, hflat]
  have hlt1 : flowEncOffset I f j + r <
      (((List.finRange I.m).take j).flatMap (fun i => encodeInt I.limbWidth (f i)) ++
        encodeInt I.limbWidth (f ⟨j, hj⟩)).length := by
    rw [List.length_append]; unfold flowEncOffset; omega
  rw [List.getElem_append_left hlt1, List.getElem_append_right (by unfold flowEncOffset; omega)]
  simp only [flowEncOffset, Nat.add_sub_cancel_left]

/-- Every edge of `essentialFlowInstance adj ts v` has lower capacity `0` and upper capacity at
most `ts.length + 1`. -/
private theorem essentialFlowInstance_edge_bounds (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ)
    (j : Fin (essentialFlowInstance adj ts v).m) :
    ((essentialFlowInstance adj ts v).edge j).lower = 0 ∧
      ((essentialFlowInstance adj ts v).edge j).upper ≤ (ts.length + 1 : ℤ) := by
  have hmem : (essentialFlowInstance adj ts v).edge j ∈ (essentialFlowInstance adj ts v).edges :=
    List.getElem_mem j.isLt
  generalize (essentialFlowInstance adj ts v).edge j = e at hmem ⊢
  simp only [essentialFlowInstance, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton, List.mem_flatMap] at hmem
  rcases hmem with ((((⟨x, _, rfl⟩ | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl)
  · simp only [arc]; split_ifs <;> exact ⟨trivial, by push_cast; omega⟩
  · exact ⟨rfl, by simp only [arc]; push_cast; omega⟩
  · exact ⟨rfl, by simp only [arc]; push_cast; omega⟩
  · exact ⟨rfl, by simp only [arc]; push_cast; omega⟩
  · exact ⟨rfl, by simp only [arc]; push_cast; omega⟩

/-- For any integral feasible flow `f` of `essentialFlowInstance`, every entry `f j` is nonnegative
and at most `k + 1`, so its encoding is either `[0, 0]` or `[0, 1, (f j).toNat]`. -/
theorem essentialFlow_entry_encode {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ}
    (hf : (essentialFlowInstance adj ts v).IsFeasible (fun j => (f j : ℝ)))
    (j : Fin (essentialFlowInstance adj ts v).m) :
    let I := essentialFlowInstance adj ts v
    0 ≤ f j ∧ (f j).toNat ≤ ts.length + 1 ∧
      encodeInt I.limbWidth (f j) =
        if (f j).toNat = 0 then [0, 0] else [0, 1, (f j).toNat] := by
  intro I
  obtain ⟨hlow, hup⟩ := essentialFlowInstance_edge_bounds adj ts v j
  obtain ⟨hge, hle⟩ := hf.right j
  have h0 : (0 : ℤ) ≤ f j := by
    have : ((I.edge j).lower : ℝ) ≤ (f j : ℝ) := hge
    rw [hlow, Int.cast_zero] at this
    exact_mod_cast this
  have hle_k : f j ≤ (ts.length + 1 : ℤ) := by
    have : (f j : ℝ) ≤ ((I.edge j).upper : ℝ) := hle
    have h1 : f j ≤ ((essentialFlowInstance adj ts v).edge j).upper := by exact_mod_cast this
    omega
  have hu_eq : ((f j).toNat : ℤ) = f j := Int.toNat_of_nonneg h0
  have hu_le : (f j).toNat ≤ ts.length + 1 := by omega
  have hK_lt : ts.length + 1 < 2 ^ I.limbWidth := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  refine ⟨h0, hu_le, ?_⟩
  split_ifs with hz
  · have hfz : f j = 0 := by omega
    rw [hfz, encodeInt_zero]
  · rw [← hu_eq, encodeInt_pos_lt (by omega) (by omega), Int.toNat_natCast]

/-! ## Phase 1: Initialize reachability base registers -/

/-- Phase 1: read `n`, `k`, `m` from `HoldsGraph` and compute `M_H`, `N_H`, `rOne`. -/
@[expose] def initReachRegsCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rOne ← #1;
    ReachReg.rN ← *ReachReg.rG;
    ReachReg.rA ← ReachReg.rG + ReachReg.rOne;
    ReachReg.rK ← *ReachReg.rA;
    ReachReg.rA ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rM ← *ReachReg.rA;
    ReachReg.rMH ← ReachReg.rN + ReachReg.rOne;
    ReachReg.rMH ← ReachReg.rMH + ReachReg.rM;
    ReachReg.rMH ← ReachReg.rMH + ReachReg.rK;
    ReachReg.rNH ← ReachReg.rN + ReachReg.rN;
    ReachReg.rNH ← ReachReg.rNH + ReachReg.rOne;
    ReachReg.rNH ← ReachReg.rNH + ReachReg.rOne
  ]

/-- `initReachRegsCode` uses no `rand` instruction. -/
theorem isRandFree_initReachRegsCode : initReachRegsCode.IsRandFree := by
  unfold initReachRegsCode; decide

/-- Specification of `initReachRegsCode`: establishes `ReachBaseRegs` in 12 instructions without
modifying memory. -/
theorem initReachRegsCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {x : Data 20} (hg : HoldsGraph x.mem g adj ts)
    (hrG : x.regs ReachReg.rG = g) (hrV : x.regs ReachReg.rV = v)
    (hrAns : x.regs ReachReg.rAns = ansAddr) (hrFr : x.regs ReachReg.rFr = fr)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length)) :
    ∃ y, ExecWithin w initReachRegsCode x y 12 ∧
      ReachBaseRegs y g v ansAddr fr adj.length ts.length (edgeCount adj) ∧
      y.mem = x.mem := by
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  have hf : ∀ z, z ≤ fr + reachScratchSize n m k → Fits w z := fun z hz => hfit.of_le hz
  have hf1 : Fits w 1 := hf 1 (by unfold reachScratchSize reachMH reachNH; omega)
  have hfg1 : Fits w (g + 1) := hf _ (by
    unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hfg11 : Fits w (g + 1 + 1) := hf _ (by
    unfold graphSize at hg_le; unfold reachScratchSize reachMH reachNH; omega)
  have hf_n1 : Fits w (n + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_n1m : Fits w (n + 1 + m) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_mh : Fits w (n + 1 + m + k) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2n : Fits w (n + n) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_2n1 : Fits w (n + n + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_nh : Fits w (n + n + 1 + 1) := hf _ (by unfold reachScratchSize reachMH reachNH; omega)
  have hgm : x.mem (g + 1 + 1) = m := by rw [show g + 1 + 1 = g + 2 by omega]; exact hg.header_m
  unfold initReachRegsCode
  wram_exec [hrG, hrV, hrAns, hrFr, hg.header_n, hg.header_k, hgm]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> wram_simp
  · exact hrG
  · exact hrV
  · exact hrAns
  · exact hrFr
  · rfl
  · rfl
  · unfold reachMH; rfl
  · unfold reachNH; dsimp only [n]; omega

/-! ## Phase 2: Decode the `M_H` non-return flow values -/

/-- Loop body of `decodeFlowsCode`: decodes one single-digit flow value (`[0, 0]` or `[0, 1, u]`)
and stores it at `*rB`. -/
@[expose] def decodeFlowsBody : Code Basis.standard 20 :=
  ram[
    ReachReg.rD ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rE ← *ReachReg.rD;
    ReachReg.rF ← #0;
    if ReachReg.rF < ReachReg.rE then [
      ReachReg.rD ← ReachReg.rD + ReachReg.rOne;
      ReachReg.rE ← *ReachReg.rD;
      *ReachReg.rB ← ReachReg.rE;
      ReachReg.rD ← #3;
      ReachReg.rA ← ReachReg.rA + ReachReg.rD
    ] else [
      *ReachReg.rB ← ReachReg.rF;
      ReachReg.rD ← #2;
      ReachReg.rA ← ReachReg.rA + ReachReg.rD
    ];
    ReachReg.rB ← ReachReg.rB + ReachReg.rOne;
    ReachReg.rC ← ReachReg.rC + ReachReg.rOne
  ]

/-- Phase 2: decode the first `M_H` flow entries from `outputList mem ansAddr` into
`[flowBase fr, flowBase fr + M_H)`. -/
@[expose] def decodeFlowsCode : Code Basis.standard 20 :=
  ram[
    ReachReg.rA ← ReachReg.rAns + ReachReg.rOne;
    ReachReg.rA ← ReachReg.rA + ReachReg.rOne;
    ReachReg.rB ← ReachReg.rFr;
    ReachReg.rC ← #0;
    ⟪.loop (.lt ReachReg.rC ReachReg.rMH) decodeFlowsBody⟫
  ]

/-- `decodeFlowsCode` uses no `rand` instruction. -/
theorem isRandFree_decodeFlowsCode : decodeFlowsCode.IsRandFree := by
  unfold decodeFlowsCode decodeFlowsBody; decide

/-- Loop invariant for `decodeFlowsCode`. -/
private structure DecodeInv (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ) (mem₀ : ℕ → ℕ) (d : Data 20) : Prop where
  base : ReachBaseRegs d g v ansAddr fr adj.length ts.length (edgeCount adj)
  j_le : d.regs ReachReg.rC ≤ reachMH adj.length (edgeCount adj) ts.length
  ptr_eq : d.regs ReachReg.rA = ansAddr + 2 + flowEncOffset (essentialFlowInstance adj ts v) f
    (d.regs ReachReg.rC)
  dst_eq : d.regs ReachReg.rB = flowBase fr + d.regs ReachReg.rC
  decoded : ∀ i, i < d.regs ReachReg.rC →
    (d.mem (flowBase fr + i) : ℤ) =
      ((List.finRange (essentialFlowInstance adj ts v).m).map f).getD i 0
  frame_lo : ∀ a, a < fr → d.mem a = mem₀ a
  zero_hi : ∀ a, flowBase fr + d.regs ReachReg.rC ≤ a → d.mem a = 0

/-- Reading the `r`-th word of the encoded `j`-th flow entry from memory. -/
private theorem decodeFlows_read_enc {g v ansAddr fr j r : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hout : outputList mem₀ ansAddr =
      1 :: (List.finRange (essentialFlowInstance adj ts v).m).flatMap
        fun i => encodeInt (essentialFlowInstance adj ts v).limbWidth (f i))
    (hans_end : ansAddr + 1 + (outputList mem₀ ansAddr).length ≤ fr)
    (hinv : DecodeInv g v ansAddr fr adj ts f mem₀ d)
    (hj_m : j < (essentialFlowInstance adj ts v).m)
    (hr : r < (encodeInt (essentialFlowInstance adj ts v).limbWidth (f ⟨j, hj_m⟩)).length) :
    d.mem (ansAddr + 2 + flowEncOffset (essentialFlowInstance adj ts v) f j + r) =
      (encodeInt (essentialFlowInstance adj ts v).limbWidth (f ⟨j, hj_m⟩))[r] := by
  let I := essentialFlowInstance adj ts v
  have hsucc : flowEncOffset I f (j + 1) =
      flowEncOffset I f j + (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length :=
    flowEncOffset_succ f hj_m
  have hle_out : flowEncOffset I f (j + 1) ≤
      ((List.finRange I.m).flatMap fun i => encodeInt I.limbWidth (f i)).length :=
    flowEncOffset_le_length f (j + 1)
  have hlen_out : (outputList mem₀ ansAddr).length =
      ((List.finRange I.m).flatMap fun i => encodeInt I.limbWidth (f i)).length + 1 := by
    rw [hout, List.length_cons]
  have hlt_fr : ansAddr + 2 + flowEncOffset I f j + r < fr := by dsimp only [I] at *; omega
  rw [hinv.frame_lo _ hlt_fr]
  have hidx : ansAddr + 2 + flowEncOffset I f j + r =
      ansAddr + 1 + (1 + flowEncOffset I f j + r) := by omega
  have hlt_len : 1 + flowEncOffset I f j + r < (outputList mem₀ ansAddr).length := by
    dsimp only [I] at *; omega
  rw [hidx, ← getElem_outputList mem₀ ansAddr (1 + flowEncOffset I f j + r) hlt_len]
  simpa only [hout] using getElem_encoded_flow f hj_m hr

/-- Re-establish `DecodeInv` and decrease the loop measure after decoding entry `j`. -/
private theorem decodeFlows_step_inv {g v ansAddr fr j u : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ} {mem₀ : ℕ → ℕ} {d z : Data 20}
    (hinv : DecodeInv g v ansAddr fr adj ts f mem₀ d)
    (hj_eq : d.regs ReachReg.rC = j)
    (hj : j < reachMH adj.length (edgeCount adj) ts.length)
    (hj_m : j < (essentialFlowInstance adj ts v).m)
    (hu_eq : (u : ℤ) = f ⟨j, hj_m⟩)
    (hbase_z : ReachBaseRegs z g v ansAddr fr adj.length ts.length (edgeCount adj))
    (hrA : z.regs ReachReg.rA = ansAddr + 2 +
      flowEncOffset (essentialFlowInstance adj ts v) f (j + 1))
    (hrB : z.regs ReachReg.rB = flowBase fr + (j + 1))
    (hrC : z.regs ReachReg.rC = j + 1)
    (hmem : z.mem = Function.update d.mem (flowBase fr + j) u) :
    DecodeInv g v ansAddr fr adj ts f mem₀ z ∧
      reachMH adj.length (edgeCount adj) ts.length - z.regs ReachReg.rC <
        reachMH adj.length (edgeCount adj) ts.length - d.regs ReachReg.rC := by
  have hmaps_get :
      ((List.finRange (essentialFlowInstance adj ts v).m).map f).getD j 0 = (u : ℤ) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact hj_m),
      Option.getD_some, List.getElem_map, List.getElem_finRange, Fin.cast_mk, hu_eq]
  refine ⟨⟨hbase_z, by omega, by rw [hrC]; exact hrA, by rw [hrC]; exact hrB, ?_, ?_, ?_⟩, by omega⟩
  · intro i hi
    rw [hrC] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · rw [hmem, Function.update_of_ne (by omega)]
      exact hinv.decoded i (by omega)
    · rw [hmem, Function.update_self, hmaps_get]
  · intro a ha
    rw [hmem, Function.update_of_ne (by unfold flowBase; omega)]
    exact hinv.frame_lo a ha
  · intro a ha
    rw [hrC] at ha
    rw [hmem, Function.update_of_ne (by omega)]
    exact hinv.zero_hi a (by omega)

/-- Helper: transport `ReachBaseRegs` when every base register is unchanged. -/
private theorem decodeFlows_base_frame {g v ansAddr fr n k m : ℕ} {d z : Data 20}
    (hb : ReachBaseRegs d g v ansAddr fr n k m)
    (h : ∀ r, r = ReachReg.rG ∨ r = ReachReg.rV ∨ r = ReachReg.rAns ∨ r = ReachReg.rFr ∨
      r = ReachReg.rN ∨ r = ReachReg.rK ∨ r = ReachReg.rM ∨ r = ReachReg.rMH ∨
      r = ReachReg.rNH ∨ r = ReachReg.rOne → z.regs r = d.regs r) :
    ReachBaseRegs z g v ansAddr fr n k m :=
  ⟨(h _ (Or.inl rfl)).trans hb.reg_g,
   (h _ (Or.inr (Or.inl rfl))).trans hb.reg_v,
   (h _ (Or.inr (Or.inr (Or.inl rfl)))).trans hb.reg_ans,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hb.reg_fr,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hb.reg_n,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hb.reg_k,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hb.reg_m,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans
     hb.reg_mh,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))).trans
     hb.reg_nh,
   (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))).trans
     hb.reg_one⟩

/-- Helper: reading the flag word at `ansAddr + 2 + flowEncOffset I f j + 1` and pointer fits. -/
private theorem decodeFlows_read_flag {w g v ansAddr fr j : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hout : outputList mem₀ ansAddr =
      1 :: (List.finRange (essentialFlowInstance adj ts v).m).flatMap
        fun i => encodeInt (essentialFlowInstance adj ts v).limbWidth (f i))
    (hans_end : ansAddr + 1 + (outputList mem₀ ansAddr).length ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length))
    (hinv : DecodeInv g v ansAddr fr adj ts f mem₀ d)
    (hj_m : j < (essentialFlowInstance adj ts v).m)
    (henc : encodeInt (essentialFlowInstance adj ts v).limbWidth (f ⟨j, hj_m⟩) =
      if (f ⟨j, hj_m⟩).toNat = 0 then [0, 0] else [0, 1, (f ⟨j, hj_m⟩).toNat]) :
    let I := essentialFlowInstance adj ts v
    let u := (f ⟨j, hj_m⟩).toNat
    d.mem (ansAddr + 2 + flowEncOffset I f j + 1) = (if u = 0 then 0 else 1) ∧
      1 ≤ (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length ∧
      (∀ t, t ≤ (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length →
        Fits w (ansAddr + 2 + flowEncOffset I f j + t)) := by
  intro I u
  have hsucc := flowEncOffset_succ f hj_m
  have hle_out := flowEncOffset_le_length f (j + 1)
  have hlen_out : (outputList mem₀ ansAddr).length =
      ((List.finRange I.m).flatMap fun i => encodeInt I.limbWidth (f i)).length + 1 := by
    rw [hout, List.length_cons]
  have hr1 : 1 < (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length := by
    rw [henc]; split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  refine ⟨?_, by omega, fun t ht =>
    hfit.of_le (by dsimp only [I] at *; unfold reachScratchSize reachMH reachNH; omega)⟩
  rw [decodeFlows_read_enc hout hans_end hinv hj_m hr1]
  have hget1 : ∀ l : List ℕ, l = (if u = 0 then [0, 0] else [0, 1, u]) →
      ∀ h, l[1]'h = if u = 0 then 0 else 1 := by rintro _ rfl _; split_ifs <;> rfl
  exact hget1 _ henc hr1

/-- Helper: reading the nonzero value word at `ansAddr + 2 + flowEncOffset I f j + 2`. -/
private theorem decodeFlows_read_val {g v ansAddr fr j : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hout : outputList mem₀ ansAddr =
      1 :: (List.finRange (essentialFlowInstance adj ts v).m).flatMap
        fun i => encodeInt (essentialFlowInstance adj ts v).limbWidth (f i))
    (hans_end : ansAddr + 1 + (outputList mem₀ ansAddr).length ≤ fr)
    (hinv : DecodeInv g v ansAddr fr adj ts f mem₀ d)
    (hj_m : j < (essentialFlowInstance adj ts v).m)
    (henc : encodeInt (essentialFlowInstance adj ts v).limbWidth (f ⟨j, hj_m⟩) =
      if (f ⟨j, hj_m⟩).toNat = 0 then [0, 0] else [0, 1, (f ⟨j, hj_m⟩).toNat])
    (huz : (f ⟨j, hj_m⟩).toNat ≠ 0) :
    let I := essentialFlowInstance adj ts v
    (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length = 3 ∧
      d.mem (ansAddr + 2 + flowEncOffset I f j + 2) = (f ⟨j, hj_m⟩).toNat := by
  intro I
  have hlen3 : (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length = 3 := by
    rw [henc, ite_eq_right huz]; rfl
  refine ⟨hlen3, ?_⟩
  rw [decodeFlows_read_enc hout hans_end hinv hj_m (by dsimp only [I] at hlen3; omega)]
  have hget2 : ∀ l : List ℕ, l = [0, 1, (f ⟨j, hj_m⟩).toNat] →
      ∀ h, l[2]'h = (f ⟨j, hj_m⟩).toNat := by rintro _ rfl _; rfl
  exact hget2 _ (henc.trans (ite_eq_right huz)) _

/-- Helper: one step of `decodeFlowsBody` when `j < M_H`. -/
private theorem decodeFlowsBody_step {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ} {mem₀ : ℕ → ℕ} {d : Data 20}
    (hf : (essentialFlowInstance adj ts v).IsFeasible (fun j => (f j : ℝ)))
    (hout : outputList mem₀ ansAddr =
      1 :: (List.finRange (essentialFlowInstance adj ts v).m).flatMap
        fun i => encodeInt (essentialFlowInstance adj ts v).limbWidth (f i))
    (hans_end : ansAddr + 1 + (outputList mem₀ ansAddr).length ≤ fr)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length))
    (hinv : DecodeInv g v ansAddr fr adj ts f mem₀ d)
    (hcond : (Cond.lt ReachReg.rC ReachReg.rMH).Holds d) :
    ∃ z, ExecWithin w decodeFlowsBody d z 12 ∧
      DecodeInv g v ansAddr fr adj ts f mem₀ z ∧
      reachMH adj.length (edgeCount adj) ts.length - z.regs ReachReg.rC <
        reachMH adj.length (edgeCount adj) ts.length - d.regs ReachReg.rC := by
  let I := essentialFlowInstance adj ts v
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set MH := reachMH n m k
  set j := d.regs ReachReg.rC with hj_eq
  have hj : j < MH := by simpa only [Cond.holds_lt, hinv.base.reg_mh] using hcond
  have hm_eq : I.m = MH + 1 := essentialFlowInstance_m adj ts v
  have hj_m : j < I.m := by omega
  obtain ⟨hf_nn, _, henc⟩ := essentialFlow_entry_encode hf ⟨j, hj_m⟩
  set u := (f ⟨j, hj_m⟩).toNat
  have hu_eq : (u : ℤ) = f ⟨j, hj_m⟩ := Int.toNat_of_nonneg hf_nn
  have hsucc := flowEncOffset_succ f hj_m
  obtain ⟨hmem_d, h1_le_enc, hptr_fit⟩ := decodeFlows_read_flag hout hans_end hfit hinv hj_m henc
  have hbase := hinv.base
  have hdst_fit : Fits w (flowBase fr + j + 1) :=
    hfit.of_le (by
      dsimp only [MH] at hj; unfold flowBase reachScratchSize reachMH reachNH at *; omega)
  have hj1_fit : Fits w (j + 1) :=
    hfit.of_le (by dsimp only [MH] at hj; unfold reachScratchSize reachMH reachNH at *; omega)
  have hf3 : Fits w 3 := hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega)
  have hf2 : Fits w 2 := hf3.of_le (by omega)
  have hf_p1 : Fits w (ansAddr + 2 + flowEncOffset (essentialFlowInstance adj ts v) f j + 1) :=
    hptr_fit 1 h1_le_enc
  unfold decodeFlowsBody; refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_one, hinv.ptr_eq, hinv.dst_eq, hj_eq.symm, hmem_d]
  · have huz : u ≠ 0 := by split_ifs at hc <;> omega
    obtain ⟨hlen3, hmem_u⟩ := decodeFlows_read_val hout hans_end hinv hj_m henc huz
    refine decodeFlows_step_inv hinv hj_eq.symm hj hj_m hu_eq
      (decodeFlows_base_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
      (by wram_simp; rw [hsucc, hlen3]; omega)
      (by wram_simp; omega) (by wram_simp) ?_
    simp only [Data.set_mem, Data.write_mem]
    rw [show ansAddr + 2 + flowEncOffset (essentialFlowInstance adj ts v) f j + 1 + 1 =
      ansAddr + 2 + flowEncOffset I f j + 2 from rfl, hmem_u]
  · have huz : u = 0 := by split_ifs at hc <;> omega
    have hlen2 : (encodeInt I.limbWidth (f ⟨j, hj_m⟩)).length = 2 := by
      rw [henc, ite_eq_left huz]; rfl
    exact decodeFlows_step_inv hinv hj_eq.symm hj hj_m hu_eq
      (decodeFlows_base_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp))
      (by wram_simp; dsimp only [I] at hsucc hlen2; rw [hsucc, hlen2]; omega)
      (by wram_simp; omega) (by wram_simp) (by simp only [Data.set_mem, Data.write_mem, huz])
  · rw [Nat.add_assoc]; exact hptr_fit 2 (by
      rw [henc, ite_eq_right (by split_ifs at hc <;> omega)]; simp only [List.length_cons]; omega)
  · exact hptr_fit 3 (by
      rw [henc, ite_eq_right (by split_ifs at hc <;> omega)]; simp only [List.length_cons]; omega)
  · exact hptr_fit 2 (by rw [henc, ite_eq_left (by split_ifs at hc <;> omega)]; decide)

/-- Postcondition of `decodeFlowsCode`: preserves base registers and memory below `fr`, writes the
`M_H` decoded non-return flow values at `flowBase fr`, and leaves memory at or above `tailBase`
equal to `0`. -/
structure DecodeFlowsPost (g v ansAddr fr : ℕ) (adj : List (List ℕ)) (ts : List ℕ)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ) (x y : Data 20) : Prop where
  /-- Base registers hold the reachability layout parameters. -/
  base_regs : ReachBaseRegs y g v ansAddr fr adj.length ts.length (edgeCount adj)
  /-- Memory holds the `M_H` decoded non-return flows at `flowBase fr`. -/
  holds_flows : HoldsNonRetFlows y.mem fr adj.length (edgeCount adj) ts.length
    ((List.finRange (essentialFlowInstance adj ts v).m).map f)
  /-- Every memory cell strictly below `fr` is unchanged. -/
  frame_below : ∀ a, a < fr → y.mem a = x.mem a
  /-- Every memory cell at or above `tailBase` is `0`. -/
  zero_above : ∀ a, tailBase fr adj.length (edgeCount adj) ts.length ≤ a → y.mem a = 0

/-- Specification of `decodeFlowsCode`: decodes the `M_H` non-return flows into
`[flowBase fr, flowBase fr + M_H)` in `14 * M_H + 6` instructions. -/
theorem decodeFlowsCode_spec {w g v ansAddr fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {f : Fin (essentialFlowInstance adj ts v).m → ℤ} {x : Data 20}
    (hbase : ReachBaseRegs x g v ansAddr fr adj.length ts.length (edgeCount adj))
    (hf : (essentialFlowInstance adj ts v).IsFeasible (fun j => (f j : ℝ)))
    (hout : outputList x.mem ansAddr =
      1 :: (List.finRange (essentialFlowInstance adj ts v).m).flatMap
        fun i => encodeInt (essentialFlowInstance adj ts v).limbWidth (f i))
    (hans_end : ansAddr + 1 + (outputList x.mem ansAddr).length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit : Fits w (fr + reachScratchSize adj.length (edgeCount adj) ts.length)) :
    ∃ y, ExecWithin w decodeFlowsCode x y
        (14 * reachMH adj.length (edgeCount adj) ts.length + 6) ∧
      DecodeFlowsPost g v ansAddr fr adj ts f x y := by
  let I := essentialFlowInstance adj ts v
  set n := adj.length; set k := ts.length; set m := edgeCount adj
  set MH := reachMH n m k
  have hlen_out_pos : 1 ≤ (outputList x.mem ansAddr).length := by
    rw [hout, List.length_cons]; omega
  have hf_ans2 : Fits w (ansAddr + 2) :=
    hfit.of_le (by unfold reachScratchSize reachMH reachNH; omega)
  have hf_ans1 : Fits w (ansAddr + 1) := hf_ans2.of_le (by omega)
  have hf_ans11 : Fits w (ansAddr + 1 + 1) := hf_ans2.of_le (by omega)
  unfold decodeFlowsCode
  refine WP.exists_execWithin ?_
  wram_exec [hbase.reg_ans, hbase.reg_one, hbase.reg_fr]
  refine WP.name fun d hd => ?_
  have hinv0 : DecodeInv g v ansAddr fr adj ts f x.mem d := by
    rw [hd]
    exact ⟨decodeFlows_base_frame hbase
        (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp),
      by wram_simp; exact Nat.zero_le _, by wram_simp; rw [flowEncOffset_zero],
      by wram_simp; rfl, fun _ h => by wram_simp at h,
      fun _ _ => by wram_simp, fun a ha => by wram_simp at ha; exact hzero a ha⟩
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_invariant
    (DecodeInv g v ansAddr fr adj ts f x.mem)
    (fun z => MH - z.regs ReachReg.rC)
    (fun z hz hc => decodeFlowsBody_step hf hout hans_end hfit hz hc) hinv0
  have hc_eq : y.regs ReachReg.rC = MH := by
    simp only [Cond.holds_lt, hinv_y.base.reg_mh, not_lt] at hdone
    have := hinv_y.j_le; dsimp only [MH, n, m, k] at *; omega
  have hlen_f : ((List.finRange (essentialFlowInstance adj ts v).m).map f).length = MH + 1 := by
    rw [List.length_map, List.length_finRange]
    dsimp only [MH, n, m, k]
    exact essentialFlowInstance_m adj ts v
  refine WP.of_execWithin hy ?_
  refine ⟨by rw [hd]; wram_simp; dsimp only [MH, n, m, k]; omega,
    ⟨hinv_y.base,
      ⟨by dsimp only [MH, n, m, k] at hlen_f ⊢; omega,
        fun j hj => hinv_y.decoded j (by dsimp only [MH, n, m, k] at hc_eq; omega)⟩,
      hinv_y.frame_lo,
      fun a ha => hinv_y.zero_hi a (by
        unfold tailBase flowBase at *; dsimp only [MH, n, m, k] at hc_eq; omega)⟩⟩


end Papers.arxiv_2608_30945.RAM

end
