/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Ops.AliveFlags

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Deleting a vertex set from the held CSR (`Algorithm.deleteVertices`)

This file implements two structured word-RAM routines over `RAM.Weighted.HoldsState`:

* `deleteVerticesCSRCode`: given a pre-populated `0/1` flag array at `rFlag` indicating membership
  in a vertex list `xs`, compacts the CSR of `S.adj` in place to `Algorithm.deleteVertices S.adj xs`
  in `14 * n + 12 * m + 15` instructions. This routine is also reused by `RoundAndRemove.lean`.
* `deleteVerticesCode`: given `xs` as a list in memory, temporarily marks `xs` in `[fr, fr + n)`
  via `setFlagsCode`, runs `deleteVerticesCSRCode`, and clears the temporary flags back to `0`,
  updating the held state to `{ S with adj := Algorithm.deleteVertices S.adj xs }` in
  `14 * n + 12 * m + 14 * |xs| + 25` instructions without advancing the frontier `fr`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure list lemmas for `Algorithm.deleteVertices` -/

/-- Row `u` of `deleteVertices adj xs`. -/
theorem deleteVertices_getElem {adj : List (List ℕ)} {xs : List ℕ} {u : ℕ}
    (hu : u < (Algorithm.deleteVertices adj xs).length) :
    (Algorithm.deleteVertices adj xs)[u] =
      if u ∈ xs then [] else (adj[u]'(deleteVertices_length adj xs ▸ hu)).filter (· ∉ xs) := by
  unfold Algorithm.deleteVertices
  exact List.getElem_mapIdx

/-- Prefix monotonicity of CSR offsets under `deleteVertices`. -/
private theorem csrOffset_deleteVertices_le (adj : List (List ℕ)) (xs : List ℕ) {u : ℕ}
    (hu : u ≤ adj.length) :
    csrOffset (Algorithm.deleteVertices adj xs) u ≤ csrOffset adj u := by
  induction u with
  | zero => simp only [csrOffset, List.take_zero, List.map_nil, List.sum_nil, le_refl]
  | succ u ih =>
    have hu' : u < adj.length := by omega
    rw [csrOffset_succ (u := u) (by rw [deleteVertices_length]; exact hu'), csrOffset_succ hu',
      deleteVertices_getElem]
    have hrow : (if u ∈ xs then [] else adj[u].filter (· ∉ xs)).length ≤ adj[u].length := by
      split_ifs
      · exact Nat.zero_le _
      · exact List.length_filter_le _ _
    have := ih (by omega)
    omega

/-! ## Routine 1: `deleteVerticesCSRCode` -/

namespace DeleteVerticesCSRReg
/-- State header address `st`. -/
abbrev rSt : Fin 14 := ⟨0, by decide⟩
/-- Base address of `0/1` flag array (`n` words). -/
abbrev rFlag : Fin 14 := ⟨1, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 14 := ⟨2, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 14 := ⟨3, by decide⟩
/-- Base address `offBase st n`. -/
abbrev rOff : Fin 14 := ⟨4, by decide⟩
/-- Base address `edgeBase st n`. -/
abbrev rEdge : Fin 14 := ⟨5, by decide⟩
/-- Current vertex `u`. -/
abbrev rU : Fin 14 := ⟨6, by decide⟩
/-- Next vertex `u + 1`. -/
abbrev rU1 : Fin 14 := ⟨7, by decide⟩
/-- CSR write cursor. -/
abbrev rWrite : Fin 14 := ⟨8, by decide⟩
/-- Current row start / CSR read cursor. -/
abbrev rRead : Fin 14 := ⟨9, by decide⟩
/-- Current row end `oldOff[u + 1]`. -/
abbrev rEnd : Fin 14 := ⟨10, by decide⟩
/-- Current vertex or edge target. -/
abbrev rCur : Fin 14 := ⟨11, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 14 := ⟨12, by decide⟩
/-- Scratch value register. -/
abbrev rTmp : Fin 14 := ⟨13, by decide⟩
end DeleteVerticesCSRReg

section DeleteVerticesCSR
open DeleteVerticesCSRReg

/-- Inner loop body of `deleteVerticesCSRCode`: keeps edge target `rCur` iff `flag[rCur] ≠ 1`. -/
@[expose] def deleteVerticesInner : Code .standard 14 :=
  ram[
    rAddr ← rEdge + rRead;
    rCur ← *rAddr;
    rAddr ← rFlag + rCur;
    rTmp ← *rAddr;
    if rTmp = rOne then [
      rRead ← rRead + rOne
    ] else [
      rAddr ← rEdge + rWrite;
      *rAddr ← rCur;
      rWrite ← rWrite + rOne;
      rRead ← rRead + rOne
    ]
  ]

/-- Outer loop body of `deleteVerticesCSRCode`: compacts row `rU`. -/
@[expose] def deleteVerticesOuter : Code .standard 14 :=
  ram[
    rAddr ← rOff + rU;
    *rAddr ← rWrite;
    rU1 ← rU + rOne;
    rAddr ← rOff + rU1;
    rEnd ← *rAddr;
    rAddr ← rFlag + rU;
    rCur ← *rAddr;
    if rCur = rOne then [
      rRead ← rEnd
    ] else [
      while rRead < rEnd do [ ⟪deleteVerticesInner⟫ ]
    ];
    rU ← rU1
  ]

/-- Compacts the CSR of a held state in place to `Algorithm.deleteVertices S.adj xs`, using the
`0/1` flag array at `rFlag` (`flag[v] = 1 ↔ v ∈ xs`). -/
@[expose] def deleteVerticesCSRCode : Code .standard 14 :=
  ram[
    rOne ← #1;
    rN ← *rSt;
    rTmp ← #11;
    rAddr ← rSt + rTmp;
    rOff ← *rAddr;
    rTmp ← #12;
    rAddr ← rSt + rTmp;
    rEdge ← *rAddr;
    rU ← #0;
    rWrite ← #0;
    rRead ← *rOff;
    while rU < rN do [ ⟪deleteVerticesOuter⟫ ];
    rAddr ← rOff + rN;
    *rAddr ← rWrite
  ]

/-- `deleteVerticesCSRCode` is `rand`-free. -/
theorem isRandFree_deleteVerticesCSRCode : deleteVerticesCSRCode.IsRandFree := by decide +kernel

/-- Outer loop invariant for `deleteVerticesCSRCode`. -/
private structure DelVertOuterInv (mem0 : ℕ → ℕ) (st flagPtr : ℕ) (adj : List (List ℕ))
    (xs : List ℕ) (d : Data 14) : Prop where
  rSt_eq : d.regs rSt = st
  rFlag_eq : d.regs rFlag = flagPtr
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  rU_le : d.regs rU ≤ adj.length
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.deleteVertices adj xs) (d.regs rU)
  rRead_eq : d.regs rRead = csrOffset adj (d.regs rU)
  off_new : ∀ v < d.regs rU,
    d.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteVertices adj xs) v
  off_old : ∀ v, d.regs rU ≤ v → v ≤ adj.length →
    d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_prev : ∀ v (hv : v < d.regs rU) j
      (hj : j < ((Algorithm.deleteVertices adj xs)[v]'(by
        rw [deleteVertices_length]; have := rU_le; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) v + j) =
        ((Algorithm.deleteVertices adj xs)[v]'(by
          rw [deleteVertices_length]; have := rU_le; omega))[j]
  edge_old : ∀ p, csrOffset adj (d.regs rU) ≤ p → p < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p)
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → d.mem p = mem0 p

/-- Inner loop invariant while compacting a surviving row `u ∉ xs`. -/
private structure DelVertInnerInv (mem0 : ℕ → ℕ) (st flagPtr u : ℕ) (adj : List (List ℕ))
    (xs : List ℕ) (hu : u < adj.length) (d : Data 14) : Prop where
  rSt_eq : d.regs rSt = st
  rFlag_eq : d.regs rFlag = flagPtr
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  rU1_eq : d.regs rU1 = u + 1
  rEnd_eq : d.regs rEnd = csrOffset adj (u + 1)
  rRead_ge : csrOffset adj u ≤ d.regs rRead
  rRead_le : d.regs rRead ≤ csrOffset adj (u + 1)
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.deleteVertices adj xs) u +
    ((adj[u].take (d.regs rRead - csrOffset adj u)).filter (· ∉ xs)).length
  off_new : ∀ v ≤ u,
    d.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteVertices adj xs) v
  off_old : ∀ v, u < v → v ≤ adj.length →
    d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_prev : ∀ v (hv : v < u) j
      (hj : j < ((Algorithm.deleteVertices adj xs)[v]'(by
        rw [deleteVertices_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) v + j) =
        ((Algorithm.deleteVertices adj xs)[v]'(by rw [deleteVertices_length]; omega))[j]
  edge_cur : Block.HoldsList
    (edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) u)
    ((adj[u].take (d.regs rRead - csrOffset adj u)).filter (· ∉ xs)) d.mem
  edge_old : ∀ p, d.regs rRead ≤ p → p < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p)
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → d.mem p = mem0 p

/-- Helper: memory preservation of `DelVertInnerInv` when writing `adj[u][j]` to `edge[rWrite]`. -/
private theorem delVertInner_write_inv {mem0 : ℕ → ℕ} {st flagPtr u j : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} {hu : u < adj.length} {d : Data 14}
    (hI : DelVertInnerInv mem0 st flagPtr u adj xs hu d)
    (hj_lt : j < adj[u].length) (hread_eq : d.regs rRead = csrOffset adj u + j)
    (hwr_le : d.regs rWrite ≤ d.regs rRead) (hnot : adj[u][j] ∉ xs) :
    let d' := ((((((d.set rAddr (edgeBase st adj.length + d.regs rRead)).set rCur adj[u][j]).set
      rAddr (flagPtr + adj[u][j])).set rTmp 0).set rAddr (edgeBase st adj.length + d.regs rWrite)
      ).write (edgeBase st adj.length + d.regs rWrite) adj[u][j]).set rWrite (d.regs rWrite + 1)
    DelVertInnerInv mem0 st flagPtr u adj xs hu (d'.set rRead (d.regs rRead + 1)) := by
  have hoff_succ := csrOffset_succ hu
  have hoff_le := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
  have hsub_j : d.regs rRead - csrOffset adj u = j := by omega
  have hpref : (adj[u].take (d.regs rRead + 1 - csrOffset adj u)).filter (· ∉ xs) =
      (adj[u].take j).filter (· ∉ xs) ++ [adj[u][j]] := by
    rw [show d.regs rRead + 1 - csrOffset adj u = j + 1 by omega,
      List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [hnot, not_false_eq_true, decide_true, ↓reduceIte]
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
    by wram_simp [hI.rU1_eq], by wram_simp [hI.rEnd_eq], by wram_simp; omega,
    by wram_simp; omega,
    by wram_simp [hpref, List.length_append, List.length_singleton, hI.rWrite_eq, hsub_j]; omega,
    fun v hv => by
      have hne : offBase st adj.length + v ≠ edgeBase st adj.length + d.regs rWrite := by
        dsimp only [offBase, edgeBase]; omega
      wram_simp [hne]; exact hI.off_new v hv,
    fun v hv1 hv2 => by
      have hne : offBase st adj.length + v ≠ edgeBase st adj.length + d.regs rWrite := by
        dsimp only [offBase, edgeBase]; omega
      wram_simp [hne]; exact hI.off_old v hv1 hv2,
    fun v hv k hk => by
      have hle_u : csrOffset (Algorithm.deleteVertices adj xs) (v + 1) ≤
          csrOffset (Algorithm.deleteVertices adj xs) u :=
        csrOffset_mono (by omega) (by rw [deleteVertices_length]; omega)
      have hsucc_v := csrOffset_succ (adj := Algorithm.deleteVertices adj xs) (u := v)
        (by rw [deleteVertices_length]; omega)
      have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) v + k ≠
          edgeBase st adj.length + d.regs rWrite := by rw [hI.rWrite_eq]; omega
      wram_simp [hne]; exact hI.edge_prev v hv k hk,
    by
      wram_simp [hpref]
      rw [show edgeBase st adj.length + d.regs rWrite = edgeBase st adj.length +
        csrOffset (Algorithm.deleteVertices adj xs) u + ((adj[u].take j).filter (· ∉ xs)).length by
        rw [hI.rWrite_eq, hsub_j]; omega]
      exact (hsub_j ▸ hI.edge_cur).append_one adj[u][j],
    fun p hp1 hp2 => by
      wram_simp at hp1
      have hne : edgeBase st adj.length + p ≠ edgeBase st adj.length + d.regs rWrite := by omega
      wram_simp [hne]; exact hI.edge_old p (by omega) hp2,
    fun p hp => by
      have hne : p ≠ edgeBase st adj.length + d.regs rWrite := by
        dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega
      wram_simp [hne]; exact hI.mem_out p hp⟩

/-- Helper: preserving `DelVertInnerInv` when skipping `adj[u][j] ∈ xs`. -/
private theorem delVertInner_skip_inv {mem0 : ℕ → ℕ} {st flagPtr u j : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} {hu : u < adj.length} {d : Data 14}
    (hI : DelVertInnerInv mem0 st flagPtr u adj xs hu d)
    (hj_lt : j < adj[u].length) (hread_eq : d.regs rRead = csrOffset adj u + j)
    (hmem_xs : adj[u][j] ∈ xs) :
    let d' := ((((d.set rAddr (edgeBase st adj.length + d.regs rRead)).set rCur adj[u][j]).set
      rAddr (flagPtr + adj[u][j])).set rTmp (if adj[u][j] ∈ xs then 1 else 0)).set
      rRead (d.regs rRead + 1)
    DelVertInnerInv mem0 st flagPtr u adj xs hu d' := by
  have hoff_succ := csrOffset_succ hu
  have hsub_j : d.regs rRead - csrOffset adj u = j := by omega
  have hpref : (adj[u].take (d.regs rRead + 1 - csrOffset adj u)).filter (· ∉ xs) =
      (adj[u].take j).filter (· ∉ xs) := by
    rw [show d.regs rRead + 1 - csrOffset adj u = j + 1 by omega,
      List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [hmem_xs, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  exact ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
    by wram_simp [hI.rU1_eq], by wram_simp [hI.rEnd_eq], by wram_simp; omega,
    by wram_simp; omega, by wram_simp [hpref, hI.rWrite_eq, hsub_j],
    hI.off_new, hI.off_old, hI.edge_prev,
    by wram_simp [hpref]; exact hsub_j ▸ hI.edge_cur,
    fun p hp1 hp2 => hI.edge_old p (by wram_simp at hp1; omega) hp2, hI.mem_out⟩

/-- One iteration of `deleteVerticesInner`. -/
private theorem deleteVerticesInner_step {mem0 : ℕ → ℕ} {w st flagPtr u : ℕ}
    {adj : List (List ℕ)} {xs : List ℕ} (hadj_lt : ∀ row ∈ adj, ∀ v ∈ row, v < adj.length)
    (hcsr : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hflag : ∀ v < adj.length, mem0 (flagPtr + v) = if v ∈ xs then 1 else 0)
    (hdisj : flagPtr + adj.length ≤ offBase st adj.length ∨
      edgeBase st adj.length + Algorithm.numEdges adj ≤ flagPtr)
    (hfitEdge : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    (hfitFlag : Fits w (flagPtr + adj.length))
    {hu : u < adj.length} {d : Data 14}
    (hI : DelVertInnerInv mem0 st flagPtr u adj xs hu d)
    (hc : (Cond.lt rRead rEnd).Holds d) :
    ∃ z, ExecWithin w deleteVerticesInner d z 10 ∧
      DelVertInnerInv mem0 st flagPtr u adj xs hu z ∧
      csrOffset adj (u + 1) - z.regs rRead < csrOffset adj (u + 1) - d.regs rRead := by
  have hrlt : d.regs rRead < csrOffset adj (u + 1) := by
    simpa only [Cond.holds_lt, hI.rEnd_eq] using hc
  have hoff_succ := csrOffset_succ hu
  have hoff_le := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
  set j := d.regs rRead - csrOffset adj u with hj_def
  have hj_lt : j < adj[u].length := by have := hI.rRead_ge; omega
  have hread_eq : d.regs rRead = csrOffset adj u + j := by have := hI.rRead_ge; omega
  have hmem_e : d.mem (edgeBase st adj.length + d.regs rRead) = adj[u][j] := by
    rw [hI.edge_old _ (le_refl _) (by omega), hread_eq, ← Nat.add_assoc]
    exact hcsr.edge u hu j hj_lt
  have hcur_lt : adj[u][j] < adj.length :=
    hadj_lt _ (List.getElem_mem hu) _ (List.getElem_mem hj_lt)
  have hmem_fl : d.mem (flagPtr + adj[u][j]) = if adj[u][j] ∈ xs then 1 else 0 := by
    rw [hI.mem_out _ (by rcases hdisj with h1 | h2 <;> omega)]; exact hflag _ hcur_lt
  have hwr_le : d.regs rWrite ≤ d.regs rRead := by
    have h1 := csrOffset_deleteVertices_le adj xs (u := u) (by omega)
    have h2 : ((adj[u].take (d.regs rRead - csrOffset adj u)).filter (· ∉ xs)).length ≤
        d.regs rRead - csrOffset adj u :=
      Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    have := hI.rWrite_eq; omega
  have hfER : Fits w (edgeBase st adj.length + d.regs rRead) := hfitEdge.of_le (by omega)
  have hfEW : Fits w (edgeBase st adj.length + d.regs rWrite) := hfitEdge.of_le (by omega)
  have hfFl : Fits w (flagPtr + adj[u][j]) := hfitFlag.of_le (by omega)
  have hfR1 : Fits w (d.regs rRead + 1) := hfitEdge.of_le (by omega)
  have hfW1 : Fits w (d.regs rWrite + 1) := hfitEdge.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold deleteVerticesInner
  wram_exec [hI.rSt_eq, hI.rFlag_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq, hI.rEdge_eq, hI.rU1_eq,
    hI.rEnd_eq, hmem_e, hmem_fl, hfER, hfEW, hfFl, hfR1, hfW1]
  · have hmem_xs : adj[u][j] ∈ xs := by by_contra hnot; simp only [hnot, ↓reduceIte] at *; omega
    exact ⟨delVertInner_skip_inv hI hj_lt hread_eq hmem_xs, by wram_simp; omega⟩
  · have hnot : adj[u][j] ∉ xs := by intro hm; simp only [hm, ↓reduceIte] at *; contradiction
    have hfl0 : (if adj[u][j] ∈ xs then 1 else 0) = 0 := by simp only [hnot, ↓reduceIte]
    exact ⟨by simpa only [hfl0] using delVertInner_write_inv hI hj_lt hread_eq hwr_le hnot,
      by wram_simp; omega⟩

/-- Potential function for `deleteVerticesCSRCode`: `14 * (n - u) + 12 * (m - csrOffset adj u)`. -/
private def delVertPot (adj : List (List ℕ)) (d : Data 14) : ℕ :=
  14 * (adj.length - d.regs rU) + 12 * (Algorithm.numEdges adj - csrOffset adj (d.regs rU))

/-- Helper: re-establish `DelVertOuterInv` after finishing row `u` (both deleted and kept). -/
private theorem delVertOuter_post {mem0 : ℕ → ℕ} {st flagPtr u : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} {hu : u < adj.length} {z : Data 14}
    (hSt : z.regs rSt = st) (hFl : z.regs rFlag = flagPtr) (hOne : z.regs rOne = 1)
    (hN : z.regs rN = adj.length) (hOff : z.regs rOff = offBase st adj.length)
    (hEdge : z.regs rEdge = edgeBase st adj.length)
    (hU : z.regs rU = u + 1)
    (hWr : z.regs rWrite = csrOffset (Algorithm.deleteVertices adj xs) (u + 1))
    (hRd : z.regs rRead = csrOffset adj (u + 1))
    (hOffNew : ∀ v ≤ u,
      z.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteVertices adj xs) v)
    (hOffOld : ∀ v, u < v → v ≤ adj.length →
      z.mem (offBase st adj.length + v) = csrOffset adj v)
    (hPrev : ∀ v (hv : v < u) j
        (hj : j < ((Algorithm.deleteVertices adj xs)[v]'(by
          rw [deleteVertices_length]; omega)).length),
        z.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) v + j) =
          ((Algorithm.deleteVertices adj xs)[v]'(by rw [deleteVertices_length]; omega))[j])
    (hCur : Block.HoldsList
      (edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) u)
      ((Algorithm.deleteVertices adj xs)[u]'(by rw [deleteVertices_length]; exact hu)) z.mem)
    (hOld : ∀ p, csrOffset adj (u + 1) ≤ p → p < Algorithm.numEdges adj →
      z.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p))
    (hOut : ∀ p, p < offBase st adj.length ∨
      edgeBase st adj.length + Algorithm.numEdges adj ≤ p → z.mem p = mem0 p) :
    DelVertOuterInv mem0 st flagPtr adj xs z := by
  refine ⟨hSt, hFl, hOne, hN, hOff, hEdge, by omega, by rw [hU]; exact hWr, by rw [hU]; exact hRd,
    fun v hv => hOffNew v (by omega), fun v hv1 hv2 => hOffOld v (by omega) hv2, ?_,
    fun p hp1 hp2 => hOld p (by rw [← hU]; exact hp1) hp2, hOut⟩
  intro v hv j hj
  by_cases hvu : v < u
  · exact hPrev v hvu j hj
  · have hveq : v = u := by omega
    subst hveq
    exact hCur.get j hj

/-- Helper: re-establishing `DelVertOuterInv` on the `u ∈ xs` branch of `deleteVerticesOuter`. -/
private theorem delVertOuter_skip_branch {mem0 : ℕ → ℕ} {st flagPtr u : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} (hu : u < adj.length) {d : Data 14}
    (hI : DelVertOuterInv mem0 st flagPtr adj xs d) (hu_def : u = d.regs rU) (hu_xs : u ∈ xs) :
    let d' := (((((((((d.set rAddr (offBase st adj.length + u)).write (offBase st adj.length + u)
      (csrOffset (Algorithm.deleteVertices adj xs) u)).set rU1 (u + 1)).set rAddr
      (offBase st adj.length + (u + 1))).set rEnd (csrOffset adj (u + 1))).set rAddr
      (flagPtr + u)).set rCur (if u ∈ xs then 1 else 0)).set rRead (csrOffset adj (u + 1))).set
      rU (u + 1))
    DelVertOuterInv mem0 st flagPtr adj xs d' ∧ d'.regs rU = d.regs rU + 1 := by
  have hoff_succ := csrOffset_succ hu
  have hoff_succ' := csrOffset_succ (adj := Algorithm.deleteVertices adj xs) (u := u)
    (by rw [deleteVertices_length]; exact hu)
  have hrow : (Algorithm.deleteVertices adj xs)[u]'(by rw [deleteVertices_length]; exact hu) =
      [] := by
    rw [deleteVertices_getElem]; simp only [hu_xs, ↓reduceIte]
  have hwr_next : csrOffset (Algorithm.deleteVertices adj xs) (u + 1) =
      csrOffset (Algorithm.deleteVertices adj xs) u := by
    rw [hoff_succ', hrow, List.length_nil, Nat.add_zero]
  refine ⟨delVertOuter_post (mem0 := mem0) (st := st) (flagPtr := flagPtr) (u := u) (hu := hu)
    (by wram_simp [hI.rSt_eq]) (by wram_simp [hI.rFlag_eq]) (by wram_simp [hI.rOne_eq])
    (by wram_simp [hI.rN_eq]) (by wram_simp [hI.rOff_eq]) (by wram_simp [hI.rEdge_eq])
    (by wram_simp) (by wram_simp [hwr_next, hI.rWrite_eq, ← hu_def]) (by wram_simp) ?_ ?_ ?_
    (by rw [hrow]; exact Block.holdsList_nil _ _) ?_ ?_, by wram_simp; exact hu_def.symm ▸ rfl⟩
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; wram_simp [hI.rWrite_eq, ← hu_def]
    · have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
      wram_simp [hne]; exact hI.off_new v (by omega)
  · intro v hv1 hv2
    have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
    wram_simp [hne]; exact hI.off_old v (by omega) hv2
  · intro v hv j hj
    have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) v + j ≠
        offBase st adj.length + u := by dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_prev v (by omega) j hj
  · intro p hp1 hp2
    have hne : edgeBase st adj.length + p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_old p (by rw [← hu_def]; omega) hp2
  · intro p hp
    have hne : p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega
    wram_simp [hne]; exact hI.mem_out p hp

/-- Helper: establishing `DelVertInnerInv` before entering the inner loop for `u ∉ xs`. -/
private theorem delVertInnerInv_init {mem0 : ℕ → ℕ} {st flagPtr u : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} {hu : u < adj.length} {d : Data 14}
    (hI : DelVertOuterInv mem0 st flagPtr adj xs d) (hu_def : u = d.regs rU) :
    let z0 := (((((((d.set rAddr (offBase st adj.length + u)).write (offBase st adj.length + u)
      (csrOffset (Algorithm.deleteVertices adj xs) u)).set rU1 (u + 1)).set rAddr
      (offBase st adj.length + (u + 1))).set rEnd (csrOffset adj (u + 1))).set rAddr
      (flagPtr + u)).set rCur (if u ∈ xs then 1 else 0))
    DelVertInnerInv mem0 st flagPtr u adj xs hu z0 := by
  have hoff_succ := csrOffset_succ hu
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
    by wram_simp, by wram_simp, by wram_simp [hI.rRead_eq, ← hu_def]; exact le_refl _,
    by wram_simp [hI.rRead_eq, ← hu_def]; omega,
    by wram_simp [hI.rWrite_eq, hI.rRead_eq, ← hu_def, List.take_zero, List.filter_nil,
      List.length_nil], ?_, ?_, ?_,
    by wram_simp [hI.rRead_eq, ← hu_def]; exact Block.holdsList_nil _ _, ?_, ?_⟩
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; wram_simp [hI.rWrite_eq, ← hu_def]
    · have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
      wram_simp [hne]; exact hI.off_new v (by omega)
  · intro v hv1 hv2
    have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
    wram_simp [hne]; exact hI.off_old v (by omega) hv2
  · intro v hv j hj
    have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteVertices adj xs) v + j ≠
        offBase st adj.length + u := by dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_prev v (by omega) j hj
  · intro p hp1 hp2
    have hne : edgeBase st adj.length + p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase]; omega
    wram_simp [hI.rRead_eq, ← hu_def] at hp1
    wram_simp [hne]; exact hI.edge_old p (by rw [← hu_def]; exact hp1) hp2
  · intro p hp
    have hne : p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega
    wram_simp [hne]; exact hI.mem_out p hp

/-- Helper: advancing `DelVertOuterInv` from `u` to `u + 1` after the inner loop finishes for a
kept vertex `u ∉ xs`. -/
private theorem delVertOuter_of_inner_done {mem0 : ℕ → ℕ} {st flagPtr u : ℕ}
    {adj : List (List ℕ)} {xs : List ℕ} {hu : u < adj.length} {z1 : Data 14}
    (hIz1 : DelVertInnerInv mem0 st flagPtr u adj xs hu z1) (hu_nxs : u ∉ xs)
    (hread_eq : z1.regs rRead = csrOffset adj (u + 1)) :
    DelVertOuterInv mem0 st flagPtr adj xs (z1.set rU (u + 1)) := by
  have hoff_succ := csrOffset_succ hu
  have hoff_succ' := csrOffset_succ (adj := Algorithm.deleteVertices adj xs) (u := u)
    (by rw [deleteVertices_length]; exact hu)
  have hrow : (Algorithm.deleteVertices adj xs)[u]'(by rw [deleteVertices_length]; exact hu) =
      adj[u].filter (· ∉ xs) := by rw [deleteVertices_getElem]; simp only [hu_nxs, ↓reduceIte]
  have hsub : csrOffset adj (u + 1) - csrOffset adj u = adj[u].length := by omega
  have hwr_next : z1.regs rWrite = csrOffset (Algorithm.deleteVertices adj xs) (u + 1) := by
    rw [hIz1.rWrite_eq, hread_eq, hoff_succ', hrow, hsub, List.take_length]
  exact delVertOuter_post (mem0 := mem0) (st := st) (flagPtr := flagPtr) (u := u) (hu := hu)
    (by wram_simp [hIz1.rSt_eq]) (by wram_simp [hIz1.rFlag_eq]) (by wram_simp [hIz1.rOne_eq])
    (by wram_simp [hIz1.rN_eq]) (by wram_simp [hIz1.rOff_eq]) (by wram_simp [hIz1.rEdge_eq])
    (by wram_simp) (by wram_simp [hwr_next]) (by wram_simp [hread_eq]) hIz1.off_new hIz1.off_old
    hIz1.edge_prev
    (by rw [hrow]; have h := hIz1.edge_cur; rwa [hread_eq, hsub, List.take_length] at h)
    (fun p hp1 hp2 => hIz1.edge_old p (by omega) hp2) hIz1.mem_out

/-- One iteration of `deleteVerticesOuter`, bounded by `12 * adj[u].length + 12` instructions. -/
private theorem deleteVerticesOuter_step {mem0 : ℕ → ℕ} {w st flagPtr : ℕ}
    {adj : List (List ℕ)} {xs : List ℕ} (hadj_lt : ∀ row ∈ adj, ∀ v ∈ row, v < adj.length)
    (hcsr : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hflag : ∀ v < adj.length, mem0 (flagPtr + v) = if v ∈ xs then 1 else 0)
    (hdisj : flagPtr + adj.length ≤ offBase st adj.length ∨
      edgeBase st adj.length + Algorithm.numEdges adj ≤ flagPtr)
    (hfitEdge : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    (hfitFlag : Fits w (flagPtr + adj.length))
    {d : Data 14} (hI : DelVertOuterInv mem0 st flagPtr adj xs d)
    (hc : (Cond.lt rU rN).Holds d) :
    ∃ z, ExecWithin w deleteVerticesOuter d z (12 * (adj[d.regs rU]'(by
          simpa only [Cond.holds_lt, hI.rN_eq] using hc)).length + 12) ∧
      DelVertOuterInv mem0 st flagPtr adj xs z ∧
      z.regs rU = d.regs rU + 1 := by
  have hu : d.regs rU < adj.length := by simpa only [Cond.holds_lt, hI.rN_eq] using hc
  set u := d.regs rU with hu_def
  have hoff_succ := csrOffset_succ hu
  have hfU1 : Fits w (u + 1) := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hne_off : offBase st adj.length + (u + 1) ≠ offBase st adj.length + u := by omega
  have hne_fl : flagPtr + u ≠ offBase st adj.length + u := by
    dsimp only [offBase, edgeBase] at hdisj ⊢; rcases hdisj with h1 | h2 <;> omega
  have hmem_fl : d.mem (flagPtr + u) = if u ∈ xs then 1 else 0 := by
    rw [hI.mem_out _ (by rcases hdisj with h1 | h2 <;> omega)]; exact hflag u hu
  refine WP.exists_execWithin ?_
  unfold deleteVerticesOuter
  wram_exec [hI.rSt_eq, hI.rFlag_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq, hI.rEdge_eq, hu_def.symm,
    hI.rWrite_eq, hI.rRead_eq, hne_off, hI.off_old (u + 1) (by omega) (by omega), hne_fl, hmem_fl,
    hfitEdge.of_le (show offBase st adj.length + u ≤ _ by dsimp only [offBase, edgeBase]; omega),
    hfitEdge.of_le (show offBase st adj.length + (u + 1) ≤ _ by
      dsimp only [offBase, edgeBase]; omega),
    hfU1, hfitFlag.of_le (show flagPtr + u ≤ _ by omega)]
  · exact delVertOuter_skip_branch hu hI hu_def
      (by by_contra hnot; simp only [hnot, ↓reduceIte] at *; omega)
  · have hu_nxs : u ∉ xs := by intro hm; simp only [hm, ↓reduceIte] at *; contradiction
    refine WP.name fun z0 hz0 => ?_
    obtain ⟨z1, hz1Exec, hIz1, hnc1⟩ := ExecWithin.loop_invariant (T := 10)
      (DelVertInnerInv mem0 st flagPtr u adj xs hu)
      (fun d => csrOffset adj (u + 1) - d.regs rRead)
      (fun d hId hcd => deleteVerticesInner_step hadj_lt hcsr hflag hdisj hfitEdge hfitFlag hId hcd)
      (hz0.symm ▸ delVertInnerInv_init (hu := hu) hI hu_def)
    have hz0Read : z0.regs rRead = csrOffset adj u := by
      rw [hz0]; wram_simp [hI.rRead_eq, ← hu_def]
    have hread_eq : z1.regs rRead = csrOffset adj (u + 1) := Nat.le_antisymm hIz1.rRead_le
      (by simpa only [Cond.holds_lt, hIz1.rEnd_eq, not_lt] using hnc1)
    refine WP.of_execWithin
      (hz1Exec.mono (by rw [hz0Read, hoff_succ, Nat.add_sub_cancel_left])) ?_
    wram_exec [hIz1.rU1_eq, hfU1]
    exact ⟨by dsimp only [u]; omega, delVertOuter_of_inner_done hIz1 hu_nxs hread_eq,
      by wram_simp; exact hu_def.symm ▸ rfl⟩

/-- Helper: writing the sentinel `off[n]` after the outer loop establishes `HoldsCSR` and the
outside-CSR frame for `deleteVerticesCSRCode`. -/
private theorem delVertCSR_finish {mem0 : ℕ → ℕ} {st flagPtr : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} {u : Data 14} (hIu : DelVertOuterInv mem0 st flagPtr adj xs u)
    (hu_eq : u.regs rU = adj.length) :
    let m' := Function.update u.mem (offBase st adj.length + adj.length)
      (csrOffset (Algorithm.deleteVertices adj xs) adj.length)
    HoldsCSR m' (offBase st adj.length) (edgeBase st adj.length) (Algorithm.deleteVertices adj xs) ∧
      (∀ p, p < offBase st adj.length ∨ edgeBase st adj.length + Algorithm.numEdges adj ≤ p →
        m' p = mem0 p) := by
  refine ⟨⟨fun v hv => ?_, fun v hv j hj => ?_⟩, fun p hp => ?_⟩
  · rw [deleteVertices_length] at hv
    by_cases hvn : v = adj.length
    · subst hvn; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hIu.off_new v (by omega)
  · have hv_lt : v < adj.length := by rwa [deleteVertices_length] at hv
    rw [Function.update_of_ne (by dsimp only [offBase, edgeBase]; omega)]
    exact hIu.edge_prev v (by omega) j hj
  · rw [Function.update_of_ne (by
      dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega)]
    exact hIu.mem_out p hp

/-- Postcondition of `deleteVerticesCSRCode`: the CSR holds `Algorithm.deleteVertices adj xs`,
memory outside the CSR region is unchanged, and `rSt`/`rFlag` are preserved. -/
structure DeleteVerticesCSRPost (st flagPtr : ℕ) (adj : List (List ℕ)) (xs : List ℕ)
    (mem₀ : ℕ → ℕ) (y : Data 14) : Prop where
  /-- The CSR arrays hold `Algorithm.deleteVertices adj xs`. -/
  holds_csr : HoldsCSR y.mem (offBase st adj.length) (edgeBase st adj.length)
    (Algorithm.deleteVertices adj xs)
  /-- Memory outside `[offBase st n, edgeBase st n + numEdges adj)` is unchanged. -/
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → y.mem p = mem₀ p
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Flag array pointer register `rFlag` is preserved. -/
  regs_rFlag_eq : y.regs rFlag = flagPtr

/-- Specification of `deleteVerticesCSRCode`: compacts the CSR of `adj` in place to
`Algorithm.deleteVertices adj xs` in `14 * n + 12 * m + 15` instructions, given a `0/1` flag
array at `rFlag` disjoint from the CSR region. -/
theorem deleteVerticesCSRCode_spec {w st flagPtr : ℕ} {adj : List (List ℕ)}
    {xs : List ℕ} {s : Data 14}
    (hadj_lt : ∀ row ∈ adj, ∀ v ∈ row, v < adj.length)
    (hN : s.mem (st + hdrN) = adj.length)
    (hOffPtr : s.mem (st + hdrOffPtr) = offBase st adj.length)
    (hEdgePtr : s.mem (st + hdrEdgePtr) = edgeBase st adj.length)
    (hcsr : HoldsCSR s.mem (offBase st adj.length) (edgeBase st adj.length) adj)
    (hflag : ∀ v < adj.length, s.mem (flagPtr + v) = if v ∈ xs then 1 else 0)
    (hdisj : flagPtr + adj.length ≤ offBase st adj.length ∨
      edgeBase st adj.length + Algorithm.numEdges adj ≤ flagPtr)
    (hfitEdge : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    (hfitFlag : Fits w (flagPtr + adj.length))
    (hrSt : s.regs rSt = st) (hrFlag : s.regs rFlag = flagPtr) :
    ∃ y, ExecWithin w deleteVerticesCSRCode s y
        (14 * adj.length + 12 * Algorithm.numEdges adj + 15) ∧
      DeleteVerticesCSRPost st flagPtr adj xs s.mem y := by
  have hf12 : Fits w 12 := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hf11 : Fits w 11 := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hf1 : Fits w 1 := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hf0 : Fits w 0 := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hfa11 : Fits w (st + 11) := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hfa12 : Fits w (st + 12) := hfitEdge.of_le (by dsimp only [edgeBase]; omega)
  have hfON : Fits w (offBase st adj.length + adj.length) :=
    hfitEdge.of_le (by dsimp only [offBase, edgeBase]; omega)
  have hN0 : s.mem st = adj.length := by simpa only [hdrN, Nat.add_zero] using hN
  have hoff0 : s.mem (offBase st adj.length) = 0 := by
    simpa only [Nat.add_zero, csrOffset_zero] using hcsr.off 0 (Nat.zero_le _)
  refine WP.exists_execWithin ?_
  unfold deleteVerticesCSRCode
  wram_exec [hrSt, hrFlag, hN0, hOffPtr, hEdgePtr, hoff0, hf12, hf11, hf1, hf0, hfa11, hfa12]
  refine WP.name fun z hz => ?_
  have hIz : DelVertOuterInv s.mem st flagPtr adj xs z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrFlag], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp [csrOffset_zero], by wram_simp [csrOffset_zero],
      fun _ hv => by wram_simp at hv, fun v _ hv => hcsr.off v hv,
      fun _ hv => by wram_simp at hv, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_potential
    (DelVertOuterInv s.mem st flagPtr adj xs) (delVertPot adj)
    (fun d hI hc => by
      obtain ⟨z', hEx, hIz', hzU⟩ :=
        deleteVerticesOuter_step hadj_lt hcsr hflag hdisj hfitEdge hfitFlag hI hc
      have hu : d.regs rU < adj.length := by simpa only [Cond.holds_lt, hI.rN_eq] using hc
      have hsucc := csrOffset_succ hu
      have hle := csrOffset_le_numEdges (adj := adj) (u := d.regs rU + 1) (by omega)
      exact ⟨z', _, hEx, hIz', by dsimp only [delVertPot]; rw [hzU, hsucc]; omega⟩) hIz
  have hu_eq : u.regs rU = adj.length := Nat.le_antisymm hIu.rU_le
    (by simpa only [Cond.holds_lt, hIu.rN_eq, not_lt] using hnc)
  have hzPot : delVertPot adj z = 14 * adj.length + 12 * Algorithm.numEdges adj := by
    dsimp only [delVertPot]; rw [hz]; wram_simp [csrOffset_zero]
  refine WP.of_execWithin (huExec.mono (by rw [hzPot])) ?_
  wram_exec [hIu.rSt_eq, hIu.rFlag_eq, hIu.rN_eq, hIu.rOff_eq, hIu.rWrite_eq, hu_eq, hfON]
  obtain ⟨hcsr', hframe⟩ := delVertCSR_finish hIu hu_eq
  exact ⟨hcsr', hframe, by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rFlag_eq]⟩

end DeleteVerticesCSR

/-! ## Routine 2: `deleteVerticesCode` -/

namespace DeleteVerticesReg
/-- State header address `st`. -/
abbrev rSt : Fin 17 := ⟨0, by decide⟩
/-- Base address of vertex list `xs`. -/
abbrev rXsPtr : Fin 17 := ⟨1, by decide⟩
/-- Length of `xs`. -/
abbrev rXsLen : Fin 17 := ⟨2, by decide⟩
/-- Allocation frontier `fr` (used as temporary `n`-word flag array `[fr, fr + n)`). -/
abbrev rFr : Fin 17 := ⟨3, by decide⟩
/-- Flag value (`1` then `0`). -/
abbrev rVal : Fin 17 := ⟨4, by decide⟩
end DeleteVerticesReg

section DeleteVertices
open DeleteVerticesReg

/-- Register embedding of `setFlagsCode` (`Fin 7`) into `deleteVerticesCode` (`Fin 17`). -/
@[expose] def fDelVSetFlags : Fin 7 → Fin 17
  | ⟨0, _⟩ => rFr
  | ⟨1, _⟩ => rXsPtr
  | ⟨2, _⟩ => rXsLen
  | ⟨3, _⟩ => rVal
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩

/-- `fDelVSetFlags` is injective. -/
theorem fDelVSetFlags_inj : Function.Injective fDelVSetFlags := by decide +kernel

/-- Embedding of `deleteVerticesCSRCode` (`Fin 14`) into `deleteVerticesCode` (`Fin 17`). -/
@[expose] def fDelVCSR : Fin 14 → Fin 17
  | ⟨0, _⟩ => rSt
  | ⟨1, _⟩ => rFr
  | ⟨j + 2, hj⟩ => ⟨j + 5, by omega⟩

/-- `fDelVCSR` is injective. -/
theorem fDelVCSR_inj : Function.Injective fDelVCSR := by decide +kernel

/-- Updates a held state at `rSt` to `{ S with adj := Algorithm.deleteVertices S.adj xs }` using
`[rFr, rFr + n)` as a temporary flag array and restoring it to `0` afterwards. -/
@[expose] def deleteVerticesCode : Code .standard 17 :=
  ram[
    rVal ← #1;
    ⟪setFlagsCode.rename fDelVSetFlags⟫;
    ⟪deleteVerticesCSRCode.rename fDelVCSR⟫;
    rVal ← #0;
    ⟪setFlagsCode.rename fDelVSetFlags⟫
  ]

/-- `deleteVerticesCode` is `rand`-free. -/
theorem isRandFree_deleteVerticesCode : deleteVerticesCode.IsRandFree := by decide +kernel

/-- Helper: memory preservation after marking `xs` at `[fr, fr + n)`, mutating `[offB, edB)`,
and clearing `xs` back to `0` at `[fr, fr + n)`. -/
private theorem restore_flag_mem {mem0 mem2 mem3 mem5 : ℕ → ℕ} {offB edB stE fr n : ℕ}
    {xs : List ℕ} (hfr_st : stE ≤ fr) (hed_le : edB ≤ stE)
    (hzero : ∀ p, fr ≤ p → mem0 p = 0)
    (hFlag2 : ∀ v < n, mem2 (fr + v) = if v ∈ xs then 1 else 0)
    (hOut2 : ∀ a, a < fr ∨ fr + n ≤ a → mem2 a = mem0 a)
    (hOut3 : ∀ p, p < offB ∨ edB ≤ p → mem3 p = mem2 p)
    (hFlag5 : ∀ v < n, mem5 (fr + v) = if v ∈ xs then 0 else mem3 (fr + v))
    (hOut5 : ∀ a, a < fr ∨ fr + n ≤ a → mem5 a = mem3 a) :
    ∀ p, p < offB ∨ stE ≤ p → mem5 p = mem0 p := by
  intro p hp
  by_cases hp_fr : p < fr
  · have h53 : mem5 p = mem3 p := hOut5 p (Or.inl hp_fr)
    have h32 : mem3 p = mem2 p := hOut3 p (by
      rcases hp with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega))
    exact h53.trans (h32.trans (hOut2 p (Or.inl hp_fr)))
  · by_cases hp_in : p < fr + n
    · have hfr_p : fr + (p - fr) = p := Nat.add_sub_cancel' (by omega)
      have h5 : mem5 p = if p - fr ∈ xs then 0 else mem3 p := by
        have h := hFlag5 (p - fr) (by omega)
        rwa [hfr_p] at h
      have h2 : mem2 p = if p - fr ∈ xs then 1 else 0 := by
        have h := hFlag2 (p - fr) (by omega)
        rwa [hfr_p] at h
      have h32 : mem3 p = mem2 p := hOut3 p (Or.inr (by omega))
      rw [h5, hzero p (by omega)]
      by_cases hmem : p - fr ∈ xs
      · simp only [hmem, ↓reduceIte]
      · simp only [hmem, ↓reduceIte, h32, h2]
    · exact (hOut5 p (Or.inr (by omega))).trans
        ((hOut3 p (Or.inr (by omega))).trans (hOut2 p (Or.inr (by omega))))

/-- Helper: `fDelVSetFlags` never maps into `rSt`. -/
private theorem fDelVSetFlags_ne_st (j : Fin 7) : fDelVSetFlags j ≠ rSt := by
  fin_cases j <;> decide

/-- Helper: `fDelVCSR` never maps into `rXsPtr` or `rXsLen`. -/
private theorem fDelVCSR_ne_xs (r : Fin 17) (hr : r = rXsPtr ∨ r = rXsLen) (j : Fin 14) :
    fDelVCSR j ≠ r := by
  intro hj; rcases hr with rfl | rfl <;>
    (rcases j with ⟨_ | _ | j, hj'⟩ <;> simp only [fDelVCSR, rXsPtr, rXsLen, Fin.ext_iff] at hj <;>
      omega)

/-- Helper: Steps 1–3 of `deleteVerticesCode` (set flags in `[fr, fr + n)` and compact CSR). -/
private theorem deleteVertices_phase1 {w st ℓ capE fr xsPtr : ℕ} {S : Algorithm.GLWState}
    {xs : List ℕ} {s : Data 17} (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hxs : Block.HoldsList xsPtr xs s.mem) (hxs_lt : ∀ x ∈ xs, x < S.adj.length)
    (hxs_below_fr : xsPtr + xs.length ≤ fr) (hfit : Fits w (fr + S.adj.length))
    (hrSt : s.regs rSt = st) (hrXsPtr : s.regs rXsPtr = xsPtr)
    (hrXsLen : s.regs rXsLen = xs.length) (hrFr : s.regs rFr = fr) :
    ∃ d1 d2 d3, ExecWithin w (ram[ rVal ← #1 ] : Code .standard 17) s d1 1 ∧
      ExecWithin w (setFlagsCode.rename fDelVSetFlags) d1 d2 (7 * xs.length + 4) ∧
      ExecWithin w (deleteVerticesCSRCode.rename fDelVCSR) d2 d3
        (14 * S.adj.length + 12 * Algorithm.numEdges S.adj + 15) ∧
      (∀ v < S.adj.length, d2.mem (fr + v) = if v ∈ xs then 1 else 0) ∧
      (∀ a, a < fr ∨ fr + S.adj.length ≤ a → d2.mem a = s.mem a) ∧
      HoldsCSR d3.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
        (Algorithm.deleteVertices S.adj xs) ∧
      (∀ p, p < offBase st S.adj.length ∨
        edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ p → d3.mem p = d2.mem p) ∧
      d3.regs rSt = st ∧ d3.regs rXsPtr = xsPtr ∧ d3.regs rXsLen = xs.length ∧
      d3.regs rFr = fr := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hfitSt : Fits w (stateEnd st S.adj.length capE) := hfit.of_le (by omega)
  have hf1 : Fits w 1 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  let d1 : Data 17 := s.set rVal 1
  have hd1Exec : ExecWithin w (ram[ rVal ← #1 ] : Code .standard 17) s d1 1 :=
    ExecWithin.op (by simp only [Op.eval, Data.put, hf1, ↓reduceIte]; rfl)
  have hd1St : d1.regs rSt = st := by dsimp only [d1]; wram_simp [hrSt]
  have hd1Fr : d1.regs rFr = fr := by dsimp only [d1]; wram_simp [hrFr]
  have hd1Ptr : d1.regs rXsPtr = xsPtr := by dsimp only [d1]; wram_simp [hrXsPtr]
  have hd1Len : d1.regs rXsLen = xs.length := by dsimp only [d1]; wram_simp [hrXsLen]
  have hd1Val : d1.regs rVal = 1 := by dsimp only [d1]; wram_simp
  obtain ⟨d2, hd2Exec, ⟨hFlag2, hOut2, hd2Fr, hd2Ptr, hd2Len, _⟩, hd2Frame⟩ :=
    ExecWithin.rename_post fDelVSetFlags_inj (setFlagsCode_spec (val := 1)
      (s := d1.comap fDelVSetFlags)
      hxs hxs_lt (Or.inl hxs_below_fr) hfit (hfit.of_le (by omega)) hf1
      hd1Fr hd1Ptr hd1Len hd1Val)
  have hd2St : d2.regs rSt = st := (hd2Frame rSt fDelVSetFlags_ne_st).trans hd1St
  have hFlag2' : ∀ v < S.adj.length, d2.mem (fr + v) = if v ∈ xs then 1 else 0 := fun v hv => by
    simpa only [Data.comap_mem, d1, Data.set_mem,
      hS.zero_above (fr + v) (by omega)] using hFlag2 v hv
  have hOut2' : ∀ a, a < fr ∨ fr + S.adj.length ≤ a → d2.mem a = s.mem a := fun a ha => by
    simpa only [Data.comap_mem, d1, Data.set_mem] using hOut2 a ha
  have hpre2 : ∀ a, a < fr → d2.mem a = s.mem a := fun a ha => hOut2' a (Or.inl ha)
  have hCSR2 : HoldsCSR d2.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj :=
    hS.csr.frame (fun u hu => hpre2 _ (by dsimp only [offBase, stateEnd] at hfr_st ⊢; omega))
      (fun p hp => hpre2 _ (by
        have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega))
  obtain ⟨d3, hd3Exec, ⟨hCSR3, hOut3, hd3St, hd3Fr⟩, hd3Frame⟩ :=
    ExecWithin.rename_post fDelVCSR_inj (deleteVerticesCSRCode_spec (s := d2.comap fDelVCSR)
      hwf.adj_lt ((hpre2 _ (by dsimp only [hdrN, stateEnd] at hfr_st ⊢; omega)).trans
        hS.header.n_eq)
      ((hpre2 _ (by dsimp only [hdrOffPtr, stateEnd] at hfr_st ⊢; omega)).trans
        hS.header.off_ptr_eq)
      ((hpre2 _ (by dsimp only [hdrEdgePtr, stateEnd] at hfr_st ⊢; omega)).trans
        hS.header.edge_ptr_eq)
      hCSR2 hFlag2'
      (Or.inr (by have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega))
      (hfitSt.of_le (by have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd]; omega))
      hfit hd2St hd2Fr)
  exact ⟨d1, d2, d3, hd1Exec, hd2Exec, hd3Exec, hFlag2', hOut2', hCSR3, hOut3, hd3St,
    (hd3Frame rXsPtr (fDelVCSR_ne_xs _ (Or.inl rfl))).trans hd2Ptr,
    (hd3Frame rXsLen (fDelVCSR_ne_xs _ (Or.inr rfl))).trans hd2Len, hd3Fr⟩

/-- Postcondition of `deleteVerticesCode`: the state holds `Algorithm.deleteVertices S.adj xs`,
memory outside `[offBase st n, stateEnd st n capE)` is unchanged, and input registers are kept. -/
structure DeleteVerticesPost (st ℓ capE fr xsPtr : ℕ) (S : Algorithm.GLWState) (xs : List ℕ)
    (mem₀ : ℕ → ℕ) (y : Data 17) : Prop where
  /-- Updated memory holds `{ S with adj := Algorithm.deleteVertices S.adj xs }`. -/
  holdsState : HoldsState y.mem st ℓ capE fr { S with adj := Algorithm.deleteVertices S.adj xs }
  /-- Memory outside `[offBase st n, stateEnd st n capE)` is unchanged. -/
  mem_out : ∀ p, p < offBase st S.adj.length ∨ stateEnd st S.adj.length capE ≤ p → y.mem p = mem₀ p
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Vertex list pointer register `rXsPtr` is preserved. -/
  regs_rXsPtr_eq : y.regs rXsPtr = xsPtr
  /-- Vertex list length register `rXsLen` is preserved. -/
  regs_rXsLen_eq : y.regs rXsLen = xs.length
  /-- Frontier register `rFr` is preserved. -/
  regs_rFr_eq : y.regs rFr = fr

/-- Specification of `deleteVerticesCode`: updates a held state at `rSt` to
`{ S with adj := Algorithm.deleteVertices S.adj xs }` in
`14 * n + 12 * m + 14 * xs.length + 25` instructions, preserving `fr` and every cell outside
`[offBase st n, stateEnd st n capE)`. -/
theorem deleteVerticesCode_spec {w st ℓ capE fr xsPtr : ℕ} {S : Algorithm.GLWState}
    {xs : List ℕ} {s : Data 17}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hxs : Block.HoldsList xsPtr xs s.mem) (hxs_lt : ∀ x ∈ xs, x < S.adj.length)
    (hxs_below_fr : xsPtr + xs.length ≤ fr)
    (hxs_disj_csr : xsPtr + xs.length ≤ offBase st S.adj.length ∨
      stateEnd st S.adj.length capE ≤ xsPtr)
    (hfit : Fits w (fr + S.adj.length))
    (hrSt : s.regs rSt = st) (hrXsPtr : s.regs rXsPtr = xsPtr)
    (hrXsLen : s.regs rXsLen = xs.length) (hrFr : s.regs rFr = fr) :
    ∃ y, ExecWithin w deleteVerticesCode s y
        (14 * S.adj.length + 12 * Algorithm.numEdges S.adj + 14 * xs.length + 25) ∧
      DeleteVerticesPost st ℓ capE fr xsPtr S xs s.mem y := by
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hfitSt : Fits w (stateEnd st S.adj.length capE) := hfit.of_le (by omega)
  have hf1 : Fits w 1 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf0 : Fits w 0 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  obtain ⟨d1, d2, d3, hd1Exec, hd2Exec, hd3Exec, hFlag2', hOut2', hCSR3, hOut3', hd3St, hd3Ptr,
    hd3Len, hd3Fr⟩ :=
    deleteVertices_phase1 hwf hS hxs hxs_lt hxs_below_fr hfit hrSt hrXsPtr hrXsLen hrFr
  let d4 : Data 17 := d3.set rVal 0
  have hd4Exec : ExecWithin w (ram[ rVal ← #0 ] : Code .standard 17) d3 d4 1 :=
    ExecWithin.op (by simp only [Op.eval, Data.put, hf0, ↓reduceIte]; rfl)
  have hxs4 : Block.HoldsList xsPtr xs d4.mem := hxs.frame fun a ha1 ha2 =>
    (hOut3' a (by
      have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at hxs_disj_csr ⊢
      rcases hxs_disj_csr with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))).trans (hOut2' a (Or.inl (by omega)))
  have hd4St : d4.regs rSt = st := by dsimp only [d4]; wram_simp [hd3St]
  have hd4Fr : d4.regs rFr = fr := by dsimp only [d4]; wram_simp [hd3Fr]
  have hd4Ptr : d4.regs rXsPtr = xsPtr := by dsimp only [d4]; wram_simp [hd3Ptr]
  have hd4Len : d4.regs rXsLen = xs.length := by dsimp only [d4]; wram_simp [hd3Len]
  have hd4Val : d4.regs rVal = 0 := by dsimp only [d4]; wram_simp
  obtain ⟨d5, hd5Exec, ⟨hFlag5, hOut5, hd5Fr, hd5Ptr, hd5Len, _⟩, hd5Frame⟩ :=
    ExecWithin.rename_post fDelVSetFlags_inj (setFlagsCode_spec (val := 0)
      (s := d4.comap fDelVSetFlags)
      hxs4 hxs_lt (Or.inl hxs_below_fr) hfit (hfit.of_le (by omega)) hf1
      hd4Fr hd4Ptr hd4Len hd4Val)
  have hd5St : d5.regs rSt = st := (hd5Frame rSt fDelVSetFlags_ne_st).trans hd4St
  have hCSR5 : HoldsCSR d5.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
      (Algorithm.deleteVertices S.adj xs) :=
    hCSR3.frame (fun u hu => by
      rw [deleteVertices_length] at hu
      exact hOut5 _ (Or.inl (by dsimp only [offBase, stateEnd] at hfr_st ⊢; omega)))
      (fun p hp => hOut5 _ (Or.inl (by
        have h1 := numEdges_deleteVertices_le S.adj xs; have h2 := hS.edges_le_cap
        dsimp only [edgeBase, stateEnd] at hfr_st ⊢; omega)))
  have hframe5 : ∀ p, p < offBase st S.adj.length ∨ stateEnd st S.adj.length capE ≤ p →
      d5.mem p = s.mem p :=
    restore_flag_mem hfr_st (by have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd]; omega)
      hS.zero_above hFlag2' hOut2' hOut3' hFlag5 hOut5
  exact ⟨d5, (hd1Exec.seq (hd2Exec.seq (hd3Exec.seq (hd4Exec.seq hd5Exec)))).mono (by omega),
    ⟨HoldsState.with_csr hwf hS (deleteVertices_length S.adj xs)
      (Nat.le_trans (numEdges_deleteVertices_le S.adj xs) hS.edges_le_cap) hCSR5 hframe5,
    hframe5, hd5St, hd5Ptr, hd5Len, hd5Fr⟩⟩

end DeleteVertices

end Papers.arxiv_2608_30945.RAM.Ops

end
