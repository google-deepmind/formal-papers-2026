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
# Terminal removal (`Algorithm.GLWState.removeTerminal`) on the word RAM

Implements Operation (i) of Algorithm 4 (`removeTerminalCode`), which removes the `i`-th terminal
`t` from a held `Algorithm.GLWState` in `O(n + m + 1)` instructions without moving the frontier:

1. `eraseTermIdxCode`: removes index `i` from `terminals` and `capPtr`, clears `isTerm[t]`, sets
   `part[t] := t`, and outputs `t`.
2. `eraseFromAliveCode` (from `RAM/Ops/AliveFlags.lean`): removes `t` from `alive` and clears
   `isAlive[t]`.
3. `deleteVertexCSRCode`: compacts the CSR adjacency in-place to `Algorithm.deleteVertex S.adj t`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure helpers for `deleteVertex` and `eraseIdx` -/

/-- Row `u` of `Algorithm.deleteVertex adj t`. -/
theorem deleteVertex_getElem {adj : List (List ℕ)} {t u : ℕ} (hu : u < adj.length) :
    (Algorithm.deleteVertex adj t)[u]'(by rw [deleteVertex_length]; exact hu) =
      if u = t then [] else adj[u].filter (· ≠ t) := by
  unfold Algorithm.deleteVertex
  have hlen : ((adj.map fun row => row.filter (· ≠ t)).set t []).length = adj.length := by
    rw [List.length_set, List.length_map]
  have hget : ((adj.map fun row => row.filter (· ≠ t)).set t [])[u]'(hlen ▸ hu) =
      if t = u then []
      else (adj.map fun row => row.filter (· ≠ t))[u]'(by rw [List.length_map]; exact hu) :=
    List.getElem_set _
  refine hget.trans ?_
  by_cases h : u = t
  · subst h; simp only [↓reduceIte]
  · simp only [Ne.symm h, h, ↓reduceIte, List.getElem_map]

/-- Prefix offsets do not increase under `Algorithm.deleteVertex`. -/
private theorem csrOffset_deleteVertex_le {adj : List (List ℕ)} {t u : ℕ} (hu : u ≤ adj.length) :
    csrOffset (Algorithm.deleteVertex adj t) u ≤ csrOffset adj u := by
  induction u with
  | zero => simp only [csrOffset_zero, le_refl]
  | succ u ih =>
    have hu' : u < adj.length := by omega
    rw [csrOffset_succ hu', csrOffset_succ (by rw [deleteVertex_length]; exact hu'),
      deleteVertex_getElem hu']
    have hih := ih (by omega)
    split_ifs
    · simp only [List.length_nil]; omega
    · have := List.length_filter_le (· ≠ t) adj[u]; omega

/-- Membership in `l.eraseIdx i` for a duplicate-free list `l`. -/
private theorem mem_eraseIdx_iff_of_nodup {l : List ℕ} (hnd : l.Nodup) {i : ℕ}
    (hi : i < l.length) (x : ℕ) : x ∈ l.eraseIdx i ↔ x ∈ l ∧ x ≠ l[i] := by
  induction l generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    cases i with
    | zero =>
      simp only [List.eraseIdx_cons_zero, List.getElem_cons_zero, List.mem_cons]
      constructor
      · intro hx; exact ⟨Or.inr hx, fun h => ha (h ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    | succ i' =>
      have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons, ih hrest hi']
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, fun h => ha (h ▸ List.getElem_mem hi')⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

/-- Updating a single cell of a held list matches `List.set`. -/
theorem holdsList_set {base : ℕ} {l : List ℕ} {mem : ℕ → ℕ} (h : Block.HoldsList base l mem)
    (idx val : ℕ) :
    Block.HoldsList base (l.set idx val) (Function.update mem (base + idx) val) := by
  intro ⟨j, hj⟩
  have hjl : j < l.length := by rw [List.length_set] at hj; exact hj
  simp only [Block.read, Fin.getElem_fin, List.getElem_set]
  by_cases hji : idx = j
  · subst hji
    simp only [↓reduceIte, Function.update_self]
  · rw [ite_eq_right hji, Function.update_of_ne (by omega)]
    exact h.get j hjl

/-! ## Part 1: `deleteVertexCSRCode` -/

namespace DelVertexCSRReg
/-- State header address `st`. -/
abbrev rSt : Fin 13 := ⟨0, by decide⟩
/-- Vertex `t` to delete. -/
abbrev rT : Fin 13 := ⟨1, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 13 := ⟨2, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 13 := ⟨3, by decide⟩
/-- Base address `offBase st n`. -/
abbrev rOff : Fin 13 := ⟨4, by decide⟩
/-- Base address `edgeBase st n`. -/
abbrev rEdge : Fin 13 := ⟨5, by decide⟩
/-- Outer loop vertex index `u`. -/
abbrev rU : Fin 13 := ⟨6, by decide⟩
/-- Read cursor in `edge`. -/
abbrev rRead : Fin 13 := ⟨7, by decide⟩
/-- Write cursor in `edge`. -/
abbrev rWrite : Fin 13 := ⟨8, by decide⟩
/-- Old `off[u + 1]`. -/
abbrev rEnd : Fin 13 := ⟨9, by decide⟩
/-- Scratch address 1. -/
abbrev rAddr : Fin 13 := ⟨10, by decide⟩
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 13 := ⟨11, by decide⟩
/-- Current out-neighbour `w`. -/
abbrev rW : Fin 13 := ⟨12, by decide⟩
end DelVertexCSRReg

section DelVertexCSR
open DelVertexCSRReg

/-- Inner loop body of `deleteVertexCSRCode`: keeps `w` iff `w ≠ rT`. -/
@[expose] def delVertexCSRInnerBody : Code .standard 13 :=
  ram[
    rAddr2 ← rEdge + rRead;
    rW ← *rAddr2;
    rRead ← rRead + rOne;
    if rW = rT then [
      rW ← rW
    ] else [
      rAddr2 ← rEdge + rWrite;
      *rAddr2 ← rW;
      rWrite ← rWrite + rOne
    ]
  ]

/-- Outer loop body of `deleteVertexCSRCode`: skips row `u = rT` and filters all other rows. -/
@[expose] def delVertexCSROuterBody : Code .standard 13 :=
  ram[
    rAddr ← rOff + rU;
    rAddr2 ← rAddr + rOne;
    rEnd ← *rAddr2;
    *rAddr ← rWrite;
    if rU = rT then [
      rRead ← rEnd
    ] else [
      while rRead < rEnd do [ ⟪delVertexCSRInnerBody⟫ ]
    ];
    rU ← rU + rOne
  ]

/-- In-place CSR compaction computing `Algorithm.deleteVertex adj rT` inside `[offBase st n,
edgeBase st n + numEdges adj)`. -/
@[expose] def deleteVertexCSRCode : Code .standard 13 :=
  ram[
    rOne ← #1;
    rAddr ← #0; rAddr ← rSt + rAddr; rN ← *rAddr;
    rAddr ← #11; rAddr ← rSt + rAddr; rOff ← *rAddr;
    rAddr ← #12; rAddr ← rSt + rAddr; rEdge ← *rAddr;
    rU ← #0;
    rRead ← #0;
    rWrite ← #0;
    while rU < rN do [ ⟪delVertexCSROuterBody⟫ ];
    rAddr ← rOff + rN;
    *rAddr ← rWrite
  ]

/-- `deleteVertexCSRCode` is `rand`-free. -/
theorem isRandFree_deleteVertexCSRCode : deleteVertexCSRCode.IsRandFree := by decide +kernel

/-- Outer loop invariant for `deleteVertexCSRCode`. -/
private structure DelVertExOuterInv (mem0 : ℕ → ℕ) (st t : ℕ) (adj : List (List ℕ))
    (d : Data 13) : Prop where
  rSt_eq : d.regs rSt = st
  rT_eq : d.regs rT = t
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  u_le : d.regs rU ≤ adj.length
  rRead_eq : d.regs rRead = csrOffset adj (d.regs rU)
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.deleteVertex adj t) (d.regs rU)
  off_new : ∀ v < d.regs rU,
    d.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteVertex adj t) v
  off_old : ∀ v, d.regs rU < v → v ≤ adj.length →
    d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_new : ∀ v (hv : v < d.regs rU) j
      (hj : j < ((Algorithm.deleteVertex adj t)[v]'(by rw [deleteVertex_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteVertex adj t) v + j) =
        ((Algorithm.deleteVertex adj t)[v]'(by rw [deleteVertex_length]; omega))[j]
  edge_old : ∀ p, csrOffset adj (d.regs rU) ≤ p → p < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p)
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → d.mem p = mem0 p

/-- Inner loop invariant while compacting row `u ≠ t`. -/
private structure DelVertExInnerInv (mem0 : ℕ → ℕ) (st t u : ℕ) (adj : List (List ℕ))
    (hu : u < adj.length) (d : Data 13) : Prop where
  rSt_eq : d.regs rSt = st
  rT_eq : d.regs rT = t
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  rU_eq : d.regs rU = u
  rEnd_eq : d.regs rEnd = csrOffset adj (u + 1)
  rRead_ge : csrOffset adj u ≤ d.regs rRead
  rRead_le : d.regs rRead ≤ csrOffset adj (u + 1)
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.deleteVertex adj t) u +
    ((adj[u].take (d.regs rRead - csrOffset adj u)).filter (· ≠ t)).length
  off_new : ∀ v ≤ u, d.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteVertex adj t) v
  off_old : ∀ v, u < v → v ≤ adj.length → d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_prev : ∀ v (hv : v < u) j
      (hj : j < ((Algorithm.deleteVertex adj t)[v]'(by rw [deleteVertex_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteVertex adj t) v + j) =
        ((Algorithm.deleteVertex adj t)[v]'(by rw [deleteVertex_length]; omega))[j]
  edge_cur : Block.HoldsList (edgeBase st adj.length + csrOffset (Algorithm.deleteVertex adj t) u)
    ((adj[u].take (d.regs rRead - csrOffset adj u)).filter (· ≠ t)) d.mem
  edge_old : ∀ p, d.regs rRead ≤ p → p < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p)
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → d.mem p = mem0 p

/-- Helper: preserving `DelVertExInnerInv` when appending `adj[u][j] ≠ t` to `edge[rWrite]`. -/
private theorem delVertexCSRInner_write_inv {mem0 : ℕ → ℕ} {st t u j : ℕ} {adj : List (List ℕ)}
    {hu : u < adj.length} {d : Data 13} (hI : DelVertExInnerInv mem0 st t u adj hu d)
    (hj_lt : j < adj[u].length) (hread_eq : d.regs rRead = csrOffset adj u + j)
    (hwr_le : d.regs rWrite ≤ d.regs rRead) (hne_t : adj[u][j] ≠ t) :
    let d' := (((((d.set rAddr2 (edgeBase st adj.length + d.regs rRead)).set rW adj[u][j]).set
      rRead (d.regs rRead + 1)).set rAddr2 (edgeBase st adj.length + d.regs rWrite)).write
      (edgeBase st adj.length + d.regs rWrite) adj[u][j]).set rWrite (d.regs rWrite + 1)
    DelVertExInnerInv mem0 st t u adj hu d' := by
  have hoff_succ := csrOffset_succ hu
  have hoff_le := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
  have hsub_j : d.regs rRead - csrOffset adj u = j := by omega
  have hfil : (adj[u].take (d.regs rRead + 1 - csrOffset adj u)).filter (· ≠ t) =
      (adj[u].take j).filter (· ≠ t) ++ [adj[u][j]] := by
    rw [show d.regs rRead + 1 - csrOffset adj u = j + 1 by omega,
      List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [ne_eq, hne_t, not_false_eq_true, decide_true, ↓reduceIte]
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rT_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
    by wram_simp [hI.rU_eq], by wram_simp [hI.rEnd_eq], by wram_simp; have := hI.rRead_ge; omega,
    by wram_simp; omega,
    by wram_simp [hfil, List.length_append, List.length_singleton, hI.rWrite_eq, hsub_j]; omega,
    fun v hv => by
      have hne : offBase st adj.length + v ≠ edgeBase st adj.length + d.regs rWrite := by
        dsimp only [offBase, edgeBase]; omega
      wram_simp [hne]; exact hI.off_new v hv,
    fun v hv1 hv2 => by
      have hne : offBase st adj.length + v ≠ edgeBase st adj.length + d.regs rWrite := by
        dsimp only [offBase, edgeBase]; omega
      wram_simp [hne]; exact hI.off_old v hv1 hv2,
    fun v hv k hk => by
      have hle_u : csrOffset (Algorithm.deleteVertex adj t) (v + 1) ≤
          csrOffset (Algorithm.deleteVertex adj t) u :=
        csrOffset_mono (by omega) (by rw [deleteVertex_length]; omega)
      have hsucc_v := csrOffset_succ (adj := Algorithm.deleteVertex adj t) (u := v)
        (by rw [deleteVertex_length]; omega)
      have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteVertex adj t) v + k ≠
          edgeBase st adj.length + d.regs rWrite := by rw [hI.rWrite_eq]; omega
      wram_simp [hne]; exact hI.edge_prev v hv k hk,
    by
      wram_simp [hfil]
      rw [show edgeBase st adj.length + d.regs rWrite = edgeBase st adj.length +
        csrOffset (Algorithm.deleteVertex adj t) u + ((adj[u].take j).filter (· ≠ t)).length by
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

/-- One iteration of `delVertexCSRInnerBody`. -/
private theorem delVertexCSRInnerBody_step {mem0 : ℕ → ℕ} {w st t u : ℕ} {adj : List (List ℕ)}
    (hu : u < adj.length)
    (hcsr0 : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hfit : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    {d : Data 13} (hI : DelVertExInnerInv mem0 st t u adj hu d)
    (hc : (Cond.lt rRead rEnd).Holds d) :
    ∃ z, ExecWithin w delVertexCSRInnerBody d z 9 ∧
      DelVertExInnerInv mem0 st t u adj hu z ∧
      csrOffset adj (u + 1) - z.regs rRead < csrOffset adj (u + 1) - d.regs rRead := by
  have hlt : d.regs rRead < csrOffset adj (u + 1) := by
    simpa only [Cond.holds_lt, hI.rEnd_eq] using hc
  have hoff_succ := csrOffset_succ hu
  have hoff_le := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
  set j := d.regs rRead - csrOffset adj u with hj
  have hj_lt : j < adj[u].length := by have := hI.rRead_ge; omega
  have hread_eq : d.regs rRead = csrOffset adj u + j := by have := hI.rRead_ge; omega
  have hmem_w : d.mem (edgeBase st adj.length + d.regs rRead) = adj[u][j] := by
    rw [hI.edge_old _ (le_refl _) (by omega), hread_eq, ← Nat.add_assoc]
    exact hcsr0.edge u hu j hj_lt
  have hcsr_le := csrOffset_deleteVertex_le (adj := adj) (t := t) (u := u) (by omega)
  have hwr_le : d.regs rWrite ≤ d.regs rRead := by
    rw [hI.rWrite_eq, ← hj]
    have h1 := List.length_filter_le (· ≠ t) (adj[u].take j)
    have h2 := List.length_take_le j adj[u]; omega
  have hfR : Fits w (edgeBase st adj.length + d.regs rRead) := hfit.of_le (by omega)
  have hfR1 : Fits w (d.regs rRead + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  have hfW : Fits w (edgeBase st adj.length + d.regs rWrite) := hfit.of_le (by omega)
  have hfW1 : Fits w (d.regs rWrite + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  refine WP.exists_execWithin ?_
  unfold delVertexCSRInnerBody
  wram_exec [hI.rSt_eq, hI.rT_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq, hI.rEdge_eq, hI.rU_eq,
    hI.rEnd_eq, hmem_w, hfR, hfR1, hfW, hfW1]
  · have hwt : adj[u][j] = t := by omega
    have hfil : (adj[u].take (d.regs rRead + 1 - csrOffset adj u)).filter (· ≠ t) =
        (adj[u].take j).filter (· ≠ t) := by
      rw [show d.regs rRead + 1 - csrOffset adj u = j + 1 by omega,
        List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_cons,
        List.filter_nil]
      simp only [ne_eq, hwt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
    exact ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rT_eq], by wram_simp [hI.rOne_eq],
      by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
      by wram_simp [hI.rU_eq], by wram_simp [hI.rEnd_eq], by wram_simp; have := hI.rRead_ge; omega,
      by wram_simp; omega, by wram_simp [hfil, hI.rWrite_eq, ← hj], hI.off_new, hI.off_old,
      hI.edge_prev, by wram_simp [hfil, ← hj]; exact hI.edge_cur,
      fun p hp1 hp2 => hI.edge_old p (by wram_simp at hp1; omega) hp2, hI.mem_out⟩,
      by wram_simp; omega⟩
  · exact ⟨delVertexCSRInner_write_inv hI hj_lt hread_eq hwr_le (by omega), by wram_simp; omega⟩

/-- Helper: preserving `DelVertExOuterInv` on the `u = t` branch (emptying row `t`). -/
private theorem delVertexCSROuter_skip_t {mem0 : ℕ → ℕ} {st t u : ℕ} {adj : List (List ℕ)}
    (hu : u < adj.length) {d : Data 13} (hI : DelVertExOuterInv mem0 st t adj d)
    (hu_eq : u = d.regs rU) (hut : u = t) :
    let d' := ((((((d.set rAddr (offBase st adj.length + u)).set rAddr2
      (offBase st adj.length + u + 1)).set rEnd (csrOffset adj (u + 1))).write
      (offBase st adj.length + u) (csrOffset (Algorithm.deleteVertex adj t) (d.regs rU))).set
      rRead (csrOffset adj (u + 1))).set rU (u + 1))
    DelVertExOuterInv mem0 st t adj d' ∧ d'.regs rU = d.regs rU + 1 := by
  have hoff_succ := csrOffset_succ hu
  have hoff'_succ := csrOffset_succ (adj := Algorithm.deleteVertex adj t) (u := u)
    (by rw [deleteVertex_length]; exact hu)
  have hwr_eq : csrOffset (Algorithm.deleteVertex adj t) (u + 1) =
      csrOffset (Algorithm.deleteVertex adj t) u := by
    rw [hoff'_succ, deleteVertex_getElem hu, ite_eq_left hut, List.length_nil, add_zero]
  refine ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rT_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
    by wram_simp; omega, by wram_simp [hu_eq], by wram_simp [hI.rWrite_eq, hwr_eq, ← hu_eq],
    ?_, ?_, ?_, ?_, ?_⟩, by wram_simp; exact hu_eq⟩
  · intro v hv
    wram_simp at hv
    by_cases hvu : v = u
    · subst hvu; wram_simp [← hu_eq]
    · have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
      wram_simp [hne]; exact hI.off_new v (by omega)
  · intro v hv1 hv2
    wram_simp at hv1
    have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
    wram_simp [hne]; exact hI.off_old v (by omega) hv2
  · intro v hv j hj
    wram_simp at hv
    have hvu : v < u := by
      by_contra hge
      have hveq : v = u := by omega
      subst v
      have hnil : (Algorithm.deleteVertex adj t)[u]'(by rw [deleteVertex_length]; exact hu) =
          [] := by rw [deleteVertex_getElem hu, ite_eq_left hut]
      rw [hnil] at hj; exact Nat.not_lt_zero j hj
    have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteVertex adj t) v + j ≠
        offBase st adj.length + u := by dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_new v (by omega) j hj
  · intro p hp1 hp2
    wram_simp at hp1
    have hne : edgeBase st adj.length + p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_old p (by rw [← hu_eq]; omega) hp2
  · intro p hp
    have hne : p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega
    wram_simp [hne]; exact hI.mem_out p hp

/-- Helper: establishing `DelVertExInnerInv` before entering the inner loop for `u ≠ t`. -/
private theorem delVertexCSRInnerInv_init {mem0 : ℕ → ℕ} {st t u : ℕ} {adj : List (List ℕ)}
    {hu : u < adj.length} {d : Data 13} (hI : DelVertExOuterInv mem0 st t adj d)
    (hu_eq : u = d.regs rU) :
    let z1 := (((d.set rAddr (offBase st adj.length + u)).set rAddr2
      (offBase st adj.length + u + 1)).set rEnd (csrOffset adj (u + 1))).write
      (offBase st adj.length + u) (csrOffset (Algorithm.deleteVertex adj t) (d.regs rU))
    DelVertExInnerInv mem0 st t u adj hu z1 := by
  have hoff_succ := csrOffset_succ hu
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rT_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq],
    by wram_simp [hu_eq], by wram_simp, by wram_simp [hI.rRead_eq, ← hu_eq]; exact le_refl _,
    by wram_simp [hI.rRead_eq, ← hu_eq]; omega,
    by wram_simp [hI.rRead_eq, hI.rWrite_eq, ← hu_eq, Nat.sub_self, List.take_zero,
      List.filter_nil, List.length_nil], ?_, ?_, ?_,
    by wram_simp [hI.rRead_eq, ← hu_eq, Nat.sub_self, List.take_zero, List.filter_nil]
       exact Block.holdsList_nil _ _, ?_, ?_⟩
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; wram_simp [← hu_eq]
    · have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
      wram_simp [hne]; exact hI.off_new v (by omega)
  · intro v hv1 hv2
    have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
    wram_simp [hne]; exact hI.off_old v (by omega) hv2
  · intro v hv j hj
    have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteVertex adj t) v + j ≠
        offBase st adj.length + u := by dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_new v (by omega) j hj
  · intro p hp1 hp2
    wram_simp [hI.rRead_eq, ← hu_eq] at hp1
    have hne : edgeBase st adj.length + p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_old p (by rw [← hu_eq]; exact hp1) hp2
  · intro p hp
    have hne : p ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega
    wram_simp [hne]; exact hI.mem_out p hp

/-- One iteration of `delVertexCSROuterBody`, taking `11 * adj[u].length + 10` instructions. -/
private theorem delVertexCSROuterBody_step {mem0 : ℕ → ℕ} {w st t : ℕ} {adj : List (List ℕ)}
    (hcsr0 : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hfit : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    {d : Data 13} (hI : DelVertExOuterInv mem0 st t adj d) (hc : (Cond.lt rU rN).Holds d) :
    ∃ z, ExecWithin w delVertexCSROuterBody d z (11 * (adj[d.regs rU]'(by
          simpa only [Cond.holds_lt, hI.rN_eq] using hc)).length + 10) ∧
      DelVertExOuterInv mem0 st t adj z ∧ z.regs rU = d.regs rU + 1 := by
  have hu : d.regs rU < adj.length := by simpa only [Cond.holds_lt, hI.rN_eq] using hc
  set u := d.regs rU with hu_eq
  have hmem_end : d.mem (offBase st adj.length + u + 1) = csrOffset adj (u + 1) := by
    rw [show offBase st adj.length + u + 1 = offBase st adj.length + (u + 1) by omega]
    exact hI.off_old (u + 1) (by omega) (by omega)
  have hfO1 : Fits w (offBase st adj.length + u + 1) :=
    hfit.of_le (by dsimp only [offBase, edgeBase]; omega)
  have hfU1 : Fits w (u + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  have hoff_succ := csrOffset_succ hu
  have hoff'_succ := csrOffset_succ (adj := Algorithm.deleteVertex adj t) (u := u)
    (by rw [deleteVertex_length]; exact hu)
  refine WP.exists_execWithin ?_
  unfold delVertexCSROuterBody
  wram_exec [hI.rSt_eq, hI.rT_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq, hI.rEdge_eq,
    hu_eq.symm, hI.rRead_eq, hI.rWrite_eq, hmem_end, hfO1, hfU1]
  · exact delVertexCSROuter_skip_t hu hI hu_eq (by omega)
  · have hut : u ≠ t := by omega
    refine WP.name fun z1 hz1 => ?_
    have hIz1 : DelVertExInnerInv mem0 st t u adj hu z1 := by
      rw [hz1]; exact delVertexCSRInnerInv_init (hu := hu) hI hu_eq
    obtain ⟨z2, hz2Exec, hIz2, hnc2⟩ := ExecWithin.loop_invariant (T := 9)
      (DelVertExInnerInv mem0 st t u adj hu) (fun d => csrOffset adj (u + 1) - d.regs rRead)
      (fun d hId hcd => delVertexCSRInnerBody_step hu hcsr0 hfit hId hcd) hIz1
    have hz1Read : z1.regs rRead = csrOffset adj u := by
      rw [hz1]; wram_simp [hI.rRead_eq, ← hu_eq]
    have hread_eq : z2.regs rRead = csrOffset adj (u + 1) := Nat.le_antisymm hIz2.rRead_le
      (by simpa only [Cond.holds_lt, hIz2.rEnd_eq, not_lt] using hnc2)
    refine WP.of_execWithin (hz2Exec.mono (by rw [hz1Read, hoff_succ, Nat.add_sub_cancel_left])) ?_
    wram_exec [hIz2.rSt_eq, hIz2.rT_eq, hIz2.rOne_eq, hIz2.rN_eq, hIz2.rOff_eq, hIz2.rEdge_eq,
      hIz2.rU_eq, hfU1]
    refine ⟨by dsimp only [u]; omega, ⟨by wram_simp [hIz2.rSt_eq], by wram_simp [hIz2.rT_eq],
      by wram_simp [hIz2.rOne_eq], by wram_simp [hIz2.rN_eq], by wram_simp [hIz2.rOff_eq],
      by wram_simp [hIz2.rEdge_eq], by wram_simp; omega, by wram_simp [hread_eq],
      by wram_simp [hIz2.rWrite_eq, hread_eq, hoff_succ, hoff'_succ, deleteVertex_getElem hu, hut,
        Nat.add_sub_cancel_left, List.take_length],
      fun v hv => by wram_simp at hv; exact hIz2.off_new v (by omega),
      fun v hv1 hv2 => by wram_simp at hv1; exact hIz2.off_old v (by omega) hv2,
      fun v hv j hj => by
        wram_simp at hv
        by_cases hvu : v = u
        · subst hvu
          have hcur := hIz2.edge_cur
          rw [hread_eq, hoff_succ, Nat.add_sub_cancel_left, List.take_length] at hcur
          have hrow : (Algorithm.deleteVertex adj t)[u]'(by rw [deleteVertex_length]; exact hu) =
              adj[u].filter (· ≠ t) := by rw [deleteVertex_getElem hu, ite_eq_right hut]
          have hget := hcur.get j (hrow ▸ hj); wram_simp [hrow]; exact hget
        · exact hIz2.edge_prev v (by omega) j hj,
      fun p hp1 hp2 => by wram_simp at hp1; exact hIz2.edge_old p (by omega) hp2, hIz2.mem_out⟩,
      by wram_simp; exact hu_eq⟩

/-- Helper: writing the sentinel `off[n]` after the outer loop establishes `HoldsCSR` and the
outside-CSR frame for `deleteVertexCSRCode`. -/
private theorem delVertexCSR_finish {mem0 : ℕ → ℕ} {st t : ℕ} {adj : List (List ℕ)} {u : Data 13}
    (hIu : DelVertExOuterInv mem0 st t adj u) (hu_eq : u.regs rU = adj.length) :
    let m' := Function.update u.mem (offBase st adj.length + adj.length)
      (csrOffset (Algorithm.deleteVertex adj t) (u.regs rU))
    HoldsCSR m' (offBase st adj.length) (edgeBase st adj.length) (Algorithm.deleteVertex adj t) ∧
      (∀ p, p < offBase st adj.length ∨ edgeBase st adj.length + Algorithm.numEdges adj ≤ p →
        m' p = mem0 p) := by
  refine ⟨⟨fun v hv => ?_, fun v hv j hj => ?_⟩, fun p hp => ?_⟩
  · rw [deleteVertex_length] at hv
    by_cases hvn : v = adj.length
    · subst hvn; rw [Function.update_self, hu_eq]
    · rw [Function.update_of_ne (by omega)]; exact hIu.off_new v (by omega)
  · rw [deleteVertex_length] at hv
    rw [Function.update_of_ne (by dsimp only [offBase, edgeBase]; omega)]
    exact hIu.edge_new v (by omega) j hj
  · rw [Function.update_of_ne (by
      dsimp only [offBase, edgeBase] at hp ⊢; rcases hp with h1 | h2 <;> omega)]
    exact hIu.mem_out p hp

/-- Postcondition of `deleteVertexCSRCode`: the CSR holds `Algorithm.deleteVertex S.adj t`,
memory outside the CSR region is unchanged, and `rSt`/`rT` are preserved. -/
structure DeleteVertexCSRPost (st t : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 13) : Prop where
  /-- The CSR arrays hold `Algorithm.deleteVertex S.adj t`. -/
  holds_csr : HoldsCSR y.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
    (Algorithm.deleteVertex S.adj t)
  /-- Memory outside `[offBase st n, edgeBase st n + numEdges S.adj)` is unchanged. -/
  mem_out : ∀ p, p < offBase st S.adj.length ∨
    edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ p → y.mem p = mem₀ p
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Removed vertex register `rT` is preserved. -/
  regs_rT_eq : y.regs rT = t

/-- Specification of `deleteVertexCSRCode`: compacts CSR in-place to
`Algorithm.deleteVertex adj t` in `12 * n + 11 * m + 17` instructions, touching only
`[offBase st n, edgeBase st n + numEdges adj)`. -/
theorem deleteVertexCSRCode_spec {w st ℓ capE fr t : ℕ} {S : Algorithm.GLWState} {s : Data 13}
    (hS : HoldsState s.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrT : s.regs rT = t) :
    ∃ y, ExecWithin w deleteVertexCSRCode s y
        (12 * S.adj.length + 11 * Algorithm.numEdges S.adj + 17) ∧
      DeleteVertexCSRPost st t S s.mem y := by
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hcapE := hS.edges_le_cap
  have hfitE : Fits w (edgeBase st S.adj.length + Algorithm.numEdges S.adj) :=
    hfit.of_le (by dsimp only [edgeBase, stateEnd] at hfr ⊢; omega)
  have hf12 : Fits w 12 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa0 : Fits w (st + 0) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa11 : Fits w (st + 11) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa12 : Fits w (st + 12) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfON : Fits w (offBase st S.adj.length + S.adj.length) :=
    hfit.of_le (by dsimp only [offBase, stateEnd] at hfr ⊢; omega)
  have hN : s.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq
  refine WP.exists_execWithin ?_
  unfold deleteVertexCSRCode
  wram_exec [hrSt, hrT, hN, hS.header.off_ptr_eq, hS.header.edge_ptr_eq, hf12, hfa0, hfa11, hfa12]
  refine WP.name fun z hz => ?_
  have hIz : DelVertExOuterInv s.mem st t S.adj z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrT], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; exact Nat.zero_le _, by wram_simp [csrOffset_zero],
      by wram_simp [csrOffset_zero], fun _ h => by wram_simp at h,
      fun v _ hv => hS.csr.off v hv, fun _ h => by wram_simp at h, fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  let Φ (d : Data 13) : ℕ :=
    12 * (S.adj.length - d.regs rU) + 11 * (Algorithm.numEdges S.adj - csrOffset S.adj (d.regs rU))
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_potential (DelVertExOuterInv s.mem st t S.adj) Φ
    (fun d hId hcd => by
      obtain ⟨z', hz', hIz', hzU⟩ := delVertexCSROuterBody_step hS.csr hfitE hId hcd
      have hu : d.regs rU < S.adj.length := by simpa only [Cond.holds_lt, hId.rN_eq] using hcd
      have hsucc := csrOffset_succ hu
      have hle := csrOffset_le_numEdges (adj := S.adj) (u := d.regs rU + 1) (by omega)
      exact ⟨z', _, hz', hIz', by dsimp only [Φ]; rw [hzU, hsucc]; omega⟩) hIz
  have hu_eq : u.regs rU = S.adj.length := Nat.le_antisymm hIu.u_le
    (by simpa only [Cond.holds_lt, hIu.rN_eq, not_lt] using hnc)
  have hzPhi : Φ z = 12 * S.adj.length + 11 * Algorithm.numEdges S.adj := by
    dsimp only [Φ]; rw [hz]; wram_simp [csrOffset_zero]
  refine WP.of_execWithin (huExec.mono (by rw [hzPhi])) ?_
  wram_exec [hIu.rSt_eq, hIu.rT_eq, hIu.rN_eq, hIu.rOff_eq, hIu.rWrite_eq, hfON]
  obtain ⟨hcsr', hframe⟩ := delVertexCSR_finish hIu hu_eq
  exact ⟨hcsr', hframe, by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rT_eq]⟩

end DelVertexCSR

/-! ## Part 2: `eraseTermIdxCode` (shift `term` and `capPtr`, clear `isTerm[t]`, set `part[t]`) -/

namespace EraseTermReg
/-- State header address `st`. -/
abbrev rSt : Fin 14 := ⟨0, by decide⟩
/-- Terminal index `i < k`. -/
abbrev rIdx : Fin 14 := ⟨1, by decide⟩
/-- Output: removed terminal `t = S.terminals[i]`. -/
abbrev rT : Fin 14 := ⟨2, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 14 := ⟨3, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 14 := ⟨4, by decide⟩
/-- New terminal count `k - 1`. -/
abbrev rK1 : Fin 14 := ⟨5, by decide⟩
/-- Base address `termBase st n`. -/
abbrev rTPtr : Fin 14 := ⟨6, by decide⟩
/-- Base address `capPtrBase st n`. -/
abbrev rCPtr : Fin 14 := ⟨7, by decide⟩
/-- Shift loop cursor `j`. -/
abbrev rJ : Fin 14 := ⟨8, by decide⟩
/-- `j + 1`. -/
abbrev rJ1 : Fin 14 := ⟨9, by decide⟩
/-- Scratch address 1. -/
abbrev rAddr : Fin 14 := ⟨10, by decide⟩
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 14 := ⟨11, by decide⟩
/-- Scratch loaded value. -/
abbrev rTmp : Fin 14 := ⟨12, by decide⟩
/-- Scratch pointer (`isTermBase` / `partBase`). -/
abbrev rPtr : Fin 14 := ⟨13, by decide⟩
end EraseTermReg

section EraseTerm
open EraseTermReg

/-- Loop body shifting `term[j+1]` and `capPtr[j+1]` down to position `j`. -/
@[expose] def shiftTermCapBody : Code .standard 14 :=
  ram[
    rJ1 ← rJ + rOne;
    rAddr ← rTPtr + rJ1;
    rTmp ← *rAddr;
    rAddr2 ← rTPtr + rJ;
    *rAddr2 ← rTmp;
    rAddr ← rCPtr + rJ1;
    rTmp ← *rAddr;
    rAddr2 ← rCPtr + rJ;
    *rAddr2 ← rTmp;
    rJ ← rJ1
  ]

/-- Removes terminal index `rIdx` from `terminals` and `capPtr`, sets `isTerm[t] := 0`, sets
`part[t] := t`, decrements `hdrK`, and returns `t` in `rT`. -/
@[expose] def eraseTermIdxCode : Code .standard 14 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rAddr ← #5; rAddr ← rSt + rAddr; rK1 ← *rAddr;
    rAddr ← #6; rAddr ← rSt + rAddr; rTPtr ← *rAddr;
    rAddr ← #7; rAddr ← rSt + rAddr; rPtr ← *rAddr;
    rAddr ← #8; rAddr ← rSt + rAddr; rCPtr ← *rAddr;
    rAddr ← rTPtr + rIdx;
    rT ← *rAddr;
    rAddr ← rPtr + rT;
    *rAddr ← rZero;
    rAddr ← #10; rAddr ← rSt + rAddr; rPtr ← *rAddr;
    rAddr ← rPtr + rT;
    *rAddr ← rT;
    rK1 ← rK1 - rOne;
    rAddr ← #5; rAddr ← rSt + rAddr;
    *rAddr ← rK1;
    rJ ← rIdx;
    while rJ < rK1 do [ ⟪shiftTermCapBody⟫ ]
  ]

/-- `eraseTermIdxCode` is `rand`-free. -/
theorem isRandFree_eraseTermIdxCode : eraseTermIdxCode.IsRandFree := by decide +kernel

/-- Loop invariant for shifting `term` and `capPtr` starting from `i` up to `k - 1`. -/
private structure ShiftTermCapInv (mem0 : ℕ → ℕ) (st n k i t : ℕ) (d : Data 14) : Prop where
  rSt_eq : d.regs rSt = st
  rIdx_eq : d.regs rIdx = i
  rT_eq : d.regs rT = t
  rOne_eq : d.regs rOne = 1
  rK1_eq : d.regs rK1 = k - 1
  rTPtr_eq : d.regs rTPtr = termBase st n
  rCPtr_eq : d.regs rCPtr = capPtrBase st n
  j_ge : i ≤ d.regs rJ
  j_le : d.regs rJ ≤ k - 1
  term_lo : ∀ q, q < d.regs rJ →
    d.mem (termBase st n + q) = if q < i then mem0 (termBase st n + q)
      else mem0 (termBase st n + (q + 1))
  term_hi : ∀ q, d.regs rJ < q → q < k → d.mem (termBase st n + q) = mem0 (termBase st n + q)
  cap_lo : ∀ q, q < d.regs rJ →
    d.mem (capPtrBase st n + q) = if q < i then mem0 (capPtrBase st n + q)
      else mem0 (capPtrBase st n + (q + 1))
  cap_hi : ∀ q, d.regs rJ < q → q < k → d.mem (capPtrBase st n + q) = mem0 (capPtrBase st n + q)
  mem_out : ∀ a, (a < termBase st n ∨ termBase st n + k ≤ a) →
    (a < capPtrBase st n ∨ capPtrBase st n + k ≤ a) → d.mem a = mem0 a

/-- Helper: memory update step of `shiftTermCapBody` after shifting `term[j]` and `capPtr[j]`. -/
private theorem shiftTermCap_mem_step {mem0 : ℕ → ℕ} {st n k i t j : ℕ}
    (hk_le : k ≤ n) (hjlt : j < k - 1) {d : Data 14} (hI : ShiftTermCapInv mem0 st n k i t d)
    (hj : j = d.regs rJ) :
    let m' := Function.update (Function.update d.mem (termBase st n + j)
      (mem0 (termBase st n + (j + 1)))) (capPtrBase st n + j) (mem0 (capPtrBase st n + (j + 1)))
    (∀ q < j + 1, m' (termBase st n + q) =
      if q < i then mem0 (termBase st n + q) else mem0 (termBase st n + (q + 1))) ∧
    (∀ q, j + 1 ≤ q → q < k → m' (termBase st n + q) = mem0 (termBase st n + q)) ∧
    (∀ q < j + 1, m' (capPtrBase st n + q) =
      if q < i then mem0 (capPtrBase st n + q) else mem0 (capPtrBase st n + (q + 1))) ∧
    (∀ q, j + 1 ≤ q → q < k → m' (capPtrBase st n + q) = mem0 (capPtrBase st n + q)) ∧
    (∀ a, (a < termBase st n ∨ termBase st n + k ≤ a) →
      (a < capPtrBase st n ∨ capPtrBase st n + k ≤ a) → m' a = mem0 a) := by
  have hjge : i ≤ j := hj ▸ hI.j_ge
  refine ⟨fun q hq => ?_, fun q hq1 hq2 => ?_, fun q hq => ?_, fun q hq1 hq2 => ?_,
    fun a ha1 ha2 => ?_⟩
  · rw [Function.update_of_ne (by dsimp only [termBase, capPtrBase]; omega)]
    by_cases hqj : q = j
    · subst hqj; rw [Function.update_self, ite_eq_right (by omega)]
    · rw [Function.update_of_ne (by omega)]; exact hI.term_lo q (by omega)
  · rw [Function.update_of_ne (by dsimp only [termBase, capPtrBase]; omega),
      Function.update_of_ne (by omega)]
    exact hI.term_hi q (by omega) hq2
  · by_cases hqj : q = j
    · subst hqj; rw [Function.update_self, ite_eq_right (by omega)]
    · rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by dsimp only [termBase, capPtrBase]; omega)]
      exact hI.cap_lo q (by omega)
  · rw [Function.update_of_ne (by omega),
      Function.update_of_ne (by dsimp only [termBase, capPtrBase]; omega)]
    exact hI.cap_hi q (by omega) hq2
  · rw [Function.update_of_ne (by rcases ha2 with h1 | h2 <;> omega),
      Function.update_of_ne (by rcases ha1 with h1 | h2 <;> omega)]
    exact hI.mem_out a ha1 ha2

/-- One iteration of `shiftTermCapBody`. -/
private theorem shiftTermCapBody_step {mem0 : ℕ → ℕ} {w st n k i t : ℕ}
    (hk_le : k ≤ n) (hfit : Fits w (stateEnd st n 0))
    {d : Data 14} (hI : ShiftTermCapInv mem0 st n k i t d) (hc : (Cond.lt rJ rK1).Holds d) :
    ∃ z, ExecWithin w shiftTermCapBody d z 10 ∧
      ShiftTermCapInv mem0 st n k i t z ∧
      (k - 1) - z.regs rJ < (k - 1) - d.regs rJ := by
  have hjlt : d.regs rJ < k - 1 := by simpa only [Cond.holds_lt, hI.rK1_eq] using hc
  set j := d.regs rJ with hj
  have hmem_t : d.mem (termBase st n + (j + 1)) = mem0 (termBase st n + (j + 1)) :=
    hI.term_hi (j + 1) (by omega) (by omega)
  have hmem_c : d.mem (capPtrBase st n + (j + 1)) = mem0 (capPtrBase st n + (j + 1)) :=
    hI.cap_hi (j + 1) (by omega) (by omega)
  have hne_ct : capPtrBase st n + (j + 1) ≠ termBase st n + j := by
    dsimp only [termBase, capPtrBase]; omega
  have hfJ1 : Fits w (j + 1) := hfit.of_le (by dsimp only [stateEnd]; omega)
  have hfT1 : Fits w (termBase st n + (j + 1)) :=
    hfit.of_le (by dsimp only [termBase, stateEnd]; omega)
  have hfT0 : Fits w (termBase st n + j) := hfit.of_le (by dsimp only [termBase, stateEnd]; omega)
  have hfC1 : Fits w (capPtrBase st n + (j + 1)) :=
    hfit.of_le (by dsimp only [capPtrBase, stateEnd]; omega)
  have hfC0 : Fits w (capPtrBase st n + j) :=
    hfit.of_le (by dsimp only [capPtrBase, stateEnd]; omega)
  obtain ⟨h1, h2, h3, h4, _⟩ := shiftTermCap_mem_step hk_le hjlt hI hj
  refine WP.exists_execWithin ?_
  unfold shiftTermCapBody
  wram_exec [hI.rSt_eq, hI.rIdx_eq, hI.rT_eq, hI.rOne_eq, hI.rK1_eq, hI.rTPtr_eq, hI.rCPtr_eq,
    hj.symm, hmem_t, hne_ct, hmem_c, hfJ1, hfT1, hfT0, hfC1, hfC0]
  exact ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rIdx_eq], by wram_simp [hI.rT_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rK1_eq], by wram_simp [hI.rTPtr_eq],
    by wram_simp [hI.rCPtr_eq], by wram_simp; have := hI.j_ge; omega, by wram_simp; omega,
    fun q hq => by wram_simp at hq ⊢; exact h1 q hq,
    fun q hq1 hq2 => by wram_simp at hq1 ⊢; exact h2 q (by omega) hq2,
    fun q hq => by wram_simp at hq ⊢; exact h3 q hq,
    fun q hq1 hq2 => by wram_simp at hq1 ⊢; exact h4 q (by omega) hq2,
    fun a ha1 ha2 => by wram_simp; exact hI.mem_out a ha1 ha2⟩, by wram_simp; omega⟩

/-- Helper: `term` and `isTerm` invariants after `eraseTermIdxCode`. -/
private theorem eraseTermIdx_term_isTerm {mem0 memZ memY : ℕ → ℕ} {st ℓ capE fr i : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hi : i < S.terminals.length)
    (hz_isT : memZ (isTermBase st S.adj.length + S.terminals[i]) = 0)
    (hz_out : ∀ a, a ≠ st + 5 → a ≠ isTermBase st S.adj.length + S.terminals[i] →
      a ≠ partBase st S.adj.length + S.terminals[i] → memZ a = mem0 a)
    (hy_term : ∀ q < S.terminals.length - 1, memY (termBase st S.adj.length + q) =
      if q < i then memZ (termBase st S.adj.length + q)
      else memZ (termBase st S.adj.length + (q + 1)))
    (hy_out : ∀ a,
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      memY a = memZ a) :
    Block.HoldsList (termBase st S.adj.length) (S.terminals.eraseIdx i) memY ∧
      (∀ u < S.adj.length, memY (isTermBase st S.adj.length + u) =
        if u ∈ S.terminals.eraseIdx i then 1 else 0) := by
  have hTLen := hwf.terminals_length_le
  set t := S.terminals[i]
  refine ⟨fun ⟨j, hj⟩ => ?_, fun u hu => ?_⟩
  · have hj1 : j < S.terminals.length - 1 := (List.length_eraseIdx_of_lt hi) ▸ hj
    simp only [Block.read, Fin.getElem_fin]
    rw [hy_term j hj1, List.getElem_eraseIdx]
    by_cases hji : j < i
    · simp only [hji, ↓reduceDIte, ↓reduceIte]
      rw [hz_out _ (by dsimp only [termBase]; omega) (by dsimp only [termBase, isTermBase]; omega)
        (by dsimp only [termBase, partBase]; omega)]
      exact hS.terms.get j (by omega)
    · simp only [hji, ↓reduceDIte, ↓reduceIte]
      rw [hz_out _ (by dsimp only [termBase]; omega) (by dsimp only [termBase, isTermBase]; omega)
        (by dsimp only [termBase, partBase]; omega)]
      exact hS.terms.get (j + 1) (by omega)
  · rw [hy_out _ (Or.inr (by dsimp only [termBase, isTermBase]; omega))
      (Or.inl (by dsimp only [isTermBase, capPtrBase]; omega))]
    by_cases hut : u = t
    · subst hut; rw [hz_isT, ite_eq_right]
      rw [mem_eraseIdx_iff_of_nodup hwf.terminals_nodup hi]; intro h; exact h.right rfl
    · rw [hz_out _ (by dsimp only [isTermBase]; omega) (by omega)
        (by dsimp only [isTermBase, partBase]; omega), hS.is_term u hu]
      have hiff : u ∈ S.terminals.eraseIdx i ↔ u ∈ S.terminals := by
        rw [mem_eraseIdx_iff_of_nodup hwf.terminals_nodup hi]
        exact ⟨fun h => h.left, fun h => ⟨h, hut⟩⟩
      simp only [hiff]

/-- Helper: `capacities` and `part` invariants after `eraseTermIdxCode`. -/
private theorem eraseTermIdx_cap_part {mem0 memZ memY : ℕ → ℕ} {st ℓ capE fr i : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hi : i < S.terminals.length)
    (hz_part : memZ (partBase st S.adj.length + S.terminals[i]) = S.terminals[i])
    (hz_out : ∀ a, a ≠ st + 5 → a ≠ isTermBase st S.adj.length + S.terminals[i] →
      a ≠ partBase st S.adj.length + S.terminals[i] → memZ a = mem0 a)
    (hy_cap : ∀ q < S.terminals.length - 1, memY (capPtrBase st S.adj.length + q) =
      if q < i then memZ (capPtrBase st S.adj.length + q)
      else memZ (capPtrBase st S.adj.length + (q + 1)))
    (hy_out : ∀ a,
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      memY a = memZ a)
    (houtside : ∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → memY p = mem0 p) :
    (∀ j (hj : j < (S.capacities.eraseIdx i).length),
      HoldsNum memY (memY (capPtrBase st S.adj.length + j)) ℓ ((S.capacities.eraseIdx i)[j]'hj) ∧
      NumOutsideState (memY (capPtrBase st S.adj.length + j))
        (encodeNum ℓ ((S.capacities.eraseIdx i)[j]'hj)).length
        st (stateEnd st S.adj.length capE) fr) ∧
    Block.HoldsList (partBase st S.adj.length) (S.part.set S.terminals[i] S.terminals[i]) memY := by
  have hTLen := hwf.terminals_length_le
  set t := S.terminals[i]
  have ht_lt : t < S.adj.length := hwf.terminals_lt _ (List.getElem_mem hi)
  refine ⟨fun j hj => ?_, (holdsList_set hS.part t t).frame fun a ha1 _ => ?_⟩
  · have hj1 : j < S.terminals.length - 1 := by
      have hlen : (S.capacities.eraseIdx i).length = S.terminals.length - 1 := by
        rw [List.length_eraseIdx_of_lt (hwf.capacities_len.symm ▸ hi), hwf.capacities_len]
      exact hlen ▸ hj
    rw [hy_cap j hj1, List.getElem_eraseIdx]
    by_cases hji : j < i
    · simp only [hji, ↓reduceDIte, ↓reduceIte]
      rw [hz_out _ (by dsimp only [capPtrBase]; omega)
        (by dsimp only [capPtrBase, isTermBase]; omega)
        (by dsimp only [capPtrBase, partBase]; omega)]
      obtain ⟨hnum, hout⟩ := hS.cap j (by rw [hwf.capacities_len]; omega)
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩
    · simp only [hji, ↓reduceDIte, ↓reduceIte]
      rw [hz_out _ (by dsimp only [capPtrBase]; omega)
        (by dsimp only [capPtrBase, isTermBase]; omega)
        (by dsimp only [capPtrBase, partBase]; omega)]
      obtain ⟨hnum, hout⟩ := hS.cap (j + 1) (by rw [hwf.capacities_len]; omega)
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩
  · rw [hy_out a (Or.inr (by dsimp only [termBase, partBase] at ha1 ⊢; omega))
      (Or.inr (by dsimp only [capPtrBase, partBase] at ha1 ⊢; omega))]
    by_cases hat : a = partBase st S.adj.length + t
    · subst hat; rw [hz_part, Function.update_self]
    · rw [hz_out a (by dsimp only [partBase] at ha1; omega)
        (by dsimp only [partBase, isTermBase] at ha1 ⊢; omega) hat, Function.update_of_ne hat]

/-- Helper: `HoldsHeader` after `eraseTermIdxCode` decrements `hdrK` and preserves all other header
words. -/
private theorem eraseTermIdx_holdsHeader {mem0 memZ memY : ℕ → ℕ} {st ℓ capE fr i : ℕ}
    {S : Algorithm.GLWState} (hS : HoldsState mem0 st ℓ capE fr S) (hi : i < S.terminals.length)
    (hz_k : memZ (st + 5) = S.terminals.length - 1)
    (hy_out : ∀ a,
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      memY a = memZ a)
    (hhdr : ∀ d < 16, d ≠ 5 → memY (st + d) = mem0 (st + d)) :
    HoldsHeader memY st ℓ capE
      { S with terminals := S.terminals.eraseIdx i, capacities := S.capacities.eraseIdx i,
               part := S.part.set S.terminals[i] S.terminals[i] } where
  n_eq := (hhdr 0 (by decide) (by decide)).trans hS.header.n_eq
  limb_width_eq := (hhdr 1 (by decide) (by decide)).trans hS.header.limb_width_eq
  alive_len_eq := (hhdr 2 (by decide) (by decide)).trans hS.header.alive_len_eq
  alive_ptr_eq := (hhdr 3 (by decide) (by decide)).trans hS.header.alive_ptr_eq
  is_alive_ptr_eq := (hhdr 4 (by decide) (by decide)).trans hS.header.is_alive_ptr_eq
  k_eq := by
    dsimp only [hdrK]
    rw [List.length_eraseIdx_of_lt hi,
      hy_out (st + 5) (Or.inl (by dsimp only [termBase]; omega))
        (Or.inl (by dsimp only [capPtrBase]; omega)), hz_k]
  term_ptr_eq := (hhdr 6 (by decide) (by decide)).trans hS.header.term_ptr_eq
  is_term_ptr_eq := (hhdr 7 (by decide) (by decide)).trans hS.header.is_term_ptr_eq
  cap_ptr_eq := (hhdr 8 (by decide) (by decide)).trans hS.header.cap_ptr_eq
  wt_ptr_eq := (hhdr 9 (by decide) (by decide)).trans hS.header.wt_ptr_eq
  part_ptr_eq := (hhdr 10 (by decide) (by decide)).trans hS.header.part_ptr_eq
  off_ptr_eq := (hhdr 11 (by decide) (by decide)).trans hS.header.off_ptr_eq
  edge_ptr_eq := (hhdr 12 (by decide) (by decide)).trans hS.header.edge_ptr_eq
  seen_ptr_eq := (hhdr 13 (by decide) (by decide)).trans hS.header.seen_ptr_eq
  cap_edges_eq := (hhdr 15 (by decide) (by decide)).trans hS.header.cap_edges_eq

/-- Helper: region-by-region frame equalities after `eraseTermIdxCode`. -/
private theorem eraseTermIdx_frame {mem0 memZ memY : ℕ → ℕ} {st capE i : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hi : i < S.terminals.length)
    (hz_out : ∀ a, a ≠ st + 5 → a ≠ isTermBase st S.adj.length + S.terminals[i] →
      a ≠ partBase st S.adj.length + S.terminals[i] → memZ a = mem0 a)
    (hy_out : ∀ a,
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      memY a = memZ a) :
    let t := S.terminals[i]
    (∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → memY p = mem0 p) ∧
    (∀ d < 16, d ≠ 5 → memY (st + d) = mem0 (st + d)) ∧
    (∀ a, wtPtrBase st S.adj.length ≤ a →
      a < partBase st S.adj.length ∨ offBase st S.adj.length ≤ a → memY a = mem0 a) ∧
    (∀ a, a ≠ st + 5 →
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      a ≠ isTermBase st S.adj.length + t →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      a ≠ partBase st S.adj.length + t → memY a = mem0 a) := by
  have hTLen := hwf.terminals_length_le
  set t := S.terminals[i]
  have ht_lt : t < S.adj.length := hwf.terminals_lt t (List.getElem_mem hi)
  have hframe : ∀ a, a ≠ st + 5 →
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      a ≠ isTermBase st S.adj.length + t →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      a ≠ partBase st S.adj.length + t → memY a = mem0 a := fun a h1 h2 h3 h4 h5 =>
    (hy_out a h2 h4).trans (hz_out a h1 h3 h5)
  refine ⟨fun p hp =>
    hframe p (by dsimp only [stateEnd] at hp; rcases hp with h1 | h2 <;> omega)
      (hp.elim (fun h1 => Or.inl (by dsimp only [termBase]; omega))
        (fun h2 => Or.inr (by dsimp only [termBase, stateEnd] at h2 ⊢; omega)))
      (by dsimp only [isTermBase, stateEnd] at hp ⊢; rcases hp with h1 | h2 <;> omega)
      (hp.elim (fun h1 => Or.inl (by dsimp only [capPtrBase]; omega))
        (fun h2 => Or.inr (by dsimp only [capPtrBase, stateEnd] at h2 ⊢; omega)))
      (by dsimp only [partBase, stateEnd] at hp ⊢; rcases hp with h1 | h2 <;> omega),
    fun d hd h5 => hframe _ (by omega) (Or.inl (by dsimp only [termBase]; omega))
      (by dsimp only [isTermBase]; omega) (Or.inl (by dsimp only [capPtrBase]; omega))
      (by dsimp only [partBase]; omega),
    fun a ha hnotp => hframe a (by dsimp only [wtPtrBase] at ha; omega)
      (Or.inr (by dsimp only [termBase, wtPtrBase] at ha ⊢; omega))
      (by dsimp only [isTermBase, wtPtrBase] at ha ⊢; omega)
      (Or.inr (by dsimp only [capPtrBase, wtPtrBase] at ha ⊢; omega))
      (by dsimp only [partBase, offBase] at hnotp ⊢; rcases hnotp with h1 | h2 <;> omega), hframe⟩

/-- Helper: lift the post-loop state of `eraseTermIdxCode` to `HoldsState`. -/
private theorem eraseTermIdx_holdsState {mem0 memZ memY : ℕ → ℕ} {st ℓ capE fr i : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hi : i < S.terminals.length)
    (hz_k : memZ (st + 5) = S.terminals.length - 1)
    (hz_isT : memZ (isTermBase st S.adj.length + S.terminals[i]) = 0)
    (hz_part : memZ (partBase st S.adj.length + S.terminals[i]) = S.terminals[i])
    (hz_out : ∀ a, a ≠ st + 5 → a ≠ isTermBase st S.adj.length + S.terminals[i] →
      a ≠ partBase st S.adj.length + S.terminals[i] → memZ a = mem0 a)
    (hy_term : ∀ q < S.terminals.length - 1, memY (termBase st S.adj.length + q) =
      if q < i then memZ (termBase st S.adj.length + q)
      else memZ (termBase st S.adj.length + (q + 1)))
    (hy_cap : ∀ q < S.terminals.length - 1, memY (capPtrBase st S.adj.length + q) =
      if q < i then memZ (capPtrBase st S.adj.length + q)
      else memZ (capPtrBase st S.adj.length + (q + 1)))
    (hy_out : ∀ a,
      (a < termBase st S.adj.length ∨ termBase st S.adj.length + S.terminals.length ≤ a) →
      (a < capPtrBase st S.adj.length ∨ capPtrBase st S.adj.length + S.terminals.length ≤ a) →
      memY a = memZ a) :
    HoldsState memY st ℓ capE fr
      { S with terminals := S.terminals.eraseIdx i, capacities := S.capacities.eraseIdx i,
               part := S.part.set S.terminals[i] S.terminals[i] } ∧
      (∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → memY p = mem0 p) := by
  have hAlLen := hwf.alive_length_le; have hTLen := hwf.terminals_length_le
  set t := S.terminals[i]
  have ht_lt : t < S.adj.length := hwf.terminals_lt t (List.getElem_mem hi)
  obtain ⟨houtside, hhdr, hge_wt, hframe⟩ := eraseTermIdx_frame hwf hi hz_out hy_out
  obtain ⟨hTerm, hIsTerm⟩ := eraseTermIdx_term_isTerm hwf hS hi hz_isT hz_out hy_term hy_out
  obtain ⟨hCap, hPart⟩ := eraseTermIdx_cap_part hwf hS hi hz_part hz_out hy_cap hy_out houtside
  refine ⟨⟨hS.one_le_limb_width, hS.edges_le_cap, hS.state_end_le,
    eraseTermIdx_holdsHeader hS hi hz_k hy_out hhdr,
    hS.alive.frame fun a ha1 ha2 => hframe a (by dsimp only [aliveBase] at ha1 ⊢; omega)
      (Or.inl (by dsimp only [aliveBase, termBase] at ha2 ⊢; omega))
      (by dsimp only [aliveBase, isTermBase] at ha2 ⊢; omega)
      (Or.inl (by dsimp only [aliveBase, capPtrBase] at ha2 ⊢; omega))
      (by dsimp only [aliveBase, partBase] at ha2 ⊢; omega),
    fun v hv => by
      dsimp only at hv ⊢
      exact (hframe _ (by dsimp only [isAliveBase]; omega)
        (Or.inl (by dsimp only [isAliveBase, termBase]; omega))
        (by dsimp only [isAliveBase, isTermBase]; omega)
        (Or.inl (by dsimp only [isAliveBase, capPtrBase]; omega))
        (by dsimp only [isAliveBase, partBase]; omega)).trans (hS.is_alive v hv),
    hTerm, hIsTerm, hCap,
    fun v hv => by
      dsimp only at hv ⊢
      have hv_lt : v < S.adj.length := hwf.weights_len ▸ hv
      rw [hge_wt _ (by omega) (Or.inl (by dsimp only [wtPtrBase, partBase]; omega))]
      obtain ⟨hnum, hout⟩ := hS.wt v hv
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩,
    hPart,
    hS.csr.frame
      (fun u _ => hge_wt _ (by dsimp only [wtPtrBase, offBase]; omega) (Or.inr (by omega)))
      (fun p _ => hge_wt _ (by dsimp only [wtPtrBase, edgeBase]; omega)
        (Or.inr (by dsimp only [offBase, edgeBase]; omega))),
    fun v hv => by
      dsimp only at hv ⊢
      rw [hframe _ (by dsimp only [seenBase]; omega)
        (Or.inr (by dsimp only [termBase, seenBase]; omega))
        (by dsimp only [isTermBase, seenBase]; omega)
        (Or.inr (by dsimp only [capPtrBase, seenBase]; omega))
        (by dsimp only [partBase, seenBase]; omega), hhdr 14 (by decide) (by decide)]
      exact hS.seen_le v hv,
    fun p hp => (houtside p (Or.inr (le_trans hS.state_end_le hp))).trans (hS.zero_above p hp)⟩,
      houtside⟩

/-- Postcondition of `eraseTermIdxCode`: `rSt`/`rIdx` are preserved, `rT` holds `t`, memory holds
the state with terminal `i` erased and `part[t] = t`, and memory outside the state is unchanged. -/
structure EraseTermIdxPost (st ℓ capE fr i t : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 14) : Prop where
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Terminal index register `rIdx` is preserved. -/
  regs_rIdx_eq : y.regs rIdx = i
  /-- Output register `rT` holds the removed terminal `t`. -/
  regs_rT_eq : y.regs rT = t
  /-- Updated memory holds the state with terminal `i` erased and `part[t] = t`. -/
  holdsState : HoldsState y.mem st ℓ capE fr
    { S with
      terminals := S.terminals.eraseIdx i
      capacities := S.capacities.eraseIdx i
      part := S.part.set t t }
  /-- Memory outside `[st, stateEnd st n capE)` is unchanged. -/
  mem_out : ∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → y.mem p = mem₀ p

/-- Helper: execute the shift loop and assemble `EraseTermIdxPost` after the setup prefix of
`eraseTermIdxCode`. -/
private theorem eraseTermIdx_loop_finish {w st ℓ capE fr i : ℕ} {S : Algorithm.GLWState}
    {s z : Data 14} (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hi : i < S.terminals.length) (hfitSt : Fits w (stateEnd st S.adj.length 0))
    (hIz : ShiftTermCapInv z.mem st S.adj.length S.terminals.length i S.terminals[i] z)
    (hzJ : z.regs rJ = i) (hzK : z.mem (st + 5) = S.terminals.length - 1)
    (hzIsT : z.mem (isTermBase st S.adj.length + S.terminals[i]) = 0)
    (hzPart : z.mem (partBase st S.adj.length + S.terminals[i]) = S.terminals[i])
    (hzOut : ∀ a, a ≠ st + 5 → a ≠ isTermBase st S.adj.length + S.terminals[i] →
      a ≠ partBase st S.adj.length + S.terminals[i] → z.mem a = s.mem a) :
    ∃ y, ExecWithin w (Code.loop (Cond.lt rJ rK1) shiftTermCapBody) z y
        (12 * (S.terminals.length - 1 - i) + 2) ∧
      EraseTermIdxPost st ℓ capE fr i S.terminals[i] S s.mem y := by
  obtain ⟨y, hyExec, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 10)
    (ShiftTermCapInv z.mem st S.adj.length S.terminals.length i S.terminals[i])
    (fun d => (S.terminals.length - 1) - d.regs rJ)
    (fun d hI hc => shiftTermCapBody_step hwf.terminals_length_le hfitSt hI hc) hIz
  have hj_eq : y.regs rJ = S.terminals.length - 1 := Nat.le_antisymm hIy.j_le
    (by simpa only [Cond.holds_lt, hIy.rK1_eq, not_lt] using hnc)
  obtain ⟨hSy, houtside⟩ := eraseTermIdx_holdsState hwf hS hi hzK hzIsT hzPart hzOut
    (fun q hq => hIy.term_lo q (by omega)) (fun q hq => hIy.cap_lo q (by omega)) hIy.mem_out
  exact ⟨y, hyExec.mono (by rw [hzJ]; omega), ⟨hIy.rSt_eq, hIy.rIdx_eq, hIy.rT_eq, hSy, houtside⟩⟩

/-- Helper: word-width fits for header and array addresses accessed by the setup prefix of
`eraseTermIdxCode`. -/
private theorem eraseTermIdx_fits {w st n k i t : ℕ} (hi : i < k) (hk : k ≤ n) (ht : t < n)
    (hfitSt : Fits w (stateEnd st n 0)) :
    Fits w 10 ∧ Fits w (st + 5) ∧ Fits w (st + 6) ∧ Fits w (st + 7) ∧ Fits w (st + 8) ∧
      Fits w (st + 10) ∧ Fits w (termBase st n + i) ∧ Fits w (isTermBase st n + t) ∧
      Fits w (partBase st n + t) ∧ Fits w (k - 1) :=
  ⟨hfitSt.of_le (by dsimp only [stateEnd]; omega),
   hfitSt.of_le (by dsimp only [stateEnd]; omega),
   hfitSt.of_le (by dsimp only [stateEnd]; omega),
   hfitSt.of_le (by dsimp only [stateEnd]; omega),
   hfitSt.of_le (by dsimp only [stateEnd]; omega),
   hfitSt.of_le (by dsimp only [stateEnd]; omega),
   hfitSt.of_le (by dsimp only [termBase, stateEnd]; omega),
   hfitSt.of_le (by dsimp only [isTermBase, stateEnd]; omega),
   hfitSt.of_le (by dsimp only [partBase, stateEnd]; omega),
   hfitSt.of_le (by dsimp only [stateEnd]; omega)⟩

/-- Specification of `eraseTermIdxCode`: removes terminal `i` from `terminals` and `capPtr`,
clears `isTerm[t]`, sets `part[t] := t`, decrements `hdrK`, and returns `t = S.terminals[i]` in
`rT`, in `12 * S.terminals.length + 28` instructions. -/
theorem eraseTermIdxCode_spec {w st ℓ capE fr i : ℕ} {S : Algorithm.GLWState} {s : Data 14}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hi : i < S.terminals.length) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrIdx : s.regs rIdx = i) :
    let t := S.terminals[i]
    ∃ y, ExecWithin w eraseTermIdxCode s y (12 * S.terminals.length + 28) ∧
      EraseTermIdxPost st ℓ capE fr i t S s.mem y := by
  set t := S.terminals[i]
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hfitSt : Fits w (stateEnd st S.adj.length 0) :=
    hfit.of_le (by dsimp only [stateEnd] at hfr ⊢; omega)
  have ht_lt : t < S.adj.length := hwf.terminals_lt t (List.getElem_mem hi)
  obtain ⟨hf10, hfa5, hfa6, hfa7, hfa8, hfa10, hfTi, hfIsT, hfPt, hfK1⟩ :=
    eraseTermIdx_fits hi hwf.terminals_length_le ht_lt hfitSt
  have hTi : s.mem (termBase st S.adj.length + i) = t := hS.terms.get i hi
  have hne_p_is : st + 10 ≠ isTermBase st S.adj.length + t := by dsimp only [isTermBase]; omega
  refine WP.exists_execWithin ?_
  unfold eraseTermIdxCode
  wram_exec [hrSt, hrIdx, hS.header.k_eq, hS.header.term_ptr_eq, hS.header.is_term_ptr_eq,
    hS.header.cap_ptr_eq,
    hS.header.part_ptr_eq, hTi, hne_p_is, hf10, hfa5, hfa6, hfa7, hfa8, hfa10, hfTi, hfIsT, hfPt,
      hfK1]
  refine WP.name fun z hz => ?_
  have hIz : ShiftTermCapInv z.mem st S.adj.length S.terminals.length i t z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrIdx], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp; exact le_refl _, by wram_simp; omega,
      fun q hq => by wram_simp at hq; rw [ite_eq_left hq], fun _ _ _ => rfl,
      fun q hq => by wram_simp at hq; rw [ite_eq_left hq], fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hne5P : st + 5 ≠ partBase st S.adj.length + t := by dsimp only [partBase]; omega
  have hne5I : st + 5 ≠ isTermBase st S.adj.length + t := by dsimp only [isTermBase]; omega
  have hneIP : isTermBase st S.adj.length + t ≠ partBase st S.adj.length + t := by
    dsimp only [isTermBase, partBase]; omega
  obtain ⟨y, hyExec, hPost⟩ := eraseTermIdx_loop_finish hwf hS hi hfitSt hIz
    (by rw [hz]; wram_simp [hrIdx]) (by rw [hz]; wram_simp [hne5P, hne5I])
    (by rw [hz]; wram_simp [hneIP]) (by rw [hz]; wram_simp; rfl)
    (fun a h1 h2 h3 => by rw [hz]; wram_simp [h1, h2, h3])
  exact WP.of_execWithin hyExec ⟨by omega, hPost⟩

end EraseTerm

/-! ## Part 3: Complete `removeTerminalCode` -/

/-- Helper: unchanged header words plus new `hdrAliveLen` preserve `HoldsHeader`. -/
private theorem holdsHeader_of_eraseFromAlive {mem0 mem1 : ℕ → ℕ} {st ℓ capE v : ℕ}
    {S : Algorithm.GLWState} (hh : HoldsHeader mem0 st ℓ capE S)
    (hALen : mem1 (st + hdrAliveLen) = (S.alive.erase v).length)
    (hhdr : ∀ d < 16, d ≠ 2 → mem1 (st + d) = mem0 (st + d)) :
    HoldsHeader mem1 st ℓ capE { S with alive := S.alive.erase v } :=
  ⟨(hhdr 0 (by decide) (by decide)).trans hh.n_eq,
   (hhdr 1 (by decide) (by decide)).trans hh.limb_width_eq, hALen,
   (hhdr 3 (by decide) (by decide)).trans hh.alive_ptr_eq,
   (hhdr 4 (by decide) (by decide)).trans hh.is_alive_ptr_eq,
   (hhdr 5 (by decide) (by decide)).trans hh.k_eq,
   (hhdr 6 (by decide) (by decide)).trans hh.term_ptr_eq,
   (hhdr 7 (by decide) (by decide)).trans hh.is_term_ptr_eq,
   (hhdr 8 (by decide) (by decide)).trans hh.cap_ptr_eq,
   (hhdr 9 (by decide) (by decide)).trans hh.wt_ptr_eq,
   (hhdr 10 (by decide) (by decide)).trans hh.part_ptr_eq,
   (hhdr 11 (by decide) (by decide)).trans hh.off_ptr_eq,
   (hhdr 12 (by decide) (by decide)).trans hh.edge_ptr_eq,
   (hhdr 13 (by decide) (by decide)).trans hh.seen_ptr_eq,
   (hhdr 15 (by decide) (by decide)).trans hh.cap_edges_eq⟩

/-- Helper: lift `eraseFromAliveCode` postcondition to `HoldsState` for
`{ S with alive := S.alive.erase v }`. -/
theorem holdsState_of_eraseFromAlive {mem0 mem1 : ℕ → ℕ} {st ℓ capE fr v : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hv : v < S.adj.length)
    (hALen : mem1 (st + hdrAliveLen) = (S.alive.erase v).length)
    (hAlive : Block.HoldsList (aliveBase st) (S.alive.erase v) mem1)
    (hIsA : ∀ u < S.adj.length, mem1 (isAliveBase st S.adj.length + u) =
      if u ∈ S.alive.erase v then 1 else 0)
    (hOut : ∀ a, a ≠ st + hdrAliveLen → ¬(aliveBase st ≤ a ∧ a < aliveBase st + S.alive.length) →
      a ≠ isAliveBase st S.adj.length + v → mem1 a = mem0 a) :
    HoldsState mem1 st ℓ capE fr { S with alive := S.alive.erase v } ∧
      ∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → mem1 p = mem0 p := by
  have hAlLen := hwf.alive_length_le
  have houtside : ∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → mem1 p = mem0 p := fun p hp =>
    hOut p (by dsimp only [hdrAliveLen, stateEnd] at hp ⊢; rcases hp with h1 | h2 <;> omega)
      (by dsimp only [aliveBase, stateEnd] at hp ⊢; rcases hp with h1 | h2 <;> omega)
      (by dsimp only [isAliveBase, stateEnd] at hp ⊢; rcases hp with h1 | h2 <;> omega)
  have hhdr : ∀ d < 16, d ≠ 2 → mem1 (st + d) = mem0 (st + d) := fun d hd h2 =>
    hOut _ (by dsimp only [hdrAliveLen]; omega) (by dsimp only [aliveBase]; omega)
      (by dsimp only [isAliveBase]; omega)
  refine ⟨⟨hS.one_le_limb_width, hS.edges_le_cap, hS.state_end_le,
    holdsHeader_of_eraseFromAlive hS.header hALen hhdr,
    hAlive, hIsA,
    hS.terms.frame fun a ha1 _ => hOut a (by dsimp only [hdrAliveLen, termBase] at ha1 ⊢; omega)
      (by dsimp only [aliveBase, termBase] at ha1 ⊢; omega)
      (by dsimp only [isAliveBase, termBase] at ha1 ⊢; omega),
    fun u hu => (hOut _ (by dsimp only [hdrAliveLen, isTermBase]; omega)
      (by dsimp only [aliveBase, isTermBase]; omega)
      (by dsimp only [isAliveBase, isTermBase]; omega)).trans (hS.is_term u hu),
    fun j hj => by
      rw [hOut _ (by dsimp only [hdrAliveLen, capPtrBase]; omega)
        (by dsimp only [aliveBase, capPtrBase]; omega)
        (by dsimp only [isAliveBase, capPtrBase]; omega)]
      obtain ⟨hnum, hout⟩ := hS.cap j hj
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩,
    fun u hu => by
      rw [hOut _ (by dsimp only [hdrAliveLen, wtPtrBase]; omega)
        (by dsimp only [aliveBase, wtPtrBase]; omega)
        (by dsimp only [isAliveBase, wtPtrBase]; omega)]
      obtain ⟨hnum, hout⟩ := hS.wt u hu
      exact ⟨hnum.frame_of_inside hout houtside, hout⟩,
    hS.part.frame fun a ha1 _ => hOut a (by dsimp only [hdrAliveLen, partBase] at ha1 ⊢; omega)
      (by dsimp only [aliveBase, partBase] at ha1 ⊢; omega)
      (by dsimp only [isAliveBase, partBase] at ha1 ⊢; omega),
    hS.csr.frame (fun u hu => hOut _ (by dsimp only [hdrAliveLen, offBase]; omega)
      (by dsimp only [aliveBase, offBase]; omega) (by dsimp only [isAliveBase, offBase]; omega))
      (fun p hp => hOut _ (by dsimp only [hdrAliveLen, edgeBase]; omega)
        (by dsimp only [aliveBase, edgeBase]; omega)
        (by dsimp only [isAliveBase, edgeBase]; omega)),
    fun u hu => by
      rw [hOut _ (by dsimp only [hdrAliveLen, seenBase]; omega)
        (by dsimp only [aliveBase, seenBase]; omega)
        (by dsimp only [isAliveBase, seenBase]; omega), hhdr 14 (by decide) (by decide)]
      exact hS.seen_le u hu,
    fun p hp => (houtside p (Or.inr (le_trans hS.state_end_le hp))).trans (hS.zero_above p hp)⟩,
      houtside⟩

namespace RemoveTermReg
/-- State header address `st`. -/
abbrev rSt : Fin 15 := ⟨0, by decide⟩
/-- Terminal index `i < S.terminals.length`. -/
abbrev rIdx : Fin 15 := ⟨1, by decide⟩
/-- Removed terminal `t = S.terminals[i]`. -/
abbrev rT : Fin 15 := ⟨2, by decide⟩

/-- Bank embedding for `eraseTermIdxCode` (`Fin 14 → Fin 15`): identity on `0..13`. -/
@[expose] def fEraseTerm (j : Fin 14) : Fin 15 := ⟨j.1, by omega⟩

/-- Bank embedding for `eraseFromAliveCode` (`Fin 12 → Fin 15`): `0 ↦ 0 (rSt)`, `1 ↦ 2 (rT)`,
`j ≥ 2 ↦ j + 1`. -/
@[expose] def fEraseAlive (j : Fin 12) : Fin 15 :=
  if j.1 = 0 then ⟨0, by decide⟩
  else if j.1 = 1 then ⟨2, by decide⟩
  else ⟨j.1 + 1, by omega⟩

/-- Bank embedding for `deleteVertexCSRCode` (`Fin 13 → Fin 15`): `0 ↦ 0 (rSt)`, `1 ↦ 2 (rT)`,
`j ≥ 2 ↦ j + 1`. -/
@[expose] def fDelVertCSR (j : Fin 13) : Fin 15 :=
  if j.1 = 0 then ⟨0, by decide⟩
  else if j.1 = 1 then ⟨2, by decide⟩
  else ⟨j.1 + 1, by omega⟩

theorem fEraseTerm_inj : Function.Injective fEraseTerm := by
  intro a b h; exact Fin.ext (by simpa only [fEraseTerm, Fin.mk.injEq] using h)

theorem fEraseAlive_inj : Function.Injective fEraseAlive := by
  intro a b h
  unfold fEraseAlive at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem fDelVertCSR_inj : Function.Injective fDelVertCSR := by
  intro a b h
  unfold fDelVertCSR at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

end RemoveTermReg

section RemoveTerm
open RemoveTermReg

/-- Updates a held state at `rSt` in-place to `S.removeTerminal rIdx` in `O(n + m + 1)`
instructions without advancing the frontier. Preserves `rSt`, `rIdx`, and all memory outside
`[st, stateEnd st n capE)`. -/
@[expose] def removeTerminalCode : Code .standard 15 :=
  ram[
    ⟪eraseTermIdxCode.rename fEraseTerm⟫;
    ⟪eraseFromAliveCode.rename fEraseAlive⟫;
    ⟪deleteVertexCSRCode.rename fDelVertCSR⟫
  ]

/-- `removeTerminalCode` is `rand`-free. -/
theorem isRandFree_removeTerminalCode : removeTerminalCode.IsRandFree := by decide +kernel

/-- Helper: intermediate states of `removeTerminalCode` remain `StateWellFormed`. -/
private theorem removeTerminal_wf {S : Algorithm.GLWState} (hwf : StateWellFormed S) {i : ℕ}
    (hi : i < S.terminals.length) :
    let t := S.terminals[i]
    let S1 : Algorithm.GLWState :=
      { S with terminals := S.terminals.eraseIdx i, capacities := S.capacities.eraseIdx i,
               part := S.part.set t t }
    StateWellFormed S1 ∧ StateWellFormed { S1 with alive := S1.alive.erase t } := by
  dsimp only
  have h1 : StateWellFormed
      { S with
        terminals := S.terminals.eraseIdx i
        capacities := S.capacities.eraseIdx i
        part := S.part.set S.terminals[i] S.terminals[i] } :=
    ⟨hwf.alive_nodup, hwf.alive_lt, hwf.terminals_nodup.eraseIdx i,
     fun x hx => hwf.terminals_lt x
       ((mem_eraseIdx_iff_of_nodup hwf.terminals_nodup hi x).mp hx).left,
     by simp only [List.length_eraseIdx_of_lt hi,
       List.length_eraseIdx_of_lt (hwf.capacities_len.symm ▸ hi), hwf.capacities_len],
     hwf.weights_len, by simp only [List.length_set, hwf.part_len], hwf.adj_lt⟩
  exact ⟨h1, ⟨hwf.alive_nodup.erase _, fun x hx => hwf.alive_lt x (List.mem_of_mem_erase hx),
    h1.terminals_nodup, h1.terminals_lt, h1.capacities_len, h1.weights_len, h1.part_len,
    h1.adj_lt⟩⟩

/-- Postcondition of `removeTerminalCode`: updated memory holds `S.removeTerminal i`, memory
outside `[st, stateEnd st n capE)` is unchanged, and `rSt`/`rIdx` are preserved. -/
structure RemoveTerminalPost (st ℓ capE fr i : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 15) : Prop where
  /-- Updated memory holds `S.removeTerminal i`. -/
  holdsState : HoldsState y.mem st ℓ capE fr (S.removeTerminal i)
  /-- Memory outside `[st, stateEnd st n capE)` is unchanged. -/
  mem_out : ∀ p, p < st ∨ stateEnd st S.adj.length capE ≤ p → y.mem p = mem₀ p
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Terminal index register `rIdx` is preserved. -/
  regs_rIdx_eq : y.regs rIdx = i

/-- Specification of `removeTerminalCode`: updates a held state in-place to `S.removeTerminal i`
in `34 * n + 11 * m + 65` instructions, preserving `rSt`, `rIdx`, the frontier `fr`, and all
memory outside `[st, stateEnd st n capE)`. -/
theorem removeTerminalCode_spec {w st ℓ capE fr i : ℕ} {S : Algorithm.GLWState} {s : Data 15}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hi : i < S.terminals.length) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrIdx : s.regs rIdx = i) :
    ∃ y, ExecWithin w removeTerminalCode s y
        (34 * S.adj.length + 11 * Algorithm.numEdges S.adj + 65) ∧
      RemoveTerminalPost st ℓ capE fr i S s.mem y := by
  have hAlLen := hwf.alive_length_le
  have hTLen := hwf.terminals_length_le
  set t := S.terminals[i]
  have ht_lt : t < S.adj.length := hwf.terminals_lt t (List.getElem_mem hi)
  have ht_getD : S.terminals.getD i 0 = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨hwf1, hwf2⟩ := removeTerminal_wf hwf hi
  obtain ⟨d1, hd1Exec, ⟨hd1St, hd1Idx, hd1T, hS1, hOut1⟩, _⟩ :=
    ExecWithin.rename_post fEraseTerm_inj (eraseTermIdxCode_spec hwf hS hi hfit hrSt hrIdx)
  obtain ⟨d2, hd2Exec, ⟨hALen2, hAlive2, hIsA2, hOut2, hd2St, hd2T⟩, hd2Frame⟩ :=
    ExecWithin.rename_post fEraseAlive_inj
      (eraseFromAliveCode_spec hwf1 hS1 ht_lt hfit hd1St hd1T)
  have hd2Idx : d2.regs rIdx = i :=
    (hd2Frame rIdx fun j hj => by
      unfold fEraseAlive at hj; split_ifs at hj <;> simp only [Fin.ext_iff] at hj <;> omega).trans
      hd1Idx
  obtain ⟨hS2, hOut2'⟩ := holdsState_of_eraseFromAlive hwf1 hS1 ht_lt hALen2 hAlive2 hIsA2 hOut2
  obtain ⟨d3, hd3Exec, ⟨hCSR3, hOut3, hd3St, _⟩, hd3Frame⟩ :=
    ExecWithin.rename_post fDelVertCSR_inj (deleteVertexCSRCode_spec hS2 hfit hd2St hd2T)
  have hd3Idx : d3.regs rIdx = i :=
    (hd3Frame rIdx fun j hj => by
      unfold fDelVertCSR at hj; split_ifs at hj <;> simp only [Fin.ext_iff] at hj <;> omega).trans
      hd2Idx
  have hframe3 : ∀ p, p < offBase st S.adj.length ∨ stateEnd st S.adj.length capE ≤ p →
      d3.mem p = d2.mem p := fun p hp =>
    hOut3 p (hp.imp id fun h2 => by
      have := hS.edges_le_cap; dsimp only [edgeBase, stateEnd] at h2 ⊢; omega)
  have hS3 : HoldsState d3.mem st ℓ capE fr (S.removeTerminal i) := by
    have hrem : S.removeTerminal i = {
        adj := Algorithm.deleteVertex S.adj t, alive := S.alive.erase t,
        terminals := S.terminals.eraseIdx i, capacities := S.capacities.eraseIdx i,
        weights := S.weights, part := S.part.set t t } := by
      unfold Algorithm.GLWState.removeTerminal; rw [ht_getD]
    rw [hrem]
    exact HoldsState.with_csr hwf2 hS2 (deleteVertex_length S.adj t)
      (Nat.le_trans (numEdges_deleteVertex_le S.adj t) hS.edges_le_cap) hCSR3 hframe3
  exact ⟨d3, (hd1Exec.seq (hd2Exec.seq hd3Exec)).mono (by dsimp only; omega), ⟨hS3,
    fun p hp => (hframe3 p (hp.imp (fun h1 => by dsimp only [offBase]; omega) id)).trans
      ((hOut2' p hp).trans (hOut1 p hp)), hd3St, hd3Idx⟩⟩

end RemoveTerm

end Papers.arxiv_2608_30945.RAM.Ops

end
