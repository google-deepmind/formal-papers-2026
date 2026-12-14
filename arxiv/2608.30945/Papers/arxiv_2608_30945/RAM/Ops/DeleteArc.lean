/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Ops.AliveFlags

import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# In-place arc deletion (`Algorithm.deleteArc`) on the word RAM

Implements `deleteArcCode`, which updates a held `Algorithm.GLWState` in-place to
`{ S with adj := Algorithm.deleteArc S.adj a b }` in `O(n + m + 1)` instructions by compacting
the CSR offset and edge arrays without moving the frontier or modifying any cell outside
`[offBase st n, stateEnd st n capE)`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

namespace DeleteArcReg
/-- State header address `st`. -/
abbrev rSt : Fin 14 := ⟨0, by decide⟩
/-- Arc tail vertex `a`. -/
abbrev rA : Fin 14 := ⟨1, by decide⟩
/-- Arc head vertex `b`. -/
abbrev rB : Fin 14 := ⟨2, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 14 := ⟨3, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 14 := ⟨4, by decide⟩
/-- Base address `offBase st n`. -/
abbrev rOff : Fin 14 := ⟨5, by decide⟩
/-- Base address `edgeBase st n`. -/
abbrev rEdge : Fin 14 := ⟨6, by decide⟩
/-- Outer loop vertex index `u`. -/
abbrev rU : Fin 14 := ⟨7, by decide⟩
/-- Read cursor in `edge`. -/
abbrev rRead : Fin 14 := ⟨8, by decide⟩
/-- Write cursor in `edge`. -/
abbrev rWrite : Fin 14 := ⟨9, by decide⟩
/-- Old `off[u + 1]`. -/
abbrev rEnd : Fin 14 := ⟨10, by decide⟩
/-- Scratch address 1. -/
abbrev rAddr : Fin 14 := ⟨11, by decide⟩
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 14 := ⟨12, by decide⟩
/-- Current out-neighbour `w`. -/
abbrev rW : Fin 14 := ⟨13, by decide⟩
end DeleteArcReg

section DeleteArc
open DeleteArcReg

/-- Row length of `Algorithm.deleteArc adj a b`. -/
private theorem deleteArc_length (adj : List (List ℕ)) (a b : ℕ) :
    (Algorithm.deleteArc adj a b).length = adj.length :=
  List.length_modify _ _ _

/-- Entry `u` of `Algorithm.deleteArc adj a b`. -/
private theorem deleteArc_getElem {adj : List (List ℕ)} {a b u : ℕ} (hu : u < adj.length) :
    (Algorithm.deleteArc adj a b)[u]'(by rw [deleteArc_length]; exact hu) =
      if u = a then adj[u].filter (· ≠ b) else adj[u] := by
  unfold Algorithm.deleteArc
  rw [List.getElem_modify]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Prefix offsets do not increase under `Algorithm.deleteArc`. -/
private theorem csrOffset_deleteArc_le {adj : List (List ℕ)} {a b u : ℕ} (hu : u ≤ adj.length) :
    csrOffset (Algorithm.deleteArc adj a b) u ≤ csrOffset adj u := by
  induction u with
  | zero => simp only [csrOffset_zero, le_refl]
  | succ u ih =>
    have hu' : u < adj.length := by omega
    rw [csrOffset_succ hu', csrOffset_succ (by rw [deleteArc_length]; exact hu'),
      deleteArc_getElem hu']
    have hih := ih (by omega)
    split_ifs
    · have := List.length_filter_le (· ≠ b) adj[u]; omega
    · omega

/-- Inner loop body of `deleteArcCode`: keeps edge `(u, w)` unless `u = a ∧ w = b`. -/
@[expose] def deleteArcInnerBody : Code .standard 14 :=
  ram[
    rAddr2 ← rEdge + rRead;
    rW ← *rAddr2;
    rRead ← rRead + rOne;
    if rU = rA then [
      if rW = rB then [
        rW ← rW
      ] else [
        rAddr2 ← rEdge + rWrite;
        *rAddr2 ← rW;
        rWrite ← rWrite + rOne
      ]
    ] else [
      rAddr2 ← rEdge + rWrite;
      *rAddr2 ← rW;
      rWrite ← rWrite + rOne
    ]
  ]

/-- Outer loop body of `deleteArcCode`: compacts row `u` in-place. -/
@[expose] def deleteArcOuterBody : Code .standard 14 :=
  ram[
    rAddr ← rOff + rU;
    rAddr2 ← rAddr + rOne;
    rEnd ← *rAddr2;
    *rAddr ← rWrite;
    while rRead < rEnd do [ ⟪deleteArcInnerBody⟫ ];
    rU ← rU + rOne
  ]

/-- Updates a held state at `rSt` in-place to `{ S with adj := Algorithm.deleteArc S.adj rA rB }`.
Preserves `rSt`, `rA`, `rB`, and all memory outside `[offBase st n, stateEnd st n capE)`. -/
@[expose] def deleteArcCode : Code .standard 14 :=
  ram[
    rOne ← #1;
    rAddr ← #0; rAddr ← rSt + rAddr; rN ← *rAddr;
    rAddr ← #11; rAddr ← rSt + rAddr; rOff ← *rAddr;
    rAddr ← #12; rAddr ← rSt + rAddr; rEdge ← *rAddr;
    rU ← #0;
    rRead ← #0;
    rWrite ← #0;
    while rU < rN do [ ⟪deleteArcOuterBody⟫ ];
    rAddr ← rOff + rN;
    *rAddr ← rWrite
  ]

/-- `deleteArcCode` is `rand`-free. -/
theorem isRandFree_deleteArcCode : deleteArcCode.IsRandFree := by decide +kernel

/-- Filtered prefix of row `u` under `deleteArc` for the first `k` entries. -/
private def delArcRowPref (a b u : ℕ) (row : List ℕ) (k : ℕ) : List ℕ :=
  if u = a then (row.take k).filter (· ≠ b) else row.take k

/-- Outer loop invariant for `deleteArcCode`. -/
private structure DelArcOuterInv (mem0 : ℕ → ℕ) (st a b : ℕ) (adj : List (List ℕ))
    (d : Data 14) : Prop where
  rSt_eq : d.regs rSt = st
  rA_eq : d.regs rA = a
  rB_eq : d.regs rB = b
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  u_le : d.regs rU ≤ adj.length
  rRead_eq : d.regs rRead = csrOffset adj (d.regs rU)
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.deleteArc adj a b) (d.regs rU)
  off_new : ∀ v < d.regs rU,
    d.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteArc adj a b) v
  off_old : ∀ v, d.regs rU < v → v ≤ adj.length →
    d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_new : ∀ v (hv : v < d.regs rU) j
      (hj : j < ((Algorithm.deleteArc adj a b)[v]'(by rw [deleteArc_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteArc adj a b) v + j) =
        ((Algorithm.deleteArc adj a b)[v]'(by rw [deleteArc_length]; omega))[j]
  edge_old : ∀ p, csrOffset adj (d.regs rU) ≤ p → p < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p)
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → d.mem p = mem0 p

/-- Inner loop invariant while compacting row `u`. -/
private structure DelArcInnerInv (mem0 : ℕ → ℕ) (st a b u : ℕ) (adj : List (List ℕ))
    (hu : u < adj.length) (d : Data 14) : Prop where
  rSt_eq : d.regs rSt = st
  rA_eq : d.regs rA = a
  rB_eq : d.regs rB = b
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  rU_eq : d.regs rU = u
  rEnd_eq : d.regs rEnd = csrOffset adj (u + 1)
  rRead_ge : csrOffset adj u ≤ d.regs rRead
  rRead_le : d.regs rRead ≤ csrOffset adj (u + 1)
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.deleteArc adj a b) u +
    (delArcRowPref a b u adj[u] (d.regs rRead - csrOffset adj u)).length
  off_new : ∀ v ≤ u, d.mem (offBase st adj.length + v) = csrOffset (Algorithm.deleteArc adj a b) v
  off_old : ∀ v, u < v → v ≤ adj.length → d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_prev : ∀ v (hv : v < u) j
      (hj : j < ((Algorithm.deleteArc adj a b)[v]'(by rw [deleteArc_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.deleteArc adj a b) v + j) =
        ((Algorithm.deleteArc adj a b)[v]'(by rw [deleteArc_length]; omega))[j]
  edge_cur : Block.HoldsList (edgeBase st adj.length + csrOffset (Algorithm.deleteArc adj a b) u)
    (delArcRowPref a b u adj[u] (d.regs rRead - csrOffset adj u)) d.mem
  edge_old : ∀ p, d.regs rRead ≤ p → p < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + p) = mem0 (edgeBase st adj.length + p)
  mem_out : ∀ p, p < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ p → d.mem p = mem0 p

/-- Helper: length of `delArcRowPref` is at most `k`. -/
private theorem length_delArcRowPref_le (a b u : ℕ) (row : List ℕ) (k : ℕ) :
    (delArcRowPref a b u row k).length ≤ k := by
  unfold delArcRowPref
  split_ifs
  · exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  · exact List.length_take_le _ _

/-- Helper: extending `delArcRowPref` when keeping `row[j]`. -/
private theorem delArcRowPref_succ_keep {a b u j : ℕ} {row : List ℕ} (hj : j < row.length)
    (hkeep : ¬(u = a ∧ row[j] = b)) :
    delArcRowPref a b u row (j + 1) = delArcRowPref a b u row j ++ [row[j]] := by
  unfold delArcRowPref
  rw [List.take_succ_eq_append_getElem hj]
  by_cases hua : u = a
  · have hne : row[j] ≠ b := fun h => hkeep ⟨hua, h⟩
    rw [ite_eq_left hua, ite_eq_left hua, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
  · simp only [hua, ↓reduceIte]

/-- Helper: preserving `DelArcInnerInv` when appending `adj[u][j]` to `edge[rWrite]`. -/
private theorem delArcInner_write_inv {mem0 : ℕ → ℕ} {st a b u j : ℕ} {adj : List (List ℕ)}
    {hu : u < adj.length} {d : Data 14} (hI : DelArcInnerInv mem0 st a b u adj hu d)
    (hj_lt : j < adj[u].length) (hread_eq : d.regs rRead = csrOffset adj u + j)
    (hwr_le : d.regs rWrite ≤ d.regs rRead) (hkeep : ¬(u = a ∧ adj[u][j] = b)) :
    let d' := (((((d.set rAddr2 (edgeBase st adj.length + d.regs rRead)).set rW adj[u][j]).set
      rRead (d.regs rRead + 1)).set rAddr2 (edgeBase st adj.length + d.regs rWrite)).write
      (edgeBase st adj.length + d.regs rWrite) adj[u][j]).set rWrite (d.regs rWrite + 1)
    DelArcInnerInv mem0 st a b u adj hu d' := by
  have hoff_succ := csrOffset_succ hu
  have hoff_le := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
  have hsub_j : d.regs rRead - csrOffset adj u = j := by omega
  have hpref : delArcRowPref a b u adj[u] (d.regs rRead + 1 - csrOffset adj u) =
      delArcRowPref a b u adj[u] j ++ [adj[u][j]] := by
    rw [show d.regs rRead + 1 - csrOffset adj u = j + 1 by omega]
    exact delArcRowPref_succ_keep hj_lt hkeep
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rA_eq], by wram_simp [hI.rB_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq],
    by wram_simp [hI.rEdge_eq], by wram_simp [hI.rU_eq], by wram_simp [hI.rEnd_eq],
    by wram_simp; omega, by wram_simp; omega,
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
      have hle_u : csrOffset (Algorithm.deleteArc adj a b) (v + 1) ≤
          csrOffset (Algorithm.deleteArc adj a b) u :=
        csrOffset_mono (by omega) (by rw [deleteArc_length]; omega)
      have hsucc_v := csrOffset_succ (adj := Algorithm.deleteArc adj a b) (u := v)
        (by rw [deleteArc_length]; omega)
      have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteArc adj a b) v + k ≠
          edgeBase st adj.length + d.regs rWrite := by rw [hI.rWrite_eq]; omega
      wram_simp [hne]; exact hI.edge_prev v hv k hk,
    by
      wram_simp [hpref]
      rw [show edgeBase st adj.length + d.regs rWrite = edgeBase st adj.length +
        csrOffset (Algorithm.deleteArc adj a b) u + (delArcRowPref a b u adj[u] j).length by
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

/-- One iteration of `deleteArcInnerBody`. -/
private theorem deleteArcInnerBody_step {mem0 : ℕ → ℕ} {w st a b u : ℕ} {adj : List (List ℕ)}
    (hu : u < adj.length)
    (hcsr0 : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hfit : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    {d : Data 14} (hI : DelArcInnerInv mem0 st a b u adj hu d)
    (hc : (Cond.lt rRead rEnd).Holds d) :
    ∃ z, ExecWithin w deleteArcInnerBody d z 11 ∧
      DelArcInnerInv mem0 st a b u adj hu z ∧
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
  have hcsr_le := csrOffset_deleteArc_le (adj := adj) (a := a) (b := b) (u := u) (by omega)
  have hwr_le : d.regs rWrite ≤ d.regs rRead := by
    rw [hI.rWrite_eq, ← hj]; have := length_delArcRowPref_le a b u adj[u] j; omega
  have hfR : Fits w (edgeBase st adj.length + d.regs rRead) := hfit.of_le (by omega)
  have hfR1 : Fits w (d.regs rRead + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  have hfW : Fits w (edgeBase st adj.length + d.regs rWrite) := hfit.of_le (by omega)
  have hfW1 : Fits w (d.regs rWrite + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  refine WP.exists_execWithin ?_
  unfold deleteArcInnerBody
  wram_exec [hI.rSt_eq, hI.rA_eq, hI.rB_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq, hI.rEdge_eq,
    hI.rU_eq, hI.rEnd_eq, hmem_w, hfR, hfR1, hfW, hfW1]
  · have hua : u = a := by omega
    have hwb : adj[u][j] = b := by omega
    have hpref : delArcRowPref a b u adj[u] (d.regs rRead + 1 - csrOffset adj u) =
        delArcRowPref a b u adj[u] j := by
      have hk : d.regs rRead + 1 - csrOffset adj u = j + 1 := by omega
      rw [hk]; unfold delArcRowPref
      rw [List.take_succ_eq_append_getElem hj_lt, ite_eq_left hua, ite_eq_left hua,
        List.filter_append, List.filter_cons, List.filter_nil]
      simp only [ne_eq, hwb, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
    refine ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rA_eq], by wram_simp [hI.rB_eq],
      by wram_simp [hI.rOne_eq], by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq],
      by wram_simp [hI.rEdge_eq], by wram_simp [hI.rU_eq], by wram_simp [hI.rEnd_eq],
      by wram_simp; omega, by wram_simp; omega,
      by wram_simp [hpref, hI.rWrite_eq, ← hj], hI.off_new, hI.off_old, hI.edge_prev,
      by wram_simp [hpref, ← hj]; exact hI.edge_cur,
      fun p hp1 hp2 => hI.edge_old p (by wram_simp at hp1; omega) hp2, hI.mem_out⟩,
      by wram_simp; omega⟩
  · exact ⟨delArcInner_write_inv hI hj_lt hread_eq hwr_le (by omega), by wram_simp; omega⟩
  · exact ⟨delArcInner_write_inv hI hj_lt hread_eq hwr_le (by omega), by wram_simp; omega⟩

/-- Helper: writing `off[u] := rWrite` and loading `rEnd := off[u + 1]` establishes
`DelArcInnerInv` before the inner loop of `deleteArcOuterBody`. -/
private theorem delArcInnerInv_init {mem0 : ℕ → ℕ} {st a b u : ℕ} {adj : List (List ℕ)}
    {hu : u < adj.length} {d : Data 14} (hI : DelArcOuterInv mem0 st a b adj d)
    (hu_eq : u = d.regs rU) :
    let z1 := (((d.set rAddr (offBase st adj.length + u)).set rAddr2
      (offBase st adj.length + u + 1)).set rEnd (csrOffset adj (u + 1))).write
      (offBase st adj.length + u) (csrOffset (Algorithm.deleteArc adj a b) (d.regs rU))
    DelArcInnerInv mem0 st a b u adj hu z1 := by
  have hoff_succ := csrOffset_succ hu
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rA_eq], by wram_simp [hI.rB_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rN_eq], by wram_simp [hI.rOff_eq],
    by wram_simp [hI.rEdge_eq], by wram_simp [hu_eq], by wram_simp,
    by wram_simp [hI.rRead_eq, ← hu_eq]; exact le_refl _,
    by wram_simp [hI.rRead_eq, ← hu_eq]; omega,
    by wram_simp [hI.rRead_eq, hI.rWrite_eq, ← hu_eq, Nat.sub_self, delArcRowPref,
      List.take_zero, List.filter_nil, ite_self, List.length_nil], ?_, ?_, ?_,
    by wram_simp [hI.rRead_eq, ← hu_eq, Nat.sub_self, delArcRowPref, List.take_zero,
      List.filter_nil]; split_ifs <;> exact Block.holdsList_nil _ _, ?_, ?_⟩
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; wram_simp [← hu_eq]
    · have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
      wram_simp [hne]; exact hI.off_new v (by omega)
  · intro v hv1 hv2
    have hne : offBase st adj.length + v ≠ offBase st adj.length + u := by omega
    wram_simp [hne]; exact hI.off_old v (by omega) hv2
  · intro v hv j hj
    have hne : edgeBase st adj.length + csrOffset (Algorithm.deleteArc adj a b) v + j ≠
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

/-- One iteration of `deleteArcOuterBody`, taking `13 * adj[u].length + 8` instructions. -/
private theorem deleteArcOuterBody_step {mem0 : ℕ → ℕ} {w st a b : ℕ} {adj : List (List ℕ)}
    (hcsr0 : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hfit : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    {d : Data 14} (hI : DelArcOuterInv mem0 st a b adj d) (hc : (Cond.lt rU rN).Holds d) :
    ∃ z, ExecWithin w deleteArcOuterBody d z (13 * (adj[d.regs rU]'(by
          simpa only [Cond.holds_lt, hI.rN_eq] using hc)).length + 8) ∧
      DelArcOuterInv mem0 st a b adj z ∧ z.regs rU = d.regs rU + 1 := by
  have hu : d.regs rU < adj.length := by simpa only [Cond.holds_lt, hI.rN_eq] using hc
  set u := d.regs rU with hu_eq
  have hmem_end : d.mem (offBase st adj.length + u + 1) = csrOffset adj (u + 1) := by
    rw [show offBase st adj.length + u + 1 = offBase st adj.length + (u + 1) by omega]
    exact hI.off_old (u + 1) (by omega) (by omega)
  have hoff_succ := csrOffset_succ hu
  have hoff'_succ := csrOffset_succ (adj := Algorithm.deleteArc adj a b) (u := u)
    (by rw [deleteArc_length]; exact hu)
  have hfO1 : Fits w (offBase st adj.length + u + 1) :=
    hfit.of_le (by dsimp only [offBase, edgeBase]; omega)
  have hfU1 : Fits w (u + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  refine WP.exists_execWithin ?_
  unfold deleteArcOuterBody
  wram_exec [hI.rSt_eq, hI.rA_eq, hI.rB_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq, hI.rEdge_eq,
    hu_eq.symm, hI.rRead_eq, hI.rWrite_eq, hmem_end, hfO1]
  refine WP.name fun z1 hz1 => ?_
  obtain ⟨z2, hz2Exec, hIz2, hnc2⟩ := ExecWithin.loop_invariant (T := 11)
    (DelArcInnerInv mem0 st a b u adj hu) (fun d => csrOffset adj (u + 1) - d.regs rRead)
    (fun d hId hcd => deleteArcInnerBody_step hu hcsr0 hfit hId hcd)
    (hz1.symm ▸ delArcInnerInv_init hI hu_eq)
  have hz1Read : z1.regs rRead = csrOffset adj u := by
    rw [hz1]; wram_simp [hI.rRead_eq, ← hu_eq]
  have hread_eq : z2.regs rRead = csrOffset adj (u + 1) := Nat.le_antisymm hIz2.rRead_le
    (by simpa only [Cond.holds_lt, hIz2.rEnd_eq, not_lt] using hnc2)
  have hrow_eq : delArcRowPref a b u adj[u] adj[u].length =
      (Algorithm.deleteArc adj a b)[u]'(by rw [deleteArc_length]; exact hu) := by
    rw [deleteArc_getElem hu]; unfold delArcRowPref; rw [List.take_length]
  refine WP.of_execWithin (hz2Exec.mono (by rw [hz1Read, hoff_succ, Nat.add_sub_cancel_left])) ?_
  wram_exec [hIz2.rSt_eq, hIz2.rA_eq, hIz2.rB_eq, hIz2.rOne_eq, hIz2.rN_eq, hIz2.rOff_eq,
    hIz2.rEdge_eq, hIz2.rU_eq, hfU1]
  refine ⟨by dsimp only [u]; omega, ⟨by wram_simp [hIz2.rSt_eq], by wram_simp [hIz2.rA_eq],
    by wram_simp [hIz2.rB_eq], by wram_simp [hIz2.rOne_eq], by wram_simp [hIz2.rN_eq],
    by wram_simp [hIz2.rOff_eq], by wram_simp [hIz2.rEdge_eq], by wram_simp; omega,
    by wram_simp [hread_eq],
    by wram_simp [hIz2.rWrite_eq, hread_eq, hoff_succ, hoff'_succ, Nat.add_sub_cancel_left,
      hrow_eq],
    fun v hv => by wram_simp at hv; exact hIz2.off_new v (by omega),
    fun v hv1 hv2 => by wram_simp at hv1; exact hIz2.off_old v (by omega) hv2,
    fun v hv j hj => by
      wram_simp at hv
      by_cases hvu : v = u
      · subst hvu
        have hcur := hIz2.edge_cur
        rw [hread_eq, hoff_succ, Nat.add_sub_cancel_left, hrow_eq] at hcur
        exact hcur.get j hj
      · exact hIz2.edge_prev v (by omega) j hj,
    fun p hp1 hp2 => by wram_simp at hp1; exact hIz2.edge_old p (by omega) hp2,
    hIz2.mem_out⟩, by wram_simp; exact hu_eq⟩

/-- Helper: writing the sentinel `off[n]` after the outer loop establishes `HoldsCSR` and the
outside-CSR frame for `deleteArcCode`. -/
private theorem delArc_finish_csr {mem0 : ℕ → ℕ} {st capE a b : ℕ} {adj : List (List ℕ)}
    {u : Data 14} (hcapE : Algorithm.numEdges adj ≤ capE)
    (hIu : DelArcOuterInv mem0 st a b adj u) (hu_eq : u.regs rU = adj.length) :
    let m' := Function.update u.mem (offBase st adj.length + adj.length)
      (csrOffset (Algorithm.deleteArc adj a b) (u.regs rU))
    HoldsCSR m' (offBase st adj.length) (edgeBase st adj.length) (Algorithm.deleteArc adj a b) ∧
      (∀ p, p < offBase st adj.length ∨ stateEnd st adj.length capE ≤ p → m' p = mem0 p) := by
  refine ⟨⟨fun v hv => ?_, fun v hv j hj => ?_⟩, fun p hp => ?_⟩
  · rw [deleteArc_length] at hv
    by_cases hvn : v = adj.length
    · subst hvn; rw [Function.update_self, hu_eq]
    · rw [Function.update_of_ne (by omega)]; exact hIu.off_new v (by omega)
  · rw [deleteArc_length] at hv
    rw [Function.update_of_ne (by dsimp only [offBase, edgeBase]; omega)]
    exact hIu.edge_new v (by omega) j hj
  · rw [Function.update_of_ne (by
      dsimp only [offBase, stateEnd] at hp ⊢; rcases hp with h1 | h2 <;> omega)]
    exact hIu.mem_out p (by
      dsimp only [edgeBase, stateEnd] at hp ⊢; rcases hp with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega))

/-- Postcondition of `deleteArcCode`: the CSR holds `Algorithm.deleteArc S.adj a b`, memory
outside `[offBase st n, stateEnd st n capE)` is unchanged, and input registers are preserved. -/
structure DeleteArcPost (st ℓ capE fr a b : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 14) : Prop where
  /-- Updated memory holds `{ S with adj := Algorithm.deleteArc S.adj a b }`. -/
  holdsState : HoldsState y.mem st ℓ capE fr { S with adj := Algorithm.deleteArc S.adj a b }
  /-- Memory outside `[offBase st n, stateEnd st n capE)` is unchanged. -/
  mem_out : ∀ p, p < offBase st S.adj.length ∨ stateEnd st S.adj.length capE ≤ p → y.mem p = mem₀ p
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Arc source register `rA` is preserved. -/
  regs_rA_eq : y.regs rA = a
  /-- Arc target register `rB` is preserved. -/
  regs_rB_eq : y.regs rB = b

/-- Specification of `deleteArcCode`: updates a held state in-place to
`{ S with adj := Algorithm.deleteArc S.adj a b }` in `10 * n + 13 * m + 17` instructions,
preserving all memory outside `[offBase st n, stateEnd st n capE)` and keeping `fr` unchanged. -/
theorem deleteArcCode_spec {w st ℓ capE fr a b : ℕ} {S : Algorithm.GLWState} {s : Data 14}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrA : s.regs rA = a) (hrB : s.regs rB = b) :
    ∃ y, ExecWithin w deleteArcCode s y
        (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17) ∧
      DeleteArcPost st ℓ capE fr a b S s.mem y := by
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hcapE := hS.edges_le_cap
  have hfitE : Fits w (edgeBase st S.adj.length + Algorithm.numEdges S.adj) :=
    hfit.of_le (by dsimp only [edgeBase, stateEnd] at hfr ⊢; omega)
  have hN : s.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq
  have hf12 : Fits w 12 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa0 : Fits w (st + 0) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa11 : Fits w (st + 11) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa12 : Fits w (st + 12) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfON : Fits w (offBase st S.adj.length + S.adj.length) :=
    hfit.of_le (by dsimp only [offBase, stateEnd] at hfr ⊢; omega)
  refine WP.exists_execWithin ?_
  unfold deleteArcCode
  wram_exec [hrSt, hrA, hrB, hN, hS.header.off_ptr_eq, hS.header.edge_ptr_eq, hf12, hfa0, hfa11,
    hfa12]
  refine WP.name fun z hz => ?_
  have hIz : DelArcOuterInv s.mem st a b S.adj z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrA], by wram_simp [hrB], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp [csrOffset_zero], by wram_simp [csrOffset_zero],
      fun _ h => by wram_simp at h, fun v _ hv => hS.csr.off v hv,
      fun _ h => by wram_simp at h, fun _ _ _ => rfl, fun _ _ => rfl⟩
  let Φ (d : Data 14) : ℕ :=
    10 * (S.adj.length - d.regs rU) + 13 * (Algorithm.numEdges S.adj - csrOffset S.adj (d.regs rU))
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_potential (DelArcOuterInv s.mem st a b S.adj) Φ
    (fun d hId hcd => by
      obtain ⟨z', hz', hIz', hzU⟩ := deleteArcOuterBody_step hS.csr hfitE hId hcd
      have hu : d.regs rU < S.adj.length := by simpa only [Cond.holds_lt, hId.rN_eq] using hcd
      have hsucc := csrOffset_succ hu
      have hle := csrOffset_le_numEdges (adj := S.adj) (u := d.regs rU + 1) (by omega)
      exact ⟨z', _, hz', hIz', by dsimp only [Φ]; rw [hzU, hsucc]; omega⟩) hIz
  have hu_eq : u.regs rU = S.adj.length := Nat.le_antisymm hIu.u_le
    (by simpa only [Cond.holds_lt, hIu.rN_eq, not_lt] using hnc)
  have hzPhi : Φ z = 10 * S.adj.length + 13 * Algorithm.numEdges S.adj := by
    dsimp only [Φ]; rw [hz]; wram_simp [csrOffset_zero]
  refine WP.of_execWithin (huExec.mono (by rw [hzPhi])) ?_
  wram_exec [hIu.rSt_eq, hIu.rA_eq, hIu.rB_eq, hIu.rN_eq, hIu.rOff_eq, hIu.rWrite_eq, hfON]
  obtain ⟨hcsr', hframe⟩ := delArc_finish_csr hcapE hIu hu_eq
  exact ⟨HoldsState.with_csr hwf hS (deleteArc_length S.adj a b)
      (Nat.le_trans (numEdges_deleteArc_le S.adj a b) hcapE) hcsr' hframe,
    hframe, by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rA_eq], by wram_simp [hIu.rB_eq]⟩

end DeleteArc

end Papers.arxiv_2608_30945.RAM.Ops

end
