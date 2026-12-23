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
# In-place CSR contraction (`Algorithm.contractInto`) on the word RAM

Implements `contractCSRCode`, which updates the CSR adjacency arrays of a held `Algorithm.GLWState`
in-place to `Algorithm.contractInto S.adj p t` in `O(n + m + 1)` instructions whenever every row
of `S.adj` is duplicate-free (`∀ row ∈ S.adj, row.Nodup`).

For duplicate-free rows, redirecting `p ↦ t` can introduce at most one duplicate (`t`), so a single
1-bit `seenT` flag per row suffices to match `(row.map fun u => if u = p then t else u).eraseDups`
exactly (`dedupReplaceRow_eq_eraseDups` from `RAM/Ops/AliveFlags.lean`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure helpers for `Algorithm.contractInto` -/

/-- Length of `Algorithm.contractInto adj p t` (delegates to `Bridge.LiveGraph`). -/
theorem contractInto_length (adj : List (List ℕ)) (p t : ℕ) :
    (Algorithm.contractInto adj p t).length = adj.length :=
  Papers.arxiv_2608_30945.contractInto_length adj p t

/-- Row `u` of `Algorithm.contractInto adj p t` for `u < adj.length`. -/
theorem contractInto_getElem {adj : List (List ℕ)} {p t u : ℕ} (hu : u < adj.length) :
    (Algorithm.contractInto adj p t)[u]'(by rw [contractInto_length]; exact hu) =
      if u = p then [] else (adj[u].map fun x => if x = p then t else x).eraseDups := by
  unfold Algorithm.contractInto
  have hlen : ((adj.map fun row => (row.map fun x => if x = p then t else x).eraseDups).set p
      []).length = adj.length := by rw [List.length_set, List.length_map]
  have hget : ((adj.map fun row => (row.map fun x => if x = p then t else x).eraseDups).set p
      [])[u]'(hlen ▸ hu) =
      if p = u then []
      else (adj.map fun row => (row.map fun x => if x = p then t else x).eraseDups)[u]'(by
        rw [List.length_map]; exact hu) :=
    List.getElem_set _
  refine hget.trans ?_
  by_cases h : u = p
  · subst h; simp only [↓reduceIte]
  · simp only [Ne.symm h, h, ↓reduceIte, List.getElem_map]

/-- Prefix offsets do not increase under `Algorithm.contractInto`. -/
private theorem csrOffset_contractInto_le {adj : List (List ℕ)} {p t u : ℕ} (hu : u ≤ adj.length) :
    csrOffset (Algorithm.contractInto adj p t) u ≤ csrOffset adj u := by
  induction u with
  | zero => simp only [csrOffset_zero, le_refl]
  | succ u ih =>
    have hu' : u < adj.length := by omega
    rw [csrOffset_succ hu', csrOffset_succ (by rw [contractInto_length]; exact hu'),
      contractInto_getElem hu']
    have hih := ih (by omega)
    split_ifs
    · simp only [List.length_nil]; omega
    · have h1 := length_eraseDups_le (adj[u].map fun x => if x = p then t else x)
      rw [List.length_map] at h1
      omega

/-! ## `contractCSRCode` -/

namespace ContractCSRReg
/-- State header address `st`. -/
abbrev rSt : Fin 16 := ⟨0, by decide⟩
/-- Pre-terminal `p` being contracted. -/
abbrev rP : Fin 16 := ⟨1, by decide⟩
/-- Target terminal `t`. -/
abbrev rT : Fin 16 := ⟨2, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 16 := ⟨3, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 16 := ⟨4, by decide⟩
/-- Vertex count `n`. -/
abbrev rN : Fin 16 := ⟨5, by decide⟩
/-- Base address `offBase st n`. -/
abbrev rOff : Fin 16 := ⟨6, by decide⟩
/-- Base address `edgeBase st n`. -/
abbrev rEdge : Fin 16 := ⟨7, by decide⟩
/-- Outer loop vertex index `u`. -/
abbrev rU : Fin 16 := ⟨8, by decide⟩
/-- Read cursor in `edge`. -/
abbrev rRead : Fin 16 := ⟨9, by decide⟩
/-- Write cursor in `edge`. -/
abbrev rWrite : Fin 16 := ⟨10, by decide⟩
/-- Old `off[u + 1]`. -/
abbrev rEnd : Fin 16 := ⟨11, by decide⟩
/-- 1-bit flag: whether `t` has already been emitted in the current row (`0` or `1`). -/
abbrev rSeen : Fin 16 := ⟨12, by decide⟩
/-- Scratch address 1. -/
abbrev rAddr : Fin 16 := ⟨13, by decide⟩
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 16 := ⟨14, by decide⟩
/-- Current out-neighbour `w` (redirected to `t` if `w = p`). -/
abbrev rW : Fin 16 := ⟨15, by decide⟩
end ContractCSRReg

section ContractCSR
open ContractCSRReg

/-- Inner loop body of `contractCSRCode`: redirects `p ↦ t` and deduplicates `t` via `rSeen`. -/
@[expose] def contractCSRInnerBody : Code .standard 16 :=
  ram[
    rAddr2 ← rEdge + rRead;
    rW ← *rAddr2;
    rRead ← rRead + rOne;
    if rW = rP then [
      rW ← rT
    ] else [
      rW ← rW
    ];
    if rW = rT then [
      if rZero < rSeen then [
        rW ← rW
      ] else [
        rSeen ← #1;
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

/-- Outer loop body of `contractCSRCode`: skips row `u = rP` and contracts every other row. -/
@[expose] def contractCSROuterBody : Code .standard 16 :=
  ram[
    rAddr ← rOff + rU;
    rAddr2 ← rAddr + rOne;
    rEnd ← *rAddr2;
    *rAddr ← rWrite;
    if rU = rP then [
      rRead ← rEnd
    ] else [
      rSeen ← #0;
      while rRead < rEnd do [ ⟪contractCSRInnerBody⟫ ]
    ];
    rU ← rU + rOne
  ]

/-- In-place CSR contraction computing `Algorithm.contractInto adj rP rT` inside
`[offBase st n, edgeBase st n + numEdges adj)`. -/
@[expose] def contractCSRCode : Code .standard 16 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rAddr ← #0; rAddr ← rSt + rAddr; rN ← *rAddr;
    rAddr ← #11; rAddr ← rSt + rAddr; rOff ← *rAddr;
    rAddr ← #12; rAddr ← rSt + rAddr; rEdge ← *rAddr;
    rU ← #0;
    rRead ← #0;
    rWrite ← #0;
    while rU < rN do [ ⟪contractCSROuterBody⟫ ];
    rAddr ← rOff + rN;
    *rAddr ← rWrite
  ]

/-- `contractCSRCode` is `rand`-free. -/
theorem isRandFree_contractCSRCode : contractCSRCode.IsRandFree := by decide +kernel

/-- Outer loop invariant for `contractCSRCode`. -/
private structure ContractOuterInv (mem0 : ℕ → ℕ) (st p t : ℕ) (adj : List (List ℕ))
    (d : Data 16) : Prop where
  rSt_eq : d.regs rSt = st
  rP_eq : d.regs rP = p
  rT_eq : d.regs rT = t
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  u_le : d.regs rU ≤ adj.length
  rRead_eq : d.regs rRead = csrOffset adj (d.regs rU)
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.contractInto adj p t) (d.regs rU)
  off_new : ∀ v < d.regs rU,
    d.mem (offBase st adj.length + v) = csrOffset (Algorithm.contractInto adj p t) v
  off_old : ∀ v, d.regs rU < v → v ≤ adj.length →
    d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_new : ∀ v (hv : v < d.regs rU) j
      (hj : j < ((Algorithm.contractInto adj p t)[v]'(by rw [contractInto_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.contractInto adj p t) v + j) =
        ((Algorithm.contractInto adj p t)[v]'(by rw [contractInto_length]; omega))[j]
  edge_old : ∀ q, csrOffset adj (d.regs rU) ≤ q → q < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + q) = mem0 (edgeBase st adj.length + q)
  mem_out : ∀ q, q < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ q → d.mem q = mem0 q

/-- Inner loop invariant while contracting row `u ≠ p`. -/
private structure ContractInnerInv (mem0 : ℕ → ℕ) (st p t u : ℕ) (adj : List (List ℕ))
    (hu : u < adj.length) (d : Data 16) : Prop where
  rSt_eq : d.regs rSt = st
  rP_eq : d.regs rP = p
  rT_eq : d.regs rT = t
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rN_eq : d.regs rN = adj.length
  rOff_eq : d.regs rOff = offBase st adj.length
  rEdge_eq : d.regs rEdge = edgeBase st adj.length
  rU_eq : d.regs rU = u
  rEnd_eq : d.regs rEnd = csrOffset adj (u + 1)
  rRead_ge : csrOffset adj u ≤ d.regs rRead
  rRead_le : d.regs rRead ≤ csrOffset adj (u + 1)
  rSeen_eq : d.regs rSeen =
    if (adj[u].take (d.regs rRead - csrOffset adj u)).any (fun x => x == p || x == t) then 1 else 0
  rWrite_eq : d.regs rWrite = csrOffset (Algorithm.contractInto adj p t) u +
    (dedupReplaceRow p t false (adj[u].take (d.regs rRead - csrOffset adj u))).length
  off_new : ∀ v ≤ u,
    d.mem (offBase st adj.length + v) = csrOffset (Algorithm.contractInto adj p t) v
  off_old : ∀ v, u < v → v ≤ adj.length → d.mem (offBase st adj.length + v) = csrOffset adj v
  edge_prev : ∀ v (hv : v < u) j
      (hj : j < ((Algorithm.contractInto adj p t)[v]'(by rw [contractInto_length]; omega)).length),
      d.mem (edgeBase st adj.length + csrOffset (Algorithm.contractInto adj p t) v + j) =
        ((Algorithm.contractInto adj p t)[v]'(by rw [contractInto_length]; omega))[j]
  edge_cur : Block.HoldsList (edgeBase st adj.length + csrOffset (Algorithm.contractInto adj p t) u)
    (dedupReplaceRow p t false (adj[u].take (d.regs rRead - csrOffset adj u))) d.mem
  edge_old : ∀ q, d.regs rRead ≤ q → q < Algorithm.numEdges adj →
    d.mem (edgeBase st adj.length + q) = mem0 (edgeBase st adj.length + q)
  mem_out : ∀ q, q < offBase st adj.length ∨
    edgeBase st adj.length + Algorithm.numEdges adj ≤ q → d.mem q = mem0 q

/-- Helper: memory-frame update of `ContractInnerInv` after writing `val` to `edge[rWrite]` and
updating registers. -/
private theorem contractInner_write_mem {mem0 : ℕ → ℕ} {st p t u j val seenVal : ℕ}
    {adj : List (List ℕ)} {hu : u < adj.length} {d d' : Data 16}
    (hI : ContractInnerInv mem0 st p t u adj hu d)
    (hmem : d'.mem = Function.update d.mem (edgeBase st adj.length + d.regs rWrite) val)
    (hregs : d'.regs rSt = st ∧ d'.regs rP = p ∧ d'.regs rT = t ∧ d'.regs rZero = 0 ∧
      d'.regs rOne = 1 ∧ d'.regs rN = adj.length ∧ d'.regs rOff = offBase st adj.length ∧
      d'.regs rEdge = edgeBase st adj.length ∧ d'.regs rU = u ∧
      d'.regs rEnd = csrOffset adj (u + 1) ∧ d'.regs rRead = d.regs rRead + 1 ∧
      d'.regs rWrite = d.regs rWrite + 1 ∧ d'.regs rSeen = seenVal)
    (hj_lt : j < adj[u].length) (hread_eq : d.regs rRead = csrOffset adj u + j)
    (hwr_le : d.regs rWrite ≤ d.regs rRead)
    (hseen' : seenVal = if (adj[u].take (j + 1)).any (fun x => x == p || x == t) then 1 else 0)
    (hdedup : dedupReplaceRow p t false (adj[u].take (j + 1)) =
      dedupReplaceRow p t false (adj[u].take j) ++ [val]) :
    ContractInnerInv mem0 st p t u adj hu d' := by
  obtain ⟨hrSt, hrP, hrT, hr0, hr1, hrN, hrOff, hrEdge, hrU, hrEnd, hrR, hrW, hrS⟩ := hregs
  have hoff_succ := csrOffset_succ hu
  have hsub_j : d.regs rRead - csrOffset adj u = j := by omega
  have hsub_j1 : d'.regs rRead - csrOffset adj u = j + 1 := by omega
  refine ⟨hrSt, hrP, hrT, hr0, hr1, hrN, hrOff, hrEdge, hrU, hrEnd, by omega, by omega,
    by rw [hrS, hsub_j1, hseen'],
    by rw [hrW, hsub_j1, hdedup, List.length_append, List.length_singleton, hI.rWrite_eq, hsub_j]
       omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hmem, Function.update_of_ne (by dsimp only [offBase, edgeBase]; omega)]
    exact hI.off_new v hv
  · intro v hv1 hv2
    rw [hmem, Function.update_of_ne (by dsimp only [offBase, edgeBase]; omega)]
    exact hI.off_old v hv1 hv2
  · intro v hv k hk
    have hle_u : csrOffset (Algorithm.contractInto adj p t) (v + 1) ≤
        csrOffset (Algorithm.contractInto adj p t) u :=
      csrOffset_mono (by omega) (by rw [contractInto_length]; omega)
    have hsucc_v := csrOffset_succ (adj := Algorithm.contractInto adj p t) (u := v)
      (by rw [contractInto_length]; omega)
    rw [hmem, Function.update_of_ne (by rw [hI.rWrite_eq]; omega)]
    exact hI.edge_prev v hv k hk
  · rw [hmem, hsub_j1, hdedup]
    have haddr : edgeBase st adj.length + d.regs rWrite =
        edgeBase st adj.length + csrOffset (Algorithm.contractInto adj p t) u +
          (dedupReplaceRow p t false (adj[u].take j)).length := by
      rw [hI.rWrite_eq, hsub_j]; omega
    rw [haddr]
    have hcur := hI.edge_cur
    rw [hsub_j] at hcur
    exact hcur.append_one val
  · intro q hq1 hq2
    rw [hmem, Function.update_of_ne (by omega)]
    exact hI.edge_old q (by omega) hq2
  · intro q hq
    rw [hmem, Function.update_of_ne (by
      have := csrOffset_le_numEdges (adj := adj) (u := u + 1) (by omega)
      dsimp only [offBase, edgeBase] at hq ⊢; rcases hq with h1 | h2 <;> omega)]
    exact hI.mem_out q hq

/-- Helper: register-only update of `ContractInnerInv` when skipping a duplicate `t`. -/
private theorem contractInner_skip_mem {mem0 : ℕ → ℕ} {st p t u j : ℕ}
    {adj : List (List ℕ)} {hu : u < adj.length} {d d' : Data 16}
    (hI : ContractInnerInv mem0 st p t u adj hu d) (hmem : d'.mem = d.mem)
    (hregs : d'.regs rSt = st ∧ d'.regs rP = p ∧ d'.regs rT = t ∧ d'.regs rZero = 0 ∧
      d'.regs rOne = 1 ∧ d'.regs rN = adj.length ∧ d'.regs rOff = offBase st adj.length ∧
      d'.regs rEdge = edgeBase st adj.length ∧ d'.regs rU = u ∧
      d'.regs rEnd = csrOffset adj (u + 1) ∧ d'.regs rRead = d.regs rRead + 1 ∧
      d'.regs rWrite = d.regs rWrite ∧ d'.regs rSeen = 1)
    (hj_lt : j < adj[u].length) (hread_eq : d.regs rRead = csrOffset adj u + j)
    (hseen_prev : (adj[u].take j).any (fun x => x == p || x == t) = true)
    (hpt : adj[u][j] = p ∨ adj[u][j] = t) :
    ContractInnerInv mem0 st p t u adj hu d' := by
  obtain ⟨hrSt, hrP, hrT, hr0, hr1, hrN, hrOff, hrEdge, hrU, hrEnd, hrR, hrW, hrS⟩ := hregs
  have hoff_succ := csrOffset_succ hu
  have hsub_j : d.regs rRead - csrOffset adj u = j := by omega
  have hsub_j1 : d'.regs rRead - csrOffset adj u = j + 1 := by omega
  have htake : adj[u].take (j + 1) = adj[u].take j ++ [adj[u][j]] :=
    List.take_succ_eq_append_getElem hj_lt
  have hany : (adj[u].take (j + 1)).any (fun x => x == p || x == t) = true := by
    rw [htake, List.any_append, hseen_prev, Bool.true_or]
  have hdedup : dedupReplaceRow p t false (adj[u].take (j + 1)) =
      dedupReplaceRow p t false (adj[u].take j) := by
    rw [htake, dedupReplaceRow_append_singleton, Bool.false_or, hseen_prev]
    simp only [dedupReplaceRow, hpt, ↓reduceIte, List.append_nil]
  refine ⟨hrSt, hrP, hrT, hr0, hr1, hrN, hrOff, hrEdge, hrU, hrEnd, by omega, by omega,
    by rw [hrS, hsub_j1, hany, ite_eq_left rfl],
    by rw [hrW, hsub_j1, hdedup, hI.rWrite_eq, hsub_j],
    by rw [hmem]; exact hI.off_new, by rw [hmem]; exact hI.off_old,
    by rw [hmem]; exact hI.edge_prev,
    by rw [hmem, hsub_j1, hdedup]; have hcur := hI.edge_cur; rwa [hsub_j] at hcur,
    fun q hq1 hq2 => by rw [hmem]; exact hI.edge_old q (by omega) hq2,
    by rw [hmem]; exact hI.mem_out⟩

/-- Helper: updating `rSeen` and `dedupReplaceRow` when emitting `t` on the first occurrence of
`p` or `t`. -/
private theorem dedup_first_pt {p t x : ℕ} {row : List ℕ} {j : ℕ} (hj : j < row.length)
    (hx : x = row[j]) (hpt : x = p ∨ x = t)
    (hsf : (row.take j).any (fun y => y == p || y == t) = false) :
    1 = (if (row.take (j + 1)).any (fun y => y == p || y == t) then 1 else 0) ∧
      dedupReplaceRow p t false (row.take (j + 1)) =
        dedupReplaceRow p t false (row.take j) ++ [t] := by
  have htake : row.take (j + 1) = row.take j ++ [x] :=
    hx ▸ List.take_succ_eq_append_getElem hj
  have hbeq : (x == p || x == t) = true := by
    rcases hpt with rfl | rfl <;> simp only [beq_self_eq_true, Bool.true_or, Bool.or_true]
  refine ⟨by rw [htake, List.any_append, List.any_cons, hbeq, Bool.true_or, Bool.or_true,
      ite_eq_left rfl], ?_⟩
  rw [htake, dedupReplaceRow_append_singleton, Bool.false_or, hsf]
  simp only [dedupReplaceRow, hpt, ↓reduceIte, Bool.false_eq_true]

/-- Helper: extracting `any = true` from `0 < if any then 1 else 0`. -/
private theorem any_true_of_ite_pos {b : Bool} (h : 0 < if b then 1 else 0) : b = true := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
  · rfl

/-- Helper: extracting `any = false` from `¬0 < if any then 1 else 0`. -/
private theorem any_false_of_ite_not_pos {b : Bool} (h : ¬0 < if b then 1 else 0) : b = false := by
  cases b
  · rfl
  · simp only [↓reduceIte] at h; exact absurd Nat.zero_lt_one h

/-- Helper: step relation for a non-`p`, non-`t` neighbour in `dedupReplaceRow`. -/
private theorem dedup_other {p t : ℕ} {row : List ℕ} {j : ℕ} (hj : j < row.length)
    (hwp : row[j] ≠ p) (hwt : row[j] ≠ t) :
    (if (row.take j).any (fun x => x == p || x == t) then 1 else 0) =
      (if (row.take (j + 1)).any (fun x => x == p || x == t) then 1 else 0) ∧
    dedupReplaceRow p t false (row.take (j + 1)) =
      dedupReplaceRow p t false (row.take j) ++ [row[j]] := by
  have htake := List.take_succ_eq_append_getElem hj
  refine ⟨?_, ?_⟩
  · rw [htake, List.any_append, List.any_cons, List.any_nil, beq_false_of_ne hwp,
      beq_false_of_ne hwt, Bool.or_false, Bool.or_false, Bool.or_false]
  · rw [htake, dedupReplaceRow_append_singleton]
    simp only [dedupReplaceRow, hwp, hwt, or_self, ↓reduceIte]

/-- One iteration of `contractCSRInnerBody`. -/
private theorem contractCSRInnerBody_step {mem0 : ℕ → ℕ} {w st p t u : ℕ} {adj : List (List ℕ)}
    (hu : u < adj.length)
    (hcsr0 : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hfit : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    {d : Data 16} (hI : ContractInnerInv mem0 st p t u adj hu d)
    (hc : (Cond.lt rRead rEnd).Holds d) :
    ∃ z, ExecWithin w contractCSRInnerBody d z 16 ∧
      ContractInnerInv mem0 st p t u adj hu z ∧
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
  have hcsr_le := csrOffset_contractInto_le (adj := adj) (p := p) (t := t) (u := u) (by omega)
  have hwr_le : d.regs rWrite ≤ d.regs rRead := by
    rw [hI.rWrite_eq, ← hj]
    have h1 := length_dedupReplaceRow_le p t false (adj[u].take j)
    have h2 := List.length_take_le j adj[u]; omega
  have hseen_eq : d.regs rSeen =
      if (adj[u].take j).any (fun x => x == p || x == t) then 1 else 0 := by
    simpa only [← hj] using hI.rSeen_eq
  refine WP.exists_execWithin ?_
  unfold contractCSRInnerBody
  wram_exec [hI.rSt_eq, hI.rP_eq, hI.rT_eq, hI.rZero_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq,
    hI.rEdge_eq, hI.rU_eq, hI.rEnd_eq, hmem_w, hseen_eq,
    hfit.of_le (show edgeBase st adj.length + d.regs rRead ≤ _ by omega),
    hfit.of_le (show d.regs rRead + 1 ≤ _ by dsimp only [edgeBase]; omega),
    hfit.of_le (show edgeBase st adj.length + d.regs rWrite ≤ _ by omega),
    hfit.of_le (show d.regs rWrite + 1 ≤ _ by dsimp only [edgeBase]; omega),
    hfit.of_le (show 1 ≤ _ by dsimp only [edgeBase]; omega)] <;>
    (try have hsp := any_true_of_ite_pos hc) <;>
    (first
      | exact ⟨contractInner_skip_mem hI (by wram_simp)
          (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                wram_simp [hI.rSt_eq, hI.rP_eq, hI.rT_eq, hI.rZero_eq, hI.rOne_eq, hI.rN_eq,
                  hI.rOff_eq, hI.rEdge_eq, hI.rU_eq, hI.rEnd_eq, hseen_eq, hsp])
          hj_lt hread_eq hsp (by omega), by wram_simp; omega⟩
      | (obtain ⟨h1, h2⟩ := dedup_first_pt hj_lt rfl (by omega) (any_false_of_ite_not_pos hc)
         exact ⟨contractInner_write_mem (val := t) (seenVal := 1) hI
          (by first | (wram_simp; done) | wram_simp [show adj[u][j] = t by omega])
          (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                wram_simp [hI.rSt_eq, hI.rP_eq, hI.rT_eq, hI.rZero_eq, hI.rOne_eq, hI.rN_eq,
                  hI.rOff_eq, hI.rEdge_eq, hI.rU_eq, hI.rEnd_eq])
          hj_lt hread_eq hwr_le h1 h2, by wram_simp; omega⟩)
      | (obtain ⟨h1, h2⟩ := dedup_other (p := p) (t := t) hj_lt (by omega) (by omega)
         exact ⟨contractInner_write_mem (val := adj[u][j]) (seenVal := d.regs rSeen) hI
          (by wram_simp)
          (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                wram_simp [hI.rSt_eq, hI.rP_eq, hI.rT_eq, hI.rZero_eq, hI.rOne_eq, hI.rN_eq,
                  hI.rOff_eq, hI.rEdge_eq, hI.rU_eq, hI.rEnd_eq])
          hj_lt hread_eq hwr_le (hseen_eq.trans h1) h2, by wram_simp; omega⟩))

/-- Helper: preserving `ContractOuterInv` on the `u = p` branch (emptying row `p`). -/
private theorem contractOuter_skip_p {mem0 : ℕ → ℕ} {st p t u : ℕ} {adj : List (List ℕ)}
    (hu : u < adj.length) {d : Data 16} (hI : ContractOuterInv mem0 st p t adj d)
    (hu_eq : u = d.regs rU) (hup : u = p) :
    let d' := ((((((d.set rAddr (offBase st adj.length + u)).set rAddr2
      (offBase st adj.length + u + 1)).set rEnd (csrOffset adj (u + 1))).write
      (offBase st adj.length + u) (csrOffset (Algorithm.contractInto adj p t) (d.regs rU))).set
      rRead (csrOffset adj (u + 1))).set rU (u + 1))
    ContractOuterInv mem0 st p t adj d' ∧ d'.regs rU = d.regs rU + 1 := by
  have hoff_succ := csrOffset_succ hu
  have hoff'_succ := csrOffset_succ (adj := Algorithm.contractInto adj p t) (u := u)
    (by rw [contractInto_length]; exact hu)
  have hwr_eq : csrOffset (Algorithm.contractInto adj p t) (u + 1) =
      csrOffset (Algorithm.contractInto adj p t) u := by
    rw [hoff'_succ, contractInto_getElem hu, ite_eq_left hup, List.length_nil, add_zero]
  refine ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rP_eq], by wram_simp [hI.rT_eq],
    by wram_simp [hI.rZero_eq], by wram_simp [hI.rOne_eq], by wram_simp [hI.rN_eq],
    by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq], by wram_simp; omega,
    by wram_simp [hu_eq], by wram_simp [hI.rWrite_eq, hwr_eq, ← hu_eq], ?_, ?_, ?_, ?_, ?_⟩,
    by wram_simp; exact hu_eq⟩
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
      have hnil : (Algorithm.contractInto adj p t)[u]'(by rw [contractInto_length]; exact hu) =
          [] := by rw [contractInto_getElem hu, ite_eq_left hup]
      rw [hnil] at hj; exact Nat.not_lt_zero j hj
    have hne : edgeBase st adj.length + csrOffset (Algorithm.contractInto adj p t) v + j ≠
        offBase st adj.length + u := by dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_new v (by omega) j hj
  · intro q hq1 hq2
    wram_simp at hq1
    have hne : edgeBase st adj.length + q ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_old q (by rw [← hu_eq]; omega) hq2
  · intro q hq
    have hne : q ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase] at hq ⊢; rcases hq with h1 | h2 <;> omega
    wram_simp [hne]; exact hI.mem_out q hq

/-- Helper: writing `off[u] := rWrite`, loading `rEnd := off[u + 1]`, and clearing `rSeen := 0`
establishes `ContractInnerInv` before the inner loop of `contractCSROuterBody`. -/
private theorem contractInnerInv_init {mem0 : ℕ → ℕ} {st p t u : ℕ} {adj : List (List ℕ)}
    {hu : u < adj.length} {d : Data 16} (hI : ContractOuterInv mem0 st p t adj d)
    (hu_eq : u = d.regs rU) :
    let z1 := ((((d.set rAddr (offBase st adj.length + u)).set rAddr2
      (offBase st adj.length + u + 1)).set rEnd (csrOffset adj (u + 1))).write
      (offBase st adj.length + u) (csrOffset (Algorithm.contractInto adj p t) (d.regs rU))).set
      rSeen 0
    ContractInnerInv mem0 st p t u adj hu z1 := by
  have hoff_succ := csrOffset_succ hu
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rP_eq], by wram_simp [hI.rT_eq],
    by wram_simp [hI.rZero_eq], by wram_simp [hI.rOne_eq], by wram_simp [hI.rN_eq],
    by wram_simp [hI.rOff_eq], by wram_simp [hI.rEdge_eq], by wram_simp [hu_eq], by wram_simp,
    by wram_simp [hI.rRead_eq, ← hu_eq]; exact le_refl _,
    by wram_simp [hI.rRead_eq, ← hu_eq]; omega,
    by wram_simp [hI.rRead_eq, ← hu_eq, Nat.sub_self, List.take_zero, List.any_nil,
      Bool.false_eq_true],
    by wram_simp [hI.rRead_eq, hI.rWrite_eq, ← hu_eq, Nat.sub_self, List.take_zero,
      dedupReplaceRow, List.length_nil], ?_, ?_, ?_,
    by wram_simp [hI.rRead_eq, ← hu_eq, Nat.sub_self, List.take_zero, dedupReplaceRow]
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
    have hne : edgeBase st adj.length + csrOffset (Algorithm.contractInto adj p t) v + j ≠
        offBase st adj.length + u := by dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_new v (by omega) j hj
  · intro q hq1 hq2
    wram_simp [hI.rRead_eq, ← hu_eq] at hq1
    have hne : edgeBase st adj.length + q ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase]; omega
    wram_simp [hne]; exact hI.edge_old q (by rw [← hu_eq]; exact hq1) hq2
  · intro q hq
    have hne : q ≠ offBase st adj.length + u := by
      dsimp only [offBase, edgeBase] at hq ⊢; rcases hq with h1 | h2 <;> omega
    wram_simp [hne]; exact hI.mem_out q hq

/-- Helper: advancing `ContractOuterInv` from `u` to `u + 1` after the inner loop finishes. -/
private theorem contractOuter_of_inner_done {mem0 : ℕ → ℕ} {st p t u : ℕ} {adj : List (List ℕ)}
    {hu : u < adj.length} {z2 : Data 16} (hIz2 : ContractInnerInv mem0 st p t u adj hu z2)
    (hread_eq : z2.regs rRead = csrOffset adj (u + 1))
    (hrow : (Algorithm.contractInto adj p t)[u]'(by rw [contractInto_length]; exact hu) =
      dedupReplaceRow p t false adj[u]) :
    ContractOuterInv mem0 st p t adj (z2.set rU (u + 1)) := by
  have hoff_succ := csrOffset_succ hu
  have hoff'_succ := csrOffset_succ (adj := Algorithm.contractInto adj p t) (u := u)
    (by rw [contractInto_length]; exact hu)
  refine ⟨by wram_simp [hIz2.rSt_eq], by wram_simp [hIz2.rP_eq], by wram_simp [hIz2.rT_eq],
    by wram_simp [hIz2.rZero_eq], by wram_simp [hIz2.rOne_eq], by wram_simp [hIz2.rN_eq],
    by wram_simp [hIz2.rOff_eq], by wram_simp [hIz2.rEdge_eq], by wram_simp; omega,
    by wram_simp [hread_eq],
    by wram_simp [hIz2.rWrite_eq, hread_eq, hoff_succ, hoff'_succ, hrow, Nat.add_sub_cancel_left,
      List.take_length],
    fun v hv => by wram_simp at hv; exact hIz2.off_new v (by omega),
    fun v hv1 hv2 => by wram_simp at hv1; exact hIz2.off_old v (by omega) hv2,
    fun v hv j hj => by
      wram_simp at hv
      by_cases hvu : v = u
      · subst hvu
        have hcur := hIz2.edge_cur
        rw [hread_eq, hoff_succ, Nat.add_sub_cancel_left, List.take_length] at hcur
        have hget := hcur.get j (hrow ▸ hj); wram_simp [hrow]; exact hget
      · exact hIz2.edge_prev v (by omega) j hj,
    fun q hq1 hq2 => by wram_simp at hq1; exact hIz2.edge_old q (by omega) hq2, hIz2.mem_out⟩

/-- One iteration of `contractCSROuterBody`, taking `18 * adj[u].length + 12` instructions. -/
private theorem contractCSROuterBody_step {mem0 : ℕ → ℕ} {w st p t : ℕ} {adj : List (List ℕ)}
    (hnd : ∀ row ∈ adj, row.Nodup)
    (hcsr0 : HoldsCSR mem0 (offBase st adj.length) (edgeBase st adj.length) adj)
    (hfit : Fits w (edgeBase st adj.length + Algorithm.numEdges adj))
    {d : Data 16} (hI : ContractOuterInv mem0 st p t adj d) (hc : (Cond.lt rU rN).Holds d) :
    ∃ z, ExecWithin w contractCSROuterBody d z (18 * (adj[d.regs rU]'(by
          simpa only [Cond.holds_lt, hI.rN_eq] using hc)).length + 12) ∧
      ContractOuterInv mem0 st p t adj z ∧ z.regs rU = d.regs rU + 1 := by
  have hu : d.regs rU < adj.length := by simpa only [Cond.holds_lt, hI.rN_eq] using hc
  set u := d.regs rU with hu_eq
  have hmem_end : d.mem (offBase st adj.length + u + 1) = csrOffset adj (u + 1) := by
    rw [show offBase st adj.length + u + 1 = offBase st adj.length + (u + 1) by omega]
    exact hI.off_old (u + 1) (by omega) (by omega)
  have hfO1 : Fits w (offBase st adj.length + u + 1) :=
    hfit.of_le (by dsimp only [offBase, edgeBase]; omega)
  have hfU1 : Fits w (u + 1) := hfit.of_le (by dsimp only [edgeBase]; omega)
  have hf0 : Fits w 0 := hfit.of_le (by omega)
  have hoff_succ := csrOffset_succ hu
  refine WP.exists_execWithin ?_
  unfold contractCSROuterBody
  wram_exec [hI.rSt_eq, hI.rP_eq, hI.rT_eq, hI.rZero_eq, hI.rOne_eq, hI.rN_eq, hI.rOff_eq,
    hI.rEdge_eq, hu_eq.symm, hI.rRead_eq, hI.rWrite_eq, hmem_end, hfO1, hfU1, hf0]
  · exact contractOuter_skip_p hu hI hu_eq (by omega)
  · have hup : u ≠ p := by omega
    refine WP.name fun z1 hz1 => ?_
    obtain ⟨z2, hz2Exec, hIz2, hnc2⟩ := ExecWithin.loop_invariant (T := 16)
      (ContractInnerInv mem0 st p t u adj hu) (fun d => csrOffset adj (u + 1) - d.regs rRead)
      (fun d hId hcd => contractCSRInnerBody_step hu hcsr0 hfit hId hcd)
      (hz1.symm ▸ contractInnerInv_init hI hu_eq)
    have hz1Read : z1.regs rRead = csrOffset adj u := by
      rw [hz1]; wram_simp [hI.rRead_eq, ← hu_eq]
    have hread_eq : z2.regs rRead = csrOffset adj (u + 1) := Nat.le_antisymm hIz2.rRead_le
      (by simpa only [Cond.holds_lt, hIz2.rEnd_eq, not_lt] using hnc2)
    have hrow : (Algorithm.contractInto adj p t)[u]'(by rw [contractInto_length]; exact hu) =
        dedupReplaceRow p t false adj[u] := by
      rw [contractInto_getElem hu, ite_eq_right hup,
        dedupReplaceRow_eq_eraseDups (hnd _ (List.getElem_mem hu))]
    refine WP.of_execWithin (hz2Exec.mono (by rw [hz1Read, hoff_succ, Nat.add_sub_cancel_left])) ?_
    wram_exec [hIz2.rSt_eq, hIz2.rP_eq, hIz2.rT_eq, hIz2.rZero_eq, hIz2.rOne_eq, hIz2.rN_eq,
      hIz2.rOff_eq, hIz2.rEdge_eq, hIz2.rU_eq, hfU1]
    exact ⟨by dsimp only [u]; omega, contractOuter_of_inner_done hIz2 hread_eq hrow,
      by wram_simp; exact hu_eq⟩

/-- Helper: writing the sentinel `off[n]` after the outer loop establishes `HoldsCSR` and the
outside-CSR frame for `contractCSRCode`. -/
private theorem contractCSR_finish {mem0 : ℕ → ℕ} {st p t : ℕ} {adj : List (List ℕ)} {u : Data 16}
    (hIu : ContractOuterInv mem0 st p t adj u) (hu_eq : u.regs rU = adj.length) :
    let m' := Function.update u.mem (offBase st adj.length + adj.length)
      (csrOffset (Algorithm.contractInto adj p t) (u.regs rU))
    HoldsCSR m' (offBase st adj.length) (edgeBase st adj.length) (Algorithm.contractInto adj p t) ∧
      (∀ q, q < offBase st adj.length ∨ edgeBase st adj.length + Algorithm.numEdges adj ≤ q →
        m' q = mem0 q) := by
  refine ⟨⟨fun v hv => ?_, fun v hv j hj => ?_⟩, fun q hq => ?_⟩
  · rw [contractInto_length] at hv
    by_cases hvn : v = adj.length
    · subst hvn; rw [Function.update_self, hu_eq]
    · rw [Function.update_of_ne (by omega)]; exact hIu.off_new v (by omega)
  · rw [contractInto_length] at hv
    rw [Function.update_of_ne (by dsimp only [offBase, edgeBase]; omega)]
    exact hIu.edge_new v (by omega) j hj
  · rw [Function.update_of_ne (by
      dsimp only [offBase, edgeBase] at hq ⊢; rcases hq with h1 | h2 <;> omega)]
    exact hIu.mem_out q hq

/-- Postcondition of `contractCSRCode`: the CSR holds `Algorithm.contractInto S.adj p t`, memory
outside `[offBase st n, edgeBase st n + numEdges S.adj)` is unchanged, and `rSt`/`rP`/`rT` are
preserved. -/
structure ContractCSRPost (st p t : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 16) : Prop where
  /-- The CSR arrays hold `Algorithm.contractInto S.adj p t`. -/
  holds_csr : HoldsCSR y.mem (offBase st S.adj.length) (edgeBase st S.adj.length)
    (Algorithm.contractInto S.adj p t)
  /-- Memory outside `[offBase st n, edgeBase st n + numEdges S.adj)` is unchanged. -/
  mem_out : ∀ q, q < offBase st S.adj.length ∨
    edgeBase st S.adj.length + Algorithm.numEdges S.adj ≤ q → y.mem q = mem₀ q
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Contracted vertex register `rP` is preserved. -/
  regs_rP_eq : y.regs rP = p
  /-- Target terminal register `rT` is preserved. -/
  regs_rT_eq : y.regs rT = t

/-- Specification of `contractCSRCode`: compacts CSR in-place to `Algorithm.contractInto S.adj p t`
in `14 * n + 18 * m + 18` instructions, modifying only `[offBase st n, edgeBase st n + numEdges
S.adj)`. -/
theorem contractCSRCode_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState} {s : Data 16}
    (hnd : ∀ row ∈ S.adj, row.Nodup) (hS : HoldsState s.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrP : s.regs rP = p) (hrT : s.regs rT = t) :
    ∃ y, ExecWithin w contractCSRCode s y
        (14 * S.adj.length + 18 * Algorithm.numEdges S.adj + 18) ∧
      ContractCSRPost st p t S s.mem y := by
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
  unfold contractCSRCode
  wram_exec [hrSt, hrP, hrT, hN, hS.header.off_ptr_eq, hS.header.edge_ptr_eq, hf12, hfa0, hfa11,
    hfa12]
  refine WP.name fun z hz => ?_
  have hIz : ContractOuterInv s.mem st p t S.adj z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrP], by wram_simp [hrT], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp [csrOffset_zero], by wram_simp [csrOffset_zero],
      fun _ h => by wram_simp at h, fun v _ hv => hS.csr.off v hv,
      fun _ h => by wram_simp at h, fun _ _ _ => rfl, fun _ _ => rfl⟩
  let Φ (d : Data 16) : ℕ :=
    14 * (S.adj.length - d.regs rU) + 18 * (Algorithm.numEdges S.adj - csrOffset S.adj (d.regs rU))
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_potential (ContractOuterInv s.mem st p t S.adj) Φ
    (fun d hId hcd => by
      obtain ⟨z', hz', hIz', hzU⟩ := contractCSROuterBody_step hnd hS.csr hfitE hId hcd
      have hu : d.regs rU < S.adj.length := by simpa only [Cond.holds_lt, hId.rN_eq] using hcd
      have hsucc := csrOffset_succ hu
      have hle := csrOffset_le_numEdges (adj := S.adj) (u := d.regs rU + 1) (by omega)
      exact ⟨z', _, hz', hIz', by dsimp only [Φ]; rw [hzU, hsucc]; omega⟩) hIz
  have hu_eq : u.regs rU = S.adj.length := Nat.le_antisymm hIu.u_le
    (by simpa only [Cond.holds_lt, hIu.rN_eq, not_lt] using hnc)
  have hzPhi : Φ z = 14 * S.adj.length + 18 * Algorithm.numEdges S.adj := by
    dsimp only [Φ]; rw [hz]; wram_simp [csrOffset_zero]
  refine WP.of_execWithin (huExec.mono (by rw [hzPhi])) ?_
  wram_exec [hIu.rSt_eq, hIu.rP_eq, hIu.rT_eq, hIu.rN_eq, hIu.rOff_eq, hIu.rWrite_eq, hfON]
  obtain ⟨hcsr', hframe⟩ := contractCSR_finish hIu hu_eq
  exact ⟨hcsr', hframe, by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rP_eq],
    by wram_simp [hIu.rT_eq]⟩

end ContractCSR

end Papers.arxiv_2608_30945.RAM.Ops

end
