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
import Papers.arxiv_2608_30945.RAM.Ops.RemoveTerminal

/-!
# State-array compaction and partition update helpers for `RoundAndRemove`

This file provides three structured word-RAM helper routines composed by `RoundAndRemove.lean`:

* `compactTermsCode`: compacts `terminals` and `capPtr` in place skipping all `t ∈ D` (given a
  `0/1` flag array at `rFlag`), clears `isTerm[t] := 0` for removed terminals, and updates `hdrK`
  in `16 * k + 21` instructions.
* `compactAliveCode`: compacts `alive` in place skipping all `v ∈ xs` (given a `0/1` flag array at
  `rFlag`), clears `isAlive[v] := 0` for removed vertices, and updates `hdrAliveLen` in
  `12 * |alive| + 18` instructions.
* `updatePartCode`: sets `part[tD] := tD` and for each `(p, t) ∈ M` sets `part[t] := t` and
  `part[p] := t`, in `11 * |M| + 9` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Routine 1: `compactTermsCode` -/

namespace CompactTermsReg
/-- State header address `st`. -/
abbrev rSt : Fin 13 := ⟨0, by decide⟩
/-- Base address of `0/1` flag array for `D` (`n` words). -/
abbrev rFlag : Fin 13 := ⟨1, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 13 := ⟨2, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 13 := ⟨3, by decide⟩
/-- Old terminal count `k`. -/
abbrev rK : Fin 13 := ⟨4, by decide⟩
/-- Base address `termBase st n`. -/
abbrev rTPtr : Fin 13 := ⟨5, by decide⟩
/-- Base address `isTermBase st n`. -/
abbrev rIsTPtr : Fin 13 := ⟨6, by decide⟩
/-- Base address `capPtrBase st n`. -/
abbrev rCPtr : Fin 13 := ⟨7, by decide⟩
/-- Read index `i`. -/
abbrev rRead : Fin 13 := ⟨8, by decide⟩
/-- Write index `w`. -/
abbrev rWrite : Fin 13 := ⟨9, by decide⟩
/-- Current terminal `t = term[i]`. -/
abbrev rT : Fin 13 := ⟨10, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 13 := ⟨11, by decide⟩
/-- Scratch value register. -/
abbrev rTmp : Fin 13 := ⟨12, by decide⟩
end CompactTermsReg

section CompactTerms
open CompactTermsReg

/-- Loop body of `compactTermsCode`: keeps `(term[i], capPtr[i])` iff `flag[term[i]] ≠ 1`. -/
@[expose] def compactTermsBody : Code .standard 13 :=
  ram[
    rAddr ← rTPtr + rRead;
    rT ← *rAddr;
    rAddr ← rFlag + rT;
    rTmp ← *rAddr;
    if rTmp = rOne then [
      rAddr ← rIsTPtr + rT;
      *rAddr ← rZero;
      rRead ← rRead + rOne
    ] else [
      rAddr ← rTPtr + rWrite;
      *rAddr ← rT;
      rAddr ← rCPtr + rRead;
      rTmp ← *rAddr;
      rAddr ← rCPtr + rWrite;
      *rAddr ← rTmp;
      rWrite ← rWrite + rOne;
      rRead ← rRead + rOne
    ]
  ]

/-- Compacts `terminals` and `capPtr` skipping terminals marked `1` in `rFlag`, clears `isTerm`
for removed terminals, and updates `hdrK`. -/
@[expose] def compactTermsCode : Code .standard 13 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTmp ← #5;
    rAddr ← rSt + rTmp;
    rK ← *rAddr;
    rTmp ← #6;
    rAddr ← rSt + rTmp;
    rTPtr ← *rAddr;
    rTmp ← #7;
    rAddr ← rSt + rTmp;
    rIsTPtr ← *rAddr;
    rTmp ← #8;
    rAddr ← rSt + rTmp;
    rCPtr ← *rAddr;
    rRead ← #0;
    rWrite ← #0;
    while rRead < rK do [ ⟪compactTermsBody⟫ ];
    rTmp ← #5;
    rAddr ← rSt + rTmp;
    *rAddr ← rWrite
  ]

/-- `compactTermsCode` is `rand`-free. -/
theorem isRandFree_compactTermsCode : compactTermsCode.IsRandFree := by decide +kernel

/-- Loop invariant for `compactTermsCode`. -/
private structure CompactTermsInv (mem0 : ℕ → ℕ) (st ℓ capE fr flagPtr : ℕ)
    (S : Algorithm.GLWState) (D : List ℕ) (d : Data 13) : Prop where
  rSt_eq : d.regs rSt = st
  rFlag_eq : d.regs rFlag = flagPtr
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rK_eq : d.regs rK = S.terminals.length
  rTPtr_eq : d.regs rTPtr = termBase st S.adj.length
  rIsTPtr_eq : d.regs rIsTPtr = isTermBase st S.adj.length
  rCPtr_eq : d.regs rCPtr = capPtrBase st S.adj.length
  rRead_le : d.regs rRead ≤ S.terminals.length
  rWrite_eq : d.regs rWrite =
    (((S.terminals.zip S.capacities).take (d.regs rRead)).filter (·.1 ∉ D)).length
  written_term : Block.HoldsList (termBase st S.adj.length)
    ((((S.terminals.zip S.capacities).take (d.regs rRead)).filter (·.1 ∉ D)).map Prod.fst) d.mem
  written_cap : ∀ j (hj : j <
      (((S.terminals.zip S.capacities).take (d.regs rRead)).filter (·.1 ∉ D)).length),
    let c := ((((S.terminals.zip S.capacities).take (d.regs rRead)).filter (·.1 ∉ D))[j]'hj).2
    HoldsNum mem0 (d.mem (capPtrBase st S.adj.length + j)) ℓ c ∧
      NumOutsideState (d.mem (capPtrBase st S.adj.length + j)) (encodeNum ℓ c).length
        st (stateEnd st S.adj.length capE) fr
  unread_term : ∀ j, d.regs rRead ≤ j → (hj : j < S.terminals.length) →
    d.mem (termBase st S.adj.length + j) = S.terminals[j]
  unread_cap : ∀ j, d.regs rRead ≤ j → j < S.terminals.length →
    d.mem (capPtrBase st S.adj.length + j) = mem0 (capPtrBase st S.adj.length + j)
  is_term_eq : ∀ v < S.adj.length, d.mem (isTermBase st S.adj.length + v) =
    if v ∈ S.terminals ∧ ¬(v ∈ S.terminals.take (d.regs rRead) ∧ v ∈ D) then 1 else 0
  mem_out : ∀ a,
    ¬(termBase st S.adj.length ≤ a ∧ a < termBase st S.adj.length + S.terminals.length) →
    ¬(isTermBase st S.adj.length ≤ a ∧ a < isTermBase st S.adj.length + S.adj.length) →
    ¬(capPtrBase st S.adj.length ≤ a ∧ a < capPtrBase st S.adj.length + S.terminals.length) →
    d.mem a = mem0 a

/-- Helper: `take (i + 1)` on `zip` when `ts.length = cs.length`. -/
private theorem take_succ_zip {ts cs : List ℕ} {i : ℕ} (hlen : ts.length = cs.length)
    (hi : i < ts.length) :
    (ts.zip cs).take (i + 1) = (ts.zip cs).take i ++ [(ts[i], cs[i]'(by omega))] := by
  have hzlen : i < (ts.zip cs).length := by rw [List.length_zip]; omega
  rw [List.take_succ_eq_append_getElem hzlen, List.getElem_zip]

/-- Helper: memory invariants of `compactTerms_drop_inv` after clearing `isTerm[t] := 0`. -/
private theorem compactTerms_drop_mem {mem0 : ℕ → ℕ} {st ℓ capE fr flagPtr i : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 13}
    (hwf : StateWellFormed S) (hI : CompactTermsInv mem0 st ℓ capE fr flagPtr S D d)
    (hi : d.regs rRead = i) (hilt : i < S.terminals.length) (htD : S.terminals[i] ∈ D)
    (hfilt : ((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D) =
      ((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D)) :
    let m' := Function.update d.mem (isTermBase st S.adj.length + S.terminals[i]) 0
    Block.HoldsList (termBase st S.adj.length)
      ((((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D)).map Prod.fst) m' ∧
    (∀ j (hj : j < (((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D)).length),
      let c := ((((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D))[j]'hj).2
      HoldsNum mem0 (m' (capPtrBase st S.adj.length + j)) ℓ c ∧
        NumOutsideState (m' (capPtrBase st S.adj.length + j)) (encodeNum ℓ c).length
          st (stateEnd st S.adj.length capE) fr) ∧
    (∀ j, i + 1 ≤ j → (hj : j < S.terminals.length) →
      m' (termBase st S.adj.length + j) = S.terminals[j]) ∧
    (∀ j, i + 1 ≤ j → j < S.terminals.length →
      m' (capPtrBase st S.adj.length + j) = mem0 (capPtrBase st S.adj.length + j)) ∧
    (∀ v < S.adj.length, m' (isTermBase st S.adj.length + v) =
      if v ∈ S.terminals ∧ ¬(v ∈ S.terminals.take (i + 1) ∧ v ∈ D) then 1 else 0) ∧
    (∀ a,
      ¬(termBase st S.adj.length ≤ a ∧ a < termBase st S.adj.length + S.terminals.length) →
      ¬(isTermBase st S.adj.length ≤ a ∧ a < isTermBase st S.adj.length + S.adj.length) →
      ¬(capPtrBase st S.adj.length ≤ a ∧ a < capPtrBase st S.adj.length + S.terminals.length) →
      m' a = mem0 a) := by
  have hTLen := hwf.terminals_length_le
  have ht_lt : S.terminals[i] < S.adj.length := hwf.terminals_lt _ (List.getElem_mem hilt)
  have hle_w : (((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D)).length ≤
      S.terminals.length := Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans (List.length_take_le _ _) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfilt]
    exact (hi ▸ hI.written_term).frame fun a ha1 ha2 => Function.update_of_ne (by
      rw [List.length_map] at ha2; dsimp only [termBase, isTermBase] at ha1 ha2 ⊢; omega) _ _
  · intro j hj
    have hj' : j < (((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D)).length := by
      rwa [← hfilt]
    rw [Function.update_of_ne (by dsimp only [capPtrBase, isTermBase]; omega)]
    simpa only [hfilt, hi] using hI.written_cap j (hi.symm ▸ hj')
  · intro j hj hjlt
    rw [Function.update_of_ne (by dsimp only [termBase, isTermBase]; omega)]
    exact hI.unread_term j (by omega) hjlt
  · intro j hj hjlt
    rw [Function.update_of_ne (by dsimp only [capPtrBase, isTermBase]; omega)]
    exact hI.unread_cap j (by omega) hjlt
  · intro v hv
    by_cases hvt : v = S.terminals[i]
    · subst hvt
      simp only [Function.update_self, List.take_succ_eq_append_getElem hilt, List.mem_append,
        List.mem_singleton, htD, List.getElem_mem hilt, or_true, and_self, not_true_eq_false,
        and_false, ↓reduceIte]
    · rw [Function.update_of_ne (by omega)]
      simp only [List.take_succ_eq_append_getElem hilt, List.mem_append, List.mem_singleton,
        hvt, or_false]
      simpa only [hi] using hI.is_term_eq v hv
  · intro a h1 h2 h3
    rw [Function.update_of_ne (fun heq => h2 ⟨by omega, by omega⟩)]
    exact hI.mem_out a h1 h2 h3

/-- Helper: one iteration of `compactTermsBody` when `t ∈ D` (drop terminal `t`). -/
private theorem compactTerms_drop_inv {mem0 : ℕ → ℕ} {st ℓ capE fr flagPtr i : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 13}
    (hwf : StateWellFormed S) (hI : CompactTermsInv mem0 st ℓ capE fr flagPtr S D d)
    (hi : d.regs rRead = i) (hilt : i < S.terminals.length) (htD : S.terminals[i] ∈ D) :
    let t := S.terminals[i]
    let d' := ((((((d.set rAddr (termBase st S.adj.length + i)).set rT t).set rAddr (flagPtr + t)
      ).set rTmp 1).set rAddr (isTermBase st S.adj.length + t)).write
      (isTermBase st S.adj.length + t) 0).set rRead (i + 1)
    CompactTermsInv mem0 st ℓ capE fr flagPtr S D d' := by
  have hfilt : ((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D) =
      ((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D) := by
    rw [take_succ_zip hwf.capacities_len.symm hilt, List.filter_append, List.filter_cons,
      List.filter_nil]
    simp only [htD, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  obtain ⟨hwt, hwc, hut, huc, hist, hout⟩ := compactTerms_drop_mem hwf hI hi hilt htD hfilt
  exact ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rZero_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rK_eq], by wram_simp [hI.rTPtr_eq],
    by wram_simp [hI.rIsTPtr_eq], by wram_simp [hI.rCPtr_eq], by wram_simp; omega,
    by wram_simp [hfilt, hI.rWrite_eq, hi], by wram_simp; exact hwt,
    fun j hj => by wram_simp at hj ⊢; exact hwc j hj,
    fun j hj hjlt => by wram_simp at hj ⊢; exact hut j hj hjlt,
    fun j hj hjlt => by wram_simp at hj ⊢; exact huc j hj hjlt,
    fun v hv => by wram_simp; exact hist v hv,
    fun a h1 h2 h3 => by wram_simp; exact hout a h1 h2 h3⟩

/-- Helper: written `terminals` and `capPtr` entries after keeping `(S.terminals[i], c)` in
`compactTermsBody`. -/
private theorem compactTerms_keep_written {mem0 : ℕ → ℕ} {st ℓ capE fr flagPtr i : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 13}
    (hwf : StateWellFormed S)
    (hCap : ∀ j (hj : j < S.capacities.length),
      HoldsNum mem0 (mem0 (capPtrBase st S.adj.length + j)) ℓ S.capacities[j] ∧
      NumOutsideState (mem0 (capPtrBase st S.adj.length + j))
        (encodeNum ℓ S.capacities[j]).length st (stateEnd st S.adj.length capE) fr)
    (hI : CompactTermsInv mem0 st ℓ capE fr flagPtr S D d)
    (hi : d.regs rRead = i) (hilt : i < S.terminals.length)
    (hfilt : ((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D) =
      ((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D) ++
        [(S.terminals[i], S.capacities[i]'(hwf.capacities_len.symm ▸ hilt))]) :
    let m' := Function.update
      (Function.update d.mem (termBase st S.adj.length + d.regs rWrite) S.terminals[i])
      (capPtrBase st S.adj.length + d.regs rWrite) (mem0 (capPtrBase st S.adj.length + i))
    Block.HoldsList (termBase st S.adj.length)
      ((((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D)).map Prod.fst) m' ∧
    (∀ j (hj : j < (((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D)).length),
      let c := ((((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D))[j]'hj).2
      HoldsNum mem0 (m' (capPtrBase st S.adj.length + j)) ℓ c ∧
        NumOutsideState (m' (capPtrBase st S.adj.length + j)) (encodeNum ℓ c).length
          st (stateEnd st S.adj.length capE) fr) := by
  have hTLen := hwf.terminals_length_le
  have hw_le : d.regs rWrite ≤ i := by
    rw [hI.rWrite_eq, hi]; exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hwr_eq : d.regs rWrite = (((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D)).length :=
    by rw [hI.rWrite_eq, hi]
  refine ⟨?_, ?_⟩
  · rw [hfilt, List.map_append, List.map_singleton]
    have hprev := (hi ▸ hI.written_term).append_one S.terminals[i]
    rw [List.length_map, ← hwr_eq] at hprev
    exact hprev.frame fun a ha1 ha2 => Function.update_of_ne (by
      rw [List.length_append, List.length_singleton, List.length_map, ← hwr_eq] at ha2
      dsimp only [termBase, capPtrBase] at ha1 ha2 ⊢; omega) _ _
  · intro j hj
    have hlen_f : (((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D)).length =
        d.regs rWrite + 1 := by
      rw [hfilt, List.length_append, List.length_singleton, ← hwr_eq]
    by_cases hjw : j = d.regs rWrite
    · subst hjw
      rw [Function.update_self]
      have hget : ((((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D))[d.regs rWrite]'
          hj).2 = S.capacities[i]'(hwf.capacities_len.symm ▸ hilt) := by
        simp only [hfilt, List.getElem_append_right (Nat.le_of_eq hwr_eq.symm),
          Nat.sub_eq_zero_of_le (Nat.le_of_eq hwr_eq), List.getElem_singleton]
      rw [hget]
      exact hCap i (hwf.capacities_len.symm ▸ hilt)
    · have hj_lt : j < (((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D)).length := by omega
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by dsimp only [capPtrBase, termBase]; omega)]
      have hget : ((((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D))[j]'hj).2 =
          ((((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D))[j]'hj_lt).2 := by
        simp only [hfilt, List.getElem_append_left hj_lt]
      rw [hget]
      simpa only [hi] using hI.written_cap j (hi.symm ▸ hj_lt)

/-- Helper: unread, `isTerm`, and frame invariants after keeping `(S.terminals[i], c)` in
`compactTermsBody`. -/
private theorem compactTerms_keep_rest {mem0 : ℕ → ℕ} {st ℓ capE fr flagPtr i : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 13}
    (hwf : StateWellFormed S) (hI : CompactTermsInv mem0 st ℓ capE fr flagPtr S D d)
    (hi : d.regs rRead = i) (hilt : i < S.terminals.length) (htnD : S.terminals[i] ∉ D) :
    let m' := Function.update
      (Function.update d.mem (termBase st S.adj.length + d.regs rWrite) S.terminals[i])
      (capPtrBase st S.adj.length + d.regs rWrite) (mem0 (capPtrBase st S.adj.length + i))
    (∀ j, i + 1 ≤ j → (hj : j < S.terminals.length) →
      m' (termBase st S.adj.length + j) = S.terminals[j]) ∧
    (∀ j, i + 1 ≤ j → j < S.terminals.length →
      m' (capPtrBase st S.adj.length + j) = mem0 (capPtrBase st S.adj.length + j)) ∧
    (∀ v < S.adj.length, m' (isTermBase st S.adj.length + v) =
      if v ∈ S.terminals ∧ ¬(v ∈ S.terminals.take (i + 1) ∧ v ∈ D) then 1 else 0) ∧
    (∀ a,
      ¬(termBase st S.adj.length ≤ a ∧ a < termBase st S.adj.length + S.terminals.length) →
      ¬(isTermBase st S.adj.length ≤ a ∧ a < isTermBase st S.adj.length + S.adj.length) →
      ¬(capPtrBase st S.adj.length ≤ a ∧ a < capPtrBase st S.adj.length + S.terminals.length) →
      m' a = mem0 a) := by
  have hTLen := hwf.terminals_length_le
  have hw_le : d.regs rWrite ≤ i := by
    rw [hI.rWrite_eq, hi]; exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hjlt
    rw [Function.update_of_ne (by dsimp only [termBase, capPtrBase]; omega),
      Function.update_of_ne (by omega)]
    exact hI.unread_term j (by omega) hjlt
  · intro j hj hjlt
    rw [Function.update_of_ne (by omega),
      Function.update_of_ne (by dsimp only [capPtrBase, termBase]; omega)]
    exact hI.unread_cap j (by omega) hjlt
  · intro v hv
    rw [Function.update_of_ne (by dsimp only [isTermBase, capPtrBase]; omega),
      Function.update_of_ne (by dsimp only [isTermBase, termBase]; omega)]
    have hiff : (v ∈ S.terminals ∧ ¬(v ∈ S.terminals.take (i + 1) ∧ v ∈ D)) ↔
        (v ∈ S.terminals ∧ ¬(v ∈ S.terminals.take i ∧ v ∈ D)) := by
      rw [List.take_succ_eq_append_getElem hilt, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨hm, hn⟩ => ⟨hm, fun ⟨h1, h2⟩ => hn ⟨Or.inl h1, h2⟩⟩,
        fun ⟨hm, hn⟩ => ⟨hm, fun ⟨h1, h2⟩ =>
          h1.elim (fun h => hn ⟨h, h2⟩) (fun h => htnD (h ▸ h2))⟩⟩
    simp only [hiff]
    simpa only [hi] using hI.is_term_eq v hv
  · intro a h1 h2 h3
    rw [Function.update_of_ne (fun heq => h3 ⟨by omega, by omega⟩),
      Function.update_of_ne (fun heq => h1 ⟨by omega, by omega⟩)]
    exact hI.mem_out a h1 h2 h3

/-- Helper: one iteration of `compactTermsBody` when `t ∉ D` (keep `(t, c)`). -/
private theorem compactTerms_keep_inv {mem0 : ℕ → ℕ} {st ℓ capE fr flagPtr i : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 13}
    (hwf : StateWellFormed S)
    (hCap : ∀ j (hj : j < S.capacities.length),
      HoldsNum mem0 (mem0 (capPtrBase st S.adj.length + j)) ℓ S.capacities[j] ∧
      NumOutsideState (mem0 (capPtrBase st S.adj.length + j))
        (encodeNum ℓ S.capacities[j]).length st (stateEnd st S.adj.length capE) fr)
    (hI : CompactTermsInv mem0 st ℓ capE fr flagPtr S D d)
    (hi : d.regs rRead = i) (hilt : i < S.terminals.length) (htnD : S.terminals[i] ∉ D) :
    let t := S.terminals[i]
    let wIdx := d.regs rWrite
    let cPtr := mem0 (capPtrBase st S.adj.length + i)
    let d1 := (((((d.set rAddr (termBase st S.adj.length + i)).set rT t).set rAddr (flagPtr + t)
      ).set rTmp 0).set rAddr (termBase st S.adj.length + wIdx)).write
      (termBase st S.adj.length + wIdx) t
    let d2 := ((((d1.set rAddr (capPtrBase st S.adj.length + i)).set rTmp cPtr).set rAddr
      (capPtrBase st S.adj.length + wIdx)).write (capPtrBase st S.adj.length + wIdx) cPtr).set
      rWrite (wIdx + 1)
    CompactTermsInv mem0 st ℓ capE fr flagPtr S D (d2.set rRead (i + 1)) := by
  have hfilt : ((S.terminals.zip S.capacities).take (i + 1)).filter (·.1 ∉ D) =
      ((S.terminals.zip S.capacities).take i).filter (·.1 ∉ D) ++
        [(S.terminals[i], S.capacities[i]'(hwf.capacities_len.symm ▸ hilt))] := by
    rw [take_succ_zip hwf.capacities_len.symm hilt, List.filter_append, List.filter_cons,
      List.filter_nil]
    simp only [htnD, not_false_eq_true, decide_true, ↓reduceIte]
  obtain ⟨hwt, hwc⟩ := compactTerms_keep_written hwf hCap hI hi hilt hfilt
  obtain ⟨hut, huc, hist, hout⟩ := compactTerms_keep_rest hwf hI hi hilt htnD
  exact ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rZero_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rK_eq], by wram_simp [hI.rTPtr_eq],
    by wram_simp [hI.rIsTPtr_eq], by wram_simp [hI.rCPtr_eq], by wram_simp; omega,
    by wram_simp [hfilt, List.length_append, List.length_singleton, hI.rWrite_eq, hi],
    by wram_simp; exact hwt, fun j hj => by wram_simp at hj ⊢; exact hwc j hj,
    fun j hj hjlt => by wram_simp at hj ⊢; exact hut j hj hjlt,
    fun j hj hjlt => by wram_simp at hj ⊢; exact huc j hj hjlt,
    fun v hv => by wram_simp; exact hist v hv,
    fun a h1 h2 h3 => by wram_simp; exact hout a h1 h2 h3⟩

/-- One iteration of `compactTermsBody`. -/
private theorem compactTermsBody_step {mem0 : ℕ → ℕ} {w st ℓ capE fr flagPtr : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ}
    (hwf : StateWellFormed S)
    (hCap : ∀ j (hj : j < S.capacities.length),
      HoldsNum mem0 (mem0 (capPtrBase st S.adj.length + j)) ℓ S.capacities[j] ∧
      NumOutsideState (mem0 (capPtrBase st S.adj.length + j))
        (encodeNum ℓ S.capacities[j]).length st (stateEnd st S.adj.length capE) fr)
    (hflag : ∀ v < S.adj.length, mem0 (flagPtr + v) = if v ∈ D then 1 else 0)
    (hdisj : flagPtr + S.adj.length ≤ st ∨ stateEnd st S.adj.length capE ≤ flagPtr)
    (hfitSt : Fits w (stateEnd st S.adj.length capE))
    (hfitFlag : Fits w (flagPtr + S.adj.length))
    {d : Data 13} (hI : CompactTermsInv mem0 st ℓ capE fr flagPtr S D d)
    (hc : (Cond.lt rRead rK).Holds d) :
    ∃ z, ExecWithin w compactTermsBody d z 14 ∧
      CompactTermsInv mem0 st ℓ capE fr flagPtr S D z ∧
      S.terminals.length - z.regs rRead < S.terminals.length - d.regs rRead := by
  have hilt : d.regs rRead < S.terminals.length := by
    simpa only [Cond.holds_lt, hI.rK_eq] using hc
  set i := d.regs rRead with hi
  have hTLen := hwf.terminals_length_le
  have ht_lt : S.terminals[i] < S.adj.length := hwf.terminals_lt _ (List.getElem_mem hilt)
  have hw_le : d.regs rWrite ≤ i := by
    rw [hI.rWrite_eq, ← hi]
    exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hmem_t : d.mem (termBase st S.adj.length + i) = S.terminals[i] :=
    hI.unread_term i (le_refl _) hilt
  have hmem_fl : d.mem (flagPtr + S.terminals[i]) = if S.terminals[i] ∈ D then 1 else 0 := by
    rw [hI.mem_out _
      (by dsimp only [termBase, stateEnd] at hdisj ⊢; rcases hdisj with h1 | h2 <;> omega)
      (by dsimp only [isTermBase, stateEnd] at hdisj ⊢; rcases hdisj with h1 | h2 <;> omega)
      (by dsimp only [capPtrBase, stateEnd] at hdisj ⊢; rcases hdisj with h1 | h2 <;> omega)]
    exact hflag _ ht_lt
  have hmem_c : d.mem (capPtrBase st S.adj.length + i) = mem0 (capPtrBase st S.adj.length + i) :=
    hI.unread_cap i (le_refl _) hilt
  have hne_ct : capPtrBase st S.adj.length + i ≠ termBase st S.adj.length + d.regs rWrite := by
    dsimp only [capPtrBase, termBase]; omega
  have hfTR : Fits w (termBase st S.adj.length + i) :=
    hfitSt.of_le (by dsimp only [termBase, stateEnd]; omega)
  have hfTW : Fits w (termBase st S.adj.length + d.regs rWrite) :=
    hfitSt.of_le (by dsimp only [termBase, stateEnd]; omega)
  have hfIsT : Fits w (isTermBase st S.adj.length + S.terminals[i]) :=
    hfitSt.of_le (by dsimp only [isTermBase, stateEnd]; omega)
  have hfCR : Fits w (capPtrBase st S.adj.length + i) :=
    hfitSt.of_le (by dsimp only [capPtrBase, stateEnd]; omega)
  have hfCW : Fits w (capPtrBase st S.adj.length + d.regs rWrite) :=
    hfitSt.of_le (by dsimp only [capPtrBase, stateEnd]; omega)
  have hfFl : Fits w (flagPtr + S.terminals[i]) := hfitFlag.of_le (by omega)
  have hfI1 : Fits w (i + 1) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfW1 : Fits w (d.regs rWrite + 1) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold compactTermsBody
  wram_exec [hI.rSt_eq, hI.rFlag_eq, hI.rZero_eq, hI.rOne_eq, hI.rK_eq, hI.rTPtr_eq,
    hI.rIsTPtr_eq, hI.rCPtr_eq, hi.symm, hmem_t, hmem_fl, hne_ct, hmem_c,
    hfTR, hfTW, hfIsT, hfCR, hfCW, hfFl, hfI1, hfW1]
  · have htD : S.terminals[i] ∈ D := by by_contra h; simp only [h, ↓reduceIte] at *; omega
    refine ⟨?_, by wram_simp; omega⟩
    simpa only [htD, ↓reduceIte] using compactTerms_drop_inv hwf hI hi.symm hilt htD
  · have htnD : S.terminals[i] ∉ D := fun h => by simp only [h, ↓reduceIte] at *; contradiction
    refine ⟨?_, by wram_simp; omega⟩
    simpa only [htnD, ↓reduceIte] using compactTerms_keep_inv hwf hCap hI hi.symm hilt htnD

/-- Helper: membership equivalence for `isTerm` after `compactTermsCode`. -/
private theorem compactTerms_mem_kept_iff {S : Algorithm.GLWState} {D : List ℕ}
    (hwf : StateWellFormed S) (v : ℕ) :
    (v ∈ S.terminals ∧ ¬(v ∈ S.terminals ∧ v ∈ D)) ↔
      v ∈ ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst := by
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · intro ⟨hm, hnot⟩
    have hidx : S.terminals.idxOf v < S.terminals.length := List.idxOf_lt_length_of_mem hm
    refine ⟨v, S.capacities[S.terminals.idxOf v]'(hwf.capacities_len.symm ▸ hidx),
      ⟨?_, fun hD => hnot ⟨hm, hD⟩⟩, rfl⟩
    have hmem := List.getElem_mem (l := S.terminals.zip S.capacities) (n := S.terminals.idxOf v)
      (by rw [List.length_zip, hwf.capacities_len, Nat.min_self]; exact hidx)
    simpa only [List.getElem_zip, List.getElem_idxOf hidx] using hmem
  · rintro ⟨a, b, ⟨hmem, hnot⟩, rfl⟩
    exact ⟨(List.of_mem_zip hmem).left, fun ⟨_, hD⟩ => hnot hD⟩

/-- Helper: post-loop assembly for `compactTermsCode` after writing `hdrK := kept.length`. -/
private theorem compactTerms_post {mem0 : ℕ → ℕ} {st ℓ capE fr flagPtr : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {u : Data 13}
    (hwf : StateWellFormed S) (hIu : CompactTermsInv mem0 st ℓ capE fr flagPtr S D u)
    (hread_eq : u.regs rRead = S.terminals.length) :
    let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
    let m' := Function.update u.mem (st + 5) kept.length
    m' (st + hdrK) = kept.length ∧
    Block.HoldsList (termBase st S.adj.length) (kept.map Prod.fst) m' ∧
    (∀ j (hj : j < kept.length),
      HoldsNum mem0 (m' (capPtrBase st S.adj.length + j)) ℓ (kept[j]'hj).2 ∧
      NumOutsideState (m' (capPtrBase st S.adj.length + j))
        (encodeNum ℓ (kept[j]'hj).2).length st (stateEnd st S.adj.length capE) fr) ∧
    (∀ v < S.adj.length, m' (isTermBase st S.adj.length + v) =
      if v ∈ kept.map Prod.fst then 1 else 0) ∧
    (∀ a, a ≠ st + hdrK →
      ¬(termBase st S.adj.length ≤ a ∧ a < termBase st S.adj.length + S.terminals.length) →
      ¬(isTermBase st S.adj.length ≤ a ∧ a < isTermBase st S.adj.length + S.adj.length) →
      ¬(capPtrBase st S.adj.length ≤ a ∧ a < capPtrBase st S.adj.length + S.terminals.length) →
      m' a = mem0 a) := by
  have htake_zip : (S.terminals.zip S.capacities).take (u.regs rRead) =
      S.terminals.zip S.capacities := by
    rw [hread_eq, List.take_of_length_le (by rw [List.length_zip, hwf.capacities_len]; omega)]
  refine ⟨by dsimp only [hdrK]; exact Function.update_self _ _ _, ?_, ?_, ?_, ?_⟩
  · have hwr := hIu.written_term
    rw [htake_zip] at hwr
    exact hwr.frame fun a ha1 _ =>
      Function.update_of_ne (by dsimp only [termBase] at ha1; omega) _ _
  · intro j hj
    rw [Function.update_of_ne (by dsimp only [capPtrBase]; omega)]
    simpa only [htake_zip] using hIu.written_cap j (htake_zip.symm ▸ hj)
  · intro v hv
    rw [Function.update_of_ne (by dsimp only [isTermBase]; omega)]
    have hist := hIu.is_term_eq v hv
    rw [hread_eq, List.take_length] at hist
    rw [hist]
    simp only [compactTerms_mem_kept_iff hwf v]
  · intro a hneK h1 h2 h3
    rw [Function.update_of_ne (by dsimp only [hdrK] at hneK; exact hneK)]
    exact hIu.mem_out a h1 h2 h3

/-- Postcondition of `compactTermsCode`: `hdrK`, `terminals`, `capPtr`, and `isTerm` are compacted
skipping `D`, all other memory is unchanged, and `rSt`/`rFlag` are preserved. -/
structure CompactTermsPost (st ℓ capE fr flagPtr : ℕ) (S : Algorithm.GLWState) (D : List ℕ)
    (mem₀ : ℕ → ℕ) (y : Data 13) : Prop where
  /-- Header terminal count `hdrK` equals `kept.length`. -/
  hdr_k_eq : y.mem (st + hdrK) = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length
  /-- Terminal array holds `kept.map Prod.fst`. -/
  holds_terms : Block.HoldsList (termBase st S.adj.length)
    (((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst) y.mem
  /-- Each kept capacity pointer holds its encoded capacity outside the state region. -/
  holds_caps : ∀ j (hj : j < ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length),
    HoldsNum mem₀ (y.mem (capPtrBase st S.adj.length + j)) ℓ
      (((S.terminals.zip S.capacities).filter (·.1 ∉ D))[j]'hj).2 ∧
    NumOutsideState (y.mem (capPtrBase st S.adj.length + j))
      (encodeNum ℓ (((S.terminals.zip S.capacities).filter (·.1 ∉ D))[j]'hj).2).length
      st (stateEnd st S.adj.length capE) fr
  /-- `isTerm` bitmap reflects membership in `kept.map Prod.fst`. -/
  is_term_eq : ∀ v < S.adj.length, y.mem (isTermBase st S.adj.length + v) =
    if v ∈ ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst then 1 else 0
  /-- Memory outside `hdrK`, `terminals`, `isTerm`, and `capPtr` is unchanged. -/
  mem_out : ∀ a, a ≠ st + hdrK →
    ¬(termBase st S.adj.length ≤ a ∧ a < termBase st S.adj.length + S.terminals.length) →
    ¬(isTermBase st S.adj.length ≤ a ∧ a < isTermBase st S.adj.length + S.adj.length) →
    ¬(capPtrBase st S.adj.length ≤ a ∧ a < capPtrBase st S.adj.length + S.terminals.length) →
    y.mem a = mem₀ a
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Flag pointer register `rFlag` is preserved. -/
  regs_rFlag_eq : y.regs rFlag = flagPtr

/-- Specification of `compactTermsCode`: compacts `terminals` and `capPtr` skipping `D`, clears
`isTerm` for `t ∈ D`, and writes `kept.length` to `hdrK` in `16 * k + 21` instructions. -/
theorem compactTermsCode_spec {w st ℓ capE fr flagPtr : ℕ} {S : Algorithm.GLWState} {D : List ℕ}
    {s : Data 13} (hwf : StateWellFormed S)
    (hK : s.mem (st + hdrK) = S.terminals.length)
    (hTermPtr : s.mem (st + hdrTermPtr) = termBase st S.adj.length)
    (hIsTermPtr : s.mem (st + hdrIsTermPtr) = isTermBase st S.adj.length)
    (hCapPtr : s.mem (st + hdrCapPtr) = capPtrBase st S.adj.length)
    (hTerm : Block.HoldsList (termBase st S.adj.length) S.terminals s.mem)
    (hIsTerm : ∀ v < S.adj.length, s.mem (isTermBase st S.adj.length + v) =
      if v ∈ S.terminals then 1 else 0)
    (hCap : ∀ j (hj : j < S.capacities.length),
      HoldsNum s.mem (s.mem (capPtrBase st S.adj.length + j)) ℓ S.capacities[j] ∧
      NumOutsideState (s.mem (capPtrBase st S.adj.length + j))
        (encodeNum ℓ S.capacities[j]).length st (stateEnd st S.adj.length capE) fr)
    (hflag : ∀ v < S.adj.length, s.mem (flagPtr + v) = if v ∈ D then 1 else 0)
    (hdisj : flagPtr + S.adj.length ≤ st ∨ stateEnd st S.adj.length capE ≤ flagPtr)
    (hfitSt : Fits w (stateEnd st S.adj.length capE))
    (hfitFlag : Fits w (flagPtr + S.adj.length))
    (hrSt : s.regs rSt = st) (hrFlag : s.regs rFlag = flagPtr) :
    ∃ y, ExecWithin w compactTermsCode s y (16 * S.terminals.length + 21) ∧
      CompactTermsPost st ℓ capE fr flagPtr S D s.mem y := by
  have hTLen := hwf.terminals_length_le
  have hf8 : Fits w 8 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf7 : Fits w 7 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf6 : Fits w 6 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf5 : Fits w 5 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf1 : Fits w 1 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf0 : Fits w 0 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa5 : Fits w (st + 5) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa6 : Fits w (st + 6) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa7 : Fits w (st + 7) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa8 : Fits w (st + 8) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold compactTermsCode
  wram_exec [hrSt, hrFlag, hK, hTermPtr, hIsTermPtr, hCapPtr, hf8, hf7, hf6, hf5, hf1, hf0,
    hfa5, hfa6, hfa7, hfa8]
  refine WP.name fun z hz => ?_
  have hIz : CompactTermsInv s.mem st ℓ capE fr flagPtr S D z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrFlag], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp [List.take_zero, List.filter_nil, List.length_nil],
      by wram_simp [List.take_zero, List.filter_nil, List.map_nil]; exact Block.holdsList_nil _ _,
      fun j hj => by wram_simp [List.take_zero, List.filter_nil, List.length_nil] at hj,
      fun j _ hj => hTerm.get j hj, fun _ _ _ => rfl, ?_, fun _ _ _ _ => rfl⟩
    intro v hv
    wram_simp [List.take_zero, List.not_mem_nil, false_and, not_false_eq_true, and_true]
    exact hIsTerm v hv
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_invariant (T := 14)
    (CompactTermsInv s.mem st ℓ capE fr flagPtr S D) (fun d => S.terminals.length - d.regs rRead)
    (fun d hI hc => compactTermsBody_step hwf hCap hflag hdisj hfitSt hfitFlag hI hc) hIz
  have hread_eq : u.regs rRead = S.terminals.length := by
    have hge : S.terminals.length ≤ u.regs rRead := by
      simpa only [Cond.holds_lt, hIu.rK_eq, not_lt] using hnc
    exact Nat.le_antisymm hIu.rRead_le hge
  have hzRead : z.regs rRead = 0 := by rw [hz]; wram_simp
  have htake_zip : (S.terminals.zip S.capacities).take (u.regs rRead) =
      S.terminals.zip S.capacities := by
    rw [hread_eq, List.take_of_length_le (by rw [List.length_zip, hwf.capacities_len]; omega)]
  have huWrite : u.regs rWrite = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length := by
    rw [hIu.rWrite_eq, htake_zip]
  obtain ⟨hK', hTerm', hCap', hIsT', _⟩ := compactTerms_post hwf hIu hread_eq
  refine WP.of_execWithin (huExec.mono (by rw [hzRead])) ?_
  wram_exec [hIu.rSt_eq, hIu.rFlag_eq, hf5, hfa5]
  exact ⟨by wram_simp [huWrite]; exact hK', by wram_simp [huWrite]; exact hTerm',
    fun j hj => by wram_simp [huWrite]; exact hCap' j hj,
    fun v hv => by wram_simp [huWrite]; exact hIsT' v hv,
    fun a hneK h1 h2 h3 => by
      have hne5 : a ≠ st + 5 := by dsimp only [hdrK] at hneK; exact hneK
      wram_simp [hne5]; exact hIu.mem_out a h1 h2 h3,
    by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rFlag_eq]⟩

end CompactTerms

/-! ## Routine 2: `compactAliveCode` -/

namespace CompactAliveReg
/-- State header address `st`. -/
abbrev rSt : Fin 12 := ⟨0, by decide⟩
/-- Base address of `0/1` flag array (`n` words). -/
abbrev rFlag : Fin 12 := ⟨1, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 12 := ⟨2, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 12 := ⟨3, by decide⟩
/-- Old `alive.length`. -/
abbrev rLen : Fin 12 := ⟨4, by decide⟩
/-- Base address `aliveBase st`. -/
abbrev rAPtr : Fin 12 := ⟨5, by decide⟩
/-- Base address `isAliveBase st n`. -/
abbrev rIsAPtr : Fin 12 := ⟨6, by decide⟩
/-- Read index `i`. -/
abbrev rRead : Fin 12 := ⟨7, by decide⟩
/-- Write index `w`. -/
abbrev rWrite : Fin 12 := ⟨8, by decide⟩
/-- Current vertex `v = alive[i]`. -/
abbrev rV : Fin 12 := ⟨9, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 12 := ⟨10, by decide⟩
/-- Scratch value register. -/
abbrev rTmp : Fin 12 := ⟨11, by decide⟩
end CompactAliveReg

section CompactAlive
open CompactAliveReg

/-- Loop body of `compactAliveCode`: keeps `alive[i]` iff `flag[alive[i]] ≠ 1`. -/
@[expose] def compactAliveBody : Code .standard 12 :=
  ram[
    rAddr ← rAPtr + rRead;
    rV ← *rAddr;
    rAddr ← rFlag + rV;
    rTmp ← *rAddr;
    if rTmp = rOne then [
      rAddr ← rIsAPtr + rV;
      *rAddr ← rZero;
      rRead ← rRead + rOne
    ] else [
      rAddr ← rAPtr + rWrite;
      *rAddr ← rV;
      rWrite ← rWrite + rOne;
      rRead ← rRead + rOne
    ]
  ]

/-- Compacts `alive` skipping vertices marked `1` in `rFlag`, clears `isAlive` for removed
vertices, and updates `hdrAliveLen`. -/
@[expose] def compactAliveCode : Code .standard 12 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTmp ← #2;
    rAddr ← rSt + rTmp;
    rLen ← *rAddr;
    rTmp ← #3;
    rAddr ← rSt + rTmp;
    rAPtr ← *rAddr;
    rTmp ← #4;
    rAddr ← rSt + rTmp;
    rIsAPtr ← *rAddr;
    rRead ← #0;
    rWrite ← #0;
    while rRead < rLen do [ ⟪compactAliveBody⟫ ];
    rTmp ← #2;
    rAddr ← rSt + rTmp;
    *rAddr ← rWrite
  ]

/-- `compactAliveCode` is `rand`-free. -/
theorem isRandFree_compactAliveCode : compactAliveCode.IsRandFree := by decide +kernel

/-- Loop invariant for `compactAliveCode`. -/
private structure CompactAliveInv (mem0 : ℕ → ℕ) (st n flagPtr : ℕ) (alive xs : List ℕ)
    (d : Data 12) : Prop where
  rSt_eq : d.regs rSt = st
  rFlag_eq : d.regs rFlag = flagPtr
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rLen_eq : d.regs rLen = alive.length
  rAPtr_eq : d.regs rAPtr = aliveBase st
  rIsAPtr_eq : d.regs rIsAPtr = isAliveBase st n
  rRead_le : d.regs rRead ≤ alive.length
  rWrite_eq : d.regs rWrite = ((alive.take (d.regs rRead)).filter (· ∉ xs)).length
  written : Block.HoldsList (aliveBase st) ((alive.take (d.regs rRead)).filter (· ∉ xs)) d.mem
  unread : ∀ j, d.regs rRead ≤ j → (hj : j < alive.length) →
    d.mem (aliveBase st + j) = alive[j]
  is_alive_eq : ∀ v < n, d.mem (isAliveBase st n + v) =
    if v ∈ alive ∧ ¬(v ∈ alive.take (d.regs rRead) ∧ v ∈ xs) then 1 else 0
  mem_out : ∀ a,
    ¬(aliveBase st ≤ a ∧ a < aliveBase st + alive.length) →
    ¬(isAliveBase st n ≤ a ∧ a < isAliveBase st n + n) → d.mem a = mem0 a

/-- Helper: `CompactAliveInv` after dropping `alive[i] ∈ xs`. -/
private theorem compactAlive_drop_inv {mem0 : ℕ → ℕ} {st n flagPtr i : ℕ} {alive xs : List ℕ}
    {d : Data 12} (halive_len : alive.length ≤ n)
    (hI : CompactAliveInv mem0 st n flagPtr alive xs d)
    (hi : d.regs rRead = i) (hilt : i < alive.length) (hv_lt : alive[i] < n)
    (hv_xs : alive[i] ∈ xs) :
    let v := alive[i]
    let d' := ((((((d.set rAddr (aliveBase st + i)).set rV v).set rAddr (flagPtr + v)).set
      rTmp 1).set rAddr (isAliveBase st n + v)).write (isAliveBase st n + v) 0).set rRead (i + 1)
    CompactAliveInv mem0 st n flagPtr alive xs d' := by
  have htake : alive.take (i + 1) = alive.take i ++ [alive[i]] :=
    List.take_succ_eq_append_getElem hilt
  have hfilt : (alive.take (i + 1)).filter (· ∉ xs) = (alive.take i).filter (· ∉ xs) := by
    rw [htake, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [hv_xs, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rZero_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rLen_eq], by wram_simp [hI.rAPtr_eq],
    by wram_simp [hI.rIsAPtr_eq], by wram_simp; omega,
    by wram_simp [hfilt, hI.rWrite_eq, hi], ?_, ?_, ?_, ?_⟩
  · wram_simp [hfilt]
    exact (hi ▸ hI.written).frame fun a ha1 ha2 => Function.update_of_ne (by
      have := Nat.le_trans (List.length_filter_le (· ∉ xs) (alive.take i))
        (List.length_take_le i alive)
      dsimp only [aliveBase, isAliveBase] at ha1 ha2 ⊢; omega) _ _
  · intro j hj hjlt
    wram_simp at hj
    have hne : aliveBase st + j ≠ isAliveBase st n + alive[i] := by
      dsimp only [aliveBase, isAliveBase]; omega
    wram_simp [hne]; exact hI.unread j (by omega) hjlt
  · intro v hv
    by_cases hvv : v = alive[i]
    · subst hvv
      wram_simp [htake, List.mem_append, List.mem_singleton, hv_xs, List.getElem_mem hilt,
        or_true, not_true_eq_false]
    · have hne : isAliveBase st n + v ≠ isAliveBase st n + alive[i] := by omega
      wram_simp [hne, htake, List.mem_append, List.mem_singleton, hvv, or_false]
      simpa only [hi] using hI.is_alive_eq v hv
  · intro a h1 h2
    have hne : a ≠ isAliveBase st n + alive[i] := fun heq => h2 ⟨by omega, by omega⟩
    wram_simp [hne]; exact hI.mem_out a h1 h2

/-- Helper: `CompactAliveInv` after keeping `alive[i] ∉ xs`. -/
private theorem compactAlive_keep_inv {mem0 : ℕ → ℕ} {st n flagPtr i : ℕ} {alive xs : List ℕ}
    {d : Data 12} (halive_len : alive.length ≤ n)
    (hI : CompactAliveInv mem0 st n flagPtr alive xs d)
    (hi : d.regs rRead = i) (hilt : i < alive.length) (hv_nxs : alive[i] ∉ xs) :
    let v := alive[i]
    let wIdx := d.regs rWrite
    let d' := (((((((d.set rAddr (aliveBase st + i)).set rV v).set rAddr (flagPtr + v)).set
      rTmp 0).set rAddr (aliveBase st + wIdx)).write (aliveBase st + wIdx) v).set
      rWrite (wIdx + 1)).set rRead (i + 1)
    CompactAliveInv mem0 st n flagPtr alive xs d' := by
  have hw_le : d.regs rWrite ≤ i := by
    rw [hI.rWrite_eq, hi]; exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have htake : alive.take (i + 1) = alive.take i ++ [alive[i]] :=
    List.take_succ_eq_append_getElem hilt
  have hfilt : (alive.take (i + 1)).filter (· ∉ xs) =
      (alive.take i).filter (· ∉ xs) ++ [alive[i]] := by
    rw [htake, List.filter_append, List.filter_cons, List.filter_nil]
    simp only [hv_nxs, not_false_eq_true, decide_true, ↓reduceIte]
  refine ⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rFlag_eq], by wram_simp [hI.rZero_eq],
    by wram_simp [hI.rOne_eq], by wram_simp [hI.rLen_eq], by wram_simp [hI.rAPtr_eq],
    by wram_simp [hI.rIsAPtr_eq], by wram_simp; omega,
    by wram_simp [hfilt, List.length_append, List.length_singleton, hI.rWrite_eq, hi],
    ?_, ?_, ?_, ?_⟩
  · wram_simp [hfilt]
    have hwr : d.regs rWrite = ((alive.take i).filter (· ∉ xs)).length := by rw [hI.rWrite_eq, hi]
    rw [hwr]; exact (hi ▸ hI.written).append_one alive[i]
  · intro j hj hjlt
    wram_simp at hj
    have hne : aliveBase st + j ≠ aliveBase st + d.regs rWrite := by omega
    wram_simp [hne]; exact hI.unread j (by omega) hjlt
  · intro v hv
    have hne : isAliveBase st n + v ≠ aliveBase st + d.regs rWrite := by
      dsimp only [aliveBase, isAliveBase]; omega
    wram_simp [hne]
    have hiff : (v ∈ alive ∧ ¬(v ∈ alive.take (i + 1) ∧ v ∈ xs)) ↔
        (v ∈ alive ∧ ¬(v ∈ alive.take i ∧ v ∈ xs)) := by
      rw [htake, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨hm, hn⟩ => ⟨hm, fun ⟨h1, h2⟩ => hn ⟨Or.inl h1, h2⟩⟩,
        fun ⟨hm, hn⟩ => ⟨hm, fun ⟨h1, h2⟩ => h1.elim (fun h => hn ⟨h, h2⟩)
          (fun h => hv_nxs (h ▸ h2))⟩⟩
    simp only [hiff]; simpa only [hi] using hI.is_alive_eq v hv
  · intro a h1 h2
    have hne : a ≠ aliveBase st + d.regs rWrite := fun heq => h1 ⟨by omega, by omega⟩
    wram_simp [hne]; exact hI.mem_out a h1 h2

/-- One iteration of `compactAliveBody`. -/
private theorem compactAliveBody_step {mem0 : ℕ → ℕ} {w st n capE flagPtr : ℕ}
    {alive xs : List ℕ} (halive_lt : ∀ x ∈ alive, x < n) (halive_len : alive.length ≤ n)
    (hflag : ∀ v < n, mem0 (flagPtr + v) = if v ∈ xs then 1 else 0)
    (hdisj : flagPtr + n ≤ st ∨ stateEnd st n capE ≤ flagPtr)
    (hfitSt : Fits w (stateEnd st n capE)) (hfitFlag : Fits w (flagPtr + n))
    {d : Data 12} (hI : CompactAliveInv mem0 st n flagPtr alive xs d)
    (hc : (Cond.lt rRead rLen).Holds d) :
    ∃ z, ExecWithin w compactAliveBody d z 10 ∧
      CompactAliveInv mem0 st n flagPtr alive xs z ∧
      alive.length - z.regs rRead < alive.length - d.regs rRead := by
  have hilt : d.regs rRead < alive.length := by
    simpa only [Cond.holds_lt, hI.rLen_eq] using hc
  set i := d.regs rRead with hi
  have hv_lt : alive[i] < n := halive_lt _ (List.getElem_mem hilt)
  have hw_le : d.regs rWrite ≤ i := by
    rw [hI.rWrite_eq, ← hi]
    exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hmem_v : d.mem (aliveBase st + i) = alive[i] := hI.unread i (le_refl _) hilt
  have hmem_fl : d.mem (flagPtr + alive[i]) = if alive[i] ∈ xs then 1 else 0 := by
    rw [hI.mem_out _
      (by dsimp only [aliveBase, stateEnd] at hdisj ⊢; rcases hdisj with h1 | h2 <;> omega)
      (by dsimp only [isAliveBase, stateEnd] at hdisj ⊢; rcases hdisj with h1 | h2 <;> omega)]
    exact hflag _ hv_lt
  have hfAR : Fits w (aliveBase st + i) := hfitSt.of_le (by dsimp only [aliveBase, stateEnd]; omega)
  have hfAW : Fits w (aliveBase st + d.regs rWrite) :=
    hfitSt.of_le (by dsimp only [aliveBase, stateEnd]; omega)
  have hfIsA : Fits w (isAliveBase st n + alive[i]) :=
    hfitSt.of_le (by dsimp only [isAliveBase, stateEnd]; omega)
  have hfFl : Fits w (flagPtr + alive[i]) := hfitFlag.of_le (by omega)
  have hfI1 : Fits w (i + 1) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfW1 : Fits w (d.regs rWrite + 1) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold compactAliveBody
  wram_exec [hI.rSt_eq, hI.rFlag_eq, hI.rZero_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq,
    hI.rIsAPtr_eq, hi.symm, hmem_v, hmem_fl, hfAR, hfAW, hfIsA, hfFl, hfI1, hfW1]
  · have hv_xs : alive[i] ∈ xs := by by_contra h; simp only [h, ↓reduceIte] at *; omega
    refine ⟨?_, by wram_simp; omega⟩
    simpa only [hv_xs, ↓reduceIte] using
      compactAlive_drop_inv halive_len hI hi.symm hilt hv_lt hv_xs
  · have hv_nxs : alive[i] ∉ xs := fun h => by simp only [h, ↓reduceIte] at *; contradiction
    refine ⟨?_, by wram_simp; omega⟩
    simpa only [hv_nxs, ↓reduceIte] using compactAlive_keep_inv halive_len hI hi.symm hilt hv_nxs

/-- Helper: post-loop assembly for `compactAliveCode` after writing `hdrAliveLen`. -/
private theorem compactAlive_post {mem0 : ℕ → ℕ} {st n flagPtr : ℕ} {alive xs : List ℕ}
    {u : Data 12} (hIu : CompactAliveInv mem0 st n flagPtr alive xs u)
    (hread_eq : u.regs rRead = alive.length) :
    let m' := Function.update u.mem (st + 2) (alive.filter (· ∉ xs)).length
    m' (st + hdrAliveLen) = (alive.filter (· ∉ xs)).length ∧
    Block.HoldsList (aliveBase st) (alive.filter (· ∉ xs)) m' ∧
    (∀ v < n, m' (isAliveBase st n + v) = if v ∈ alive.filter (· ∉ xs) then 1 else 0) ∧
    (∀ a, a ≠ st + hdrAliveLen →
      ¬(aliveBase st ≤ a ∧ a < aliveBase st + alive.length) →
      ¬(isAliveBase st n ≤ a ∧ a < isAliveBase st n + n) → m' a = mem0 a) := by
  refine ⟨by dsimp only [hdrAliveLen]; exact Function.update_self _ _ _, ?_, ?_, ?_⟩
  · have hwr := hIu.written; rw [hread_eq, List.take_length] at hwr
    exact hwr.frame fun a ha1 _ =>
      Function.update_of_ne (by dsimp only [aliveBase] at ha1; omega) _ _
  · intro v hv
    rw [Function.update_of_ne (by dsimp only [isAliveBase]; omega)]
    have hisa := hIu.is_alive_eq v hv; rw [hread_eq, List.take_length] at hisa; rw [hisa]
    have hiff : (v ∈ alive ∧ ¬(v ∈ alive ∧ v ∈ xs)) ↔ v ∈ alive.filter (· ∉ xs) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hm, hn⟩ => ⟨hm, fun h => hn ⟨hm, h⟩⟩, fun ⟨hm, hn⟩ => ⟨hm, fun ⟨_, h⟩ => hn h⟩⟩
    simp only [hiff]
  · intro a hneL h1 h2
    rw [Function.update_of_ne (by dsimp only [hdrAliveLen] at hneL; exact hneL)]
    exact hIu.mem_out a h1 h2

/-- Postcondition of `compactAliveCode`: `hdrAliveLen`, `alive`, and `isAlive` are compacted
skipping `xs`, all other memory is unchanged, and `rSt`/`rFlag` are preserved. -/
structure CompactAlivePost (st n flagPtr : ℕ) (alive xs : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data 12) : Prop where
  /-- Header alive count `hdrAliveLen` equals `(alive.filter (· ∉ xs)).length`. -/
  hdr_alive_len_eq : y.mem (st + hdrAliveLen) = (alive.filter (· ∉ xs)).length
  /-- Alive array holds `alive.filter (· ∉ xs)`. -/
  holds_alive : Block.HoldsList (aliveBase st) (alive.filter (· ∉ xs)) y.mem
  /-- `isAlive` bitmap reflects membership in `alive.filter (· ∉ xs)`. -/
  is_alive_eq : ∀ v < n, y.mem (isAliveBase st n + v) =
    if v ∈ alive.filter (· ∉ xs) then 1 else 0
  /-- Memory outside `hdrAliveLen`, `alive`, and `isAlive` is unchanged. -/
  mem_out : ∀ a, a ≠ st + hdrAliveLen →
    ¬(aliveBase st ≤ a ∧ a < aliveBase st + alive.length) →
    ¬(isAliveBase st n ≤ a ∧ a < isAliveBase st n + n) → y.mem a = mem₀ a
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Flag pointer register `rFlag` is preserved. -/
  regs_rFlag_eq : y.regs rFlag = flagPtr

/-- Specification of `compactAliveCode`: compacts `alive` skipping `xs`, clears `isAlive` for
`v ∈ xs`, and updates `hdrAliveLen` in `12 * alive.length + 18` instructions. -/
theorem compactAliveCode_spec {w st n capE flagPtr : ℕ} {alive xs : List ℕ} {s : Data 12}
    (halive_lt : ∀ x ∈ alive, x < n) (halive_len : alive.length ≤ n)
    (hAliveLen : s.mem (st + hdrAliveLen) = alive.length)
    (hAlivePtr : s.mem (st + hdrAlivePtr) = aliveBase st)
    (hIsAlivePtr : s.mem (st + hdrIsAlivePtr) = isAliveBase st n)
    (hAlive : Block.HoldsList (aliveBase st) alive s.mem)
    (hIsAlive : ∀ v < n, s.mem (isAliveBase st n + v) = if v ∈ alive then 1 else 0)
    (hflag : ∀ v < n, s.mem (flagPtr + v) = if v ∈ xs then 1 else 0)
    (hdisj : flagPtr + n ≤ st ∨ stateEnd st n capE ≤ flagPtr)
    (hfitSt : Fits w (stateEnd st n capE)) (hfitFlag : Fits w (flagPtr + n))
    (hrSt : s.regs rSt = st) (hrFlag : s.regs rFlag = flagPtr) :
    ∃ y, ExecWithin w compactAliveCode s y (12 * alive.length + 18) ∧
      CompactAlivePost st n flagPtr alive xs s.mem y := by
  have hf4 : Fits w 4 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf3 : Fits w 3 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf2 : Fits w 2 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf1 : Fits w 1 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf0 : Fits w 0 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa2 : Fits w (st + 2) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa3 : Fits w (st + 3) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa4 : Fits w (st + 4) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold compactAliveCode
  wram_exec [hrSt, hrFlag, hAliveLen, hAlivePtr, hIsAlivePtr, hf4, hf3, hf2, hf1, hf0,
    hfa2, hfa3, hfa4]
  refine WP.name fun z hz => ?_
  have hIz : CompactAliveInv s.mem st n flagPtr alive xs z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrFlag], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp [List.take_zero, List.filter_nil, List.length_nil],
      by wram_simp [List.take_zero, List.filter_nil]; exact Block.holdsList_nil _ _,
      fun j _ hj => hAlive.get j hj, ?_, fun _ _ _ => rfl⟩
    intro v hv
    wram_simp [List.take_zero, List.not_mem_nil, false_and, not_false_eq_true, and_true]
    exact hIsAlive v hv
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_invariant (T := 10)
    (CompactAliveInv s.mem st n flagPtr alive xs) (fun d => alive.length - d.regs rRead)
    (fun d hI hc => compactAliveBody_step halive_lt halive_len hflag hdisj hfitSt hfitFlag hI hc)
    hIz
  have hread_eq : u.regs rRead = alive.length := by
    have hge : alive.length ≤ u.regs rRead := by
      simpa only [Cond.holds_lt, hIu.rLen_eq, not_lt] using hnc
    exact Nat.le_antisymm hIu.rRead_le hge
  have hzRead : z.regs rRead = 0 := by rw [hz]; wram_simp
  have huWrite : u.regs rWrite = (alive.filter (· ∉ xs)).length := by
    rw [hIu.rWrite_eq, hread_eq, List.take_length]
  obtain ⟨hLen', hAlive', hIsA', _⟩ := compactAlive_post hIu hread_eq
  refine WP.of_execWithin (huExec.mono (by rw [hzRead])) ?_
  wram_exec [hIu.rSt_eq, hIu.rFlag_eq, hf2, hfa2]
  exact ⟨by wram_simp [huWrite]; exact hLen', by wram_simp [huWrite]; exact hAlive',
    fun v hv => by wram_simp [huWrite]; exact hIsA' v hv,
    fun a hneL h1 h2 => by
      have hne2 : a ≠ st + 2 := by dsimp only [hdrAliveLen] at hneL; exact hneL
      wram_simp [hne2]; exact hIu.mem_out a h1 h2,
    by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rFlag_eq]⟩

end CompactAlive

/-! ## Routine 3: `updatePartCode` -/

namespace UpdatePartReg
/-- State header address `st`. -/
abbrev rSt : Fin 12 := ⟨0, by decide⟩
/-- Singleton terminal `t_D`. -/
abbrev rTD : Fin 12 := ⟨1, by decide⟩
/-- Base address of `M.map Prod.fst` (matched pre-terminals). -/
abbrev rMFst : Fin 12 := ⟨2, by decide⟩
/-- Base address of `M.map Prod.snd` (matched terminals). -/
abbrev rMSnd : Fin 12 := ⟨3, by decide⟩
/-- Length `M.length`. -/
abbrev rMLen : Fin 12 := ⟨4, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 12 := ⟨5, by decide⟩
/-- Base address `partBase st n`. -/
abbrev rPart : Fin 12 := ⟨6, by decide⟩
/-- Loop index `j`. -/
abbrev rIdx : Fin 12 := ⟨7, by decide⟩
/-- Matched pre-terminal `p_j`. -/
abbrev rP : Fin 12 := ⟨8, by decide⟩
/-- Matched terminal `t_j`. -/
abbrev rT : Fin 12 := ⟨9, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 12 := ⟨10, by decide⟩
/-- Scratch constant register. -/
abbrev rTmp : Fin 12 := ⟨11, by decide⟩
end UpdatePartReg

section UpdatePart
open UpdatePartReg

/-- Loop body of `updatePartCode`: sets `part[t_j] := t_j` and `part[p_j] := t_j`. -/
@[expose] def updatePartBody : Code .standard 12 :=
  ram[
    rAddr ← rMFst + rIdx;
    rP ← *rAddr;
    rAddr ← rMSnd + rIdx;
    rT ← *rAddr;
    rAddr ← rPart + rT;
    *rAddr ← rT;
    rAddr ← rPart + rP;
    *rAddr ← rT;
    rIdx ← rIdx + rOne
  ]

/-- Updates `part` in place to `M.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2)
(part.set tD tD)`. -/
@[expose] def updatePartCode : Code .standard 12 :=
  ram[
    rOne ← #1;
    rTmp ← #10;
    rAddr ← rSt + rTmp;
    rPart ← *rAddr;
    rAddr ← rPart + rTD;
    *rAddr ← rTD;
    rIdx ← #0;
    while rIdx < rMLen do [ ⟪updatePartBody⟫ ]
  ]

/-- `updatePartCode` is `rand`-free. -/
theorem isRandFree_updatePartCode : updatePartCode.IsRandFree := by decide +kernel

/-- Partition update fold over a prefix of `M`. -/
private def partFold (part : List ℕ) (tD : ℕ) (M : List (ℕ × ℕ)) : List ℕ :=
  M.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) (part.set tD tD)

/-- `partFold` preserves the length of `part`. -/
private theorem partFold_length (part : List ℕ) (tD : ℕ) (M : List (ℕ × ℕ)) :
    (partFold part tD M).length = part.length := by
  unfold partFold
  suffices h : ∀ (L : List (ℕ × ℕ)) (acc : List ℕ),
      (L.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) acc).length = acc.length by
    rw [h, List.length_set]
  intro L
  induction L with
  | nil => intro acc; rfl
  | cons pt rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.length_set]

/-- Loop invariant for `updatePartCode`. -/
private structure UpdatePartInv (mem0 : ℕ → ℕ) (st n tD mFst mSnd : ℕ) (part : List ℕ)
    (M : List (ℕ × ℕ)) (d : Data 12) : Prop where
  rSt_eq : d.regs rSt = st
  rTD_eq : d.regs rTD = tD
  rMFst_eq : d.regs rMFst = mFst
  rMSnd_eq : d.regs rMSnd = mSnd
  rMLen_eq : d.regs rMLen = M.length
  rOne_eq : d.regs rOne = 1
  rPart_eq : d.regs rPart = partBase st n
  idx_le : d.regs rIdx ≤ M.length
  holds_part : Block.HoldsList (partBase st n) (partFold part tD (M.take (d.regs rIdx))) d.mem
  mem_out : ∀ a, a < partBase st n ∨ partBase st n + n ≤ a → d.mem a = mem0 a

/-- One iteration of `updatePartBody`. -/
private theorem updatePartBody_step {mem0 : ℕ → ℕ} {w st n capE tD mFst mSnd : ℕ}
    {part : List ℕ} {M : List (ℕ × ℕ)} (hpart_len : part.length = n)
    (hMFst : Block.HoldsList mFst (M.map Prod.fst) mem0)
    (hMSnd : Block.HoldsList mSnd (M.map Prod.snd) mem0)
    (hM_lt : ∀ pt ∈ M, pt.1 < n ∧ pt.2 < n)
    (hdisjFst : mFst + M.length ≤ partBase st n ∨ partBase st n + n ≤ mFst)
    (hdisjSnd : mSnd + M.length ≤ partBase st n ∨ partBase st n + n ≤ mSnd)
    (hfitSt : Fits w (stateEnd st n capE))
    (hfitFst : Fits w (mFst + M.length)) (hfitSnd : Fits w (mSnd + M.length))
    {d : Data 12} (hI : UpdatePartInv mem0 st n tD mFst mSnd part M d)
    (hc : (Cond.lt rIdx rMLen).Holds d) :
    ∃ z, ExecWithin w updatePartBody d z 9 ∧
      UpdatePartInv mem0 st n tD mFst mSnd part M z ∧
      M.length - z.regs rIdx < M.length - d.regs rIdx := by
  have hilt : d.regs rIdx < M.length := by
    simpa only [Cond.holds_lt, hI.rMLen_eq] using hc
  set i := d.regs rIdx with hi
  obtain ⟨hp_lt, ht_lt⟩ := hM_lt _ (List.getElem_mem hilt)
  have hmem_p : d.mem (mFst + i) = M[i].1 := by
    rw [hI.mem_out _ (by rcases hdisjFst with h1 | h2 <;> omega)]
    have h := hMFst.get i (by rw [List.length_map]; exact hilt)
    simpa only [List.getElem_map] using h
  have hmem_t : d.mem (mSnd + i) = M[i].2 := by
    rw [hI.mem_out _ (by rcases hdisjSnd with h1 | h2 <;> omega)]
    have h := hMSnd.get i (by rw [List.length_map]; exact hilt)
    simpa only [List.getElem_map] using h
  have hfF : Fits w (mFst + i) := hfitFst.of_le (by omega)
  have hfS : Fits w (mSnd + i) := hfitSnd.of_le (by omega)
  have hfPT : Fits w (partBase st n + M[i].2) :=
    hfitSt.of_le (by dsimp only [partBase, stateEnd]; omega)
  have hfPP : Fits w (partBase st n + M[i].1) :=
    hfitSt.of_le (by dsimp only [partBase, stateEnd]; omega)
  have hfI1 : Fits w (i + 1) := hfitFst.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold updatePartBody
  wram_exec [hI.rSt_eq, hI.rTD_eq, hI.rMFst_eq, hI.rMSnd_eq, hI.rMLen_eq, hI.rOne_eq,
    hI.rPart_eq, hi.symm, hmem_p, hmem_t, hfF, hfS, hfPT, hfPP, hfI1]
  refine ⟨⟨by wram_simp [hI.rSt_eq], by wram_simp [hI.rTD_eq], by wram_simp [hI.rMFst_eq],
    by wram_simp [hI.rMSnd_eq], by wram_simp [hI.rMLen_eq], by wram_simp [hI.rOne_eq],
    by wram_simp [hI.rPart_eq], by wram_simp; omega, ?_, ?_⟩, by wram_simp; omega⟩
  · wram_simp
    have hfold : partFold part tD (M.take (i + 1)) =
        ((partFold part tD (M.take i)).set M[i].2 M[i].2).set M[i].1 M[i].2 := by
      dsimp only [partFold]
      rw [List.take_succ_eq_append_getElem hilt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    exact holdsList_set (holdsList_set (hi ▸ hI.holds_part) M[i].2 M[i].2) M[i].1 M[i].2
  · intro a ha
    have hneP : a ≠ partBase st n + M[i].1 := by rcases ha with h1 | h2 <;> omega
    have hneT : a ≠ partBase st n + M[i].2 := by rcases ha with h1 | h2 <;> omega
    wram_simp [hneP, hneT]
    exact hI.mem_out a ha

/-- Postcondition of `updatePartCode`: `part` holds the folded assignment, memory outside
`[partBase st n, partBase st n + n)` is unchanged, and input registers are preserved. -/
structure UpdatePartPost (st n tD mFst mSnd : ℕ) (part : List ℕ) (M : List (ℕ × ℕ))
    (mem₀ : ℕ → ℕ) (y : Data 12) : Prop where
  /-- The `part` array holds the folded matching assignment starting from `part.set tD tD`. -/
  holds_part : Block.HoldsList (partBase st n)
    (M.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) (part.set tD tD)) y.mem
  /-- Memory outside `[partBase st n, partBase st n + n)` is unchanged. -/
  mem_out : ∀ a, a < partBase st n ∨ partBase st n + n ≤ a → y.mem a = mem₀ a
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Default terminal register `rTD` is preserved. -/
  regs_rTD_eq : y.regs rTD = tD
  /-- Matching sources pointer register `rMFst` is preserved. -/
  regs_rMFst_eq : y.regs rMFst = mFst
  /-- Matching targets pointer register `rMSnd` is preserved. -/
  regs_rMSnd_eq : y.regs rMSnd = mSnd
  /-- Matching length register `rMLen` is preserved. -/
  regs_rMLen_eq : y.regs rMLen = M.length

/-- Specification of `updatePartCode`: updates `part` in place to
`M.foldl (fun p pt => (p.set pt.2 pt.2).set pt.1 pt.2) (part.set tD tD)` in `11 * M.length + 9`
instructions, preserving memory outside `[partBase st n, partBase st n + n)`. -/
theorem updatePartCode_spec {w st n capE tD mFst mSnd : ℕ} {part : List ℕ} {M : List (ℕ × ℕ)}
    {s : Data 12} (hpart_len : part.length = n) (htD : tD < n)
    (hPartPtr : s.mem (st + hdrPartPtr) = partBase st n)
    (hPart : Block.HoldsList (partBase st n) part s.mem)
    (hMFst : Block.HoldsList mFst (M.map Prod.fst) s.mem)
    (hMSnd : Block.HoldsList mSnd (M.map Prod.snd) s.mem)
    (hM_lt : ∀ pt ∈ M, pt.1 < n ∧ pt.2 < n)
    (hdisjFst : mFst + M.length ≤ partBase st n ∨ partBase st n + n ≤ mFst)
    (hdisjSnd : mSnd + M.length ≤ partBase st n ∨ partBase st n + n ≤ mSnd)
    (hfitSt : Fits w (stateEnd st n capE))
    (hfitFst : Fits w (mFst + M.length)) (hfitSnd : Fits w (mSnd + M.length))
    (hrSt : s.regs rSt = st) (hrTD : s.regs rTD = tD)
    (hrMFst : s.regs rMFst = mFst) (hrMSnd : s.regs rMSnd = mSnd)
    (hrMLen : s.regs rMLen = M.length) :
    ∃ y, ExecWithin w updatePartCode s y (11 * M.length + 9) ∧
      UpdatePartPost st n tD mFst mSnd part M s.mem y := by
  have hf10 : Fits w 10 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf1 : Fits w 1 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hf0 : Fits w 0 := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfa10 : Fits w (st + 10) := hfitSt.of_le (by dsimp only [stateEnd]; omega)
  have hfPTD : Fits w (partBase st n + tD) :=
    hfitSt.of_le (by dsimp only [partBase, stateEnd]; omega)
  refine WP.exists_execWithin ?_
  unfold updatePartCode
  wram_exec [hrSt, hrTD, hrMFst, hrMSnd, hrMLen, hPartPtr, hf10, hf1, hf0, hfa10, hfPTD]
  refine WP.name fun z hz => ?_
  have hIz : UpdatePartInv s.mem st n tD mFst mSnd part M z := by
    rw [hz]
    refine ⟨by wram_simp [hrSt], by wram_simp [hrTD], by wram_simp [hrMFst],
      by wram_simp [hrMSnd], by wram_simp [hrMLen], by wram_simp, by wram_simp,
      by wram_simp; exact Nat.zero_le _, ?_, ?_⟩
    · wram_simp [partFold, List.take_zero, List.foldl_nil]
      exact holdsList_set hPart tD tD
    · intro a ha
      have hne : a ≠ partBase st n + tD := by rcases ha with h1 | h2 <;> omega
      wram_simp [hne]
  obtain ⟨y, hyExec, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 9)
    (UpdatePartInv s.mem st n tD mFst mSnd part M) (fun d => M.length - d.regs rIdx)
    (fun d hI hc => updatePartBody_step hpart_len hMFst hMSnd hM_lt hdisjFst hdisjSnd hfitSt
      hfitFst hfitSnd hI hc) hIz
  have hidx_eq : y.regs rIdx = M.length := by
    have hge : M.length ≤ y.regs rIdx := by
      simpa only [Cond.holds_lt, hIy.rMLen_eq, not_lt] using hnc
    exact Nat.le_antisymm hIy.idx_le hge
  have hzIdx : z.regs rIdx = 0 := by rw [hz]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hzIdx]))
    ⟨by omega, ⟨?_, hIy.mem_out, hIy.rSt_eq, hIy.rTD_eq, hIy.rMFst_eq, hIy.rMSnd_eq,
      hIy.rMLen_eq⟩⟩
  have hp := hIy.holds_part
  rwa [hidx_eq, List.take_length] at hp

end UpdatePart

end Papers.arxiv_2608_30945.RAM.Ops

end
