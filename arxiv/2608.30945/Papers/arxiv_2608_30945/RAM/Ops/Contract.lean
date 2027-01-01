/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Ops.ContractCSR
public import Papers.arxiv_2608_30945.RAM.Weighted.NumArith

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Ops.RemoveTerminal

/-!
# Leaf contraction (`Algorithm.GLWState.contract`) on the word RAM

Implements Operation (ii) of Algorithm 4 (`contractCode`), which updates a held `Algorithm.GLWState`
to `S.contract p t` in `O(n + m + d_{c_t} + 1)` instructions, where `d_{c_t}` is the base-`2 ^ ℓ`
digit length of `t`'s current capacity:

1. Finds `idx = S.terminals.idxOf t` by scanning `terminals[0 .. k - 1]` and prepares the operands
   of `numSubCode` (`RAM/Weighted/NumArith.lean`).
2. Calls `numSubCode` at the frontier `fr` to write `encodeNum ℓ (c_t - w_p)` and advance `fr` to
   `fr' = fr + (encodeNum ℓ (c_t - w_p)).length`.
3. Updates `capPtr[idx] := fr` and `part[p] := t`.
4. Calls `eraseFromAliveCode` (`RAM/Ops/AliveFlags.lean`) to remove `p` from `alive` and clear
   `isAlive[p]`.
5. Calls `contractCSRCode` (`RAM/Ops/ContractCSR.lean`) to compact CSR in-place to
   `Algorithm.contractInto S.adj p t`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure list helper for `idxOf` -/

/-- If `i` is the first index in `l` with `l[i] = t`, then `l.idxOf t = i`. -/
private theorem idxOf_eq_of_first : ∀ (l : List ℕ) (t i : ℕ) (hi : i < l.length),
    l[i] = t → (∀ j (hj : j < l.length), j < i → l[j] ≠ t) → l.idxOf t = i
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, t, 0, _, h0, _ => by
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp only [List.idxOf_cons_self]
  | a :: rest, t, i + 1, hi, hi_eq, hprev => by
    have hne : a ≠ t := hprev 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ i)
    have hbeq : (a == t) = false := beq_false_of_ne hne
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hrec := idxOf_eq_of_first rest t i hi' hi_eq
      fun j hj hji => hprev (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hji)
    simp only [List.idxOf_cons, hbeq, Bool.false_eq_true, ↓reduceIte, hrec]

/-! ## Register layout and bank embeddings for `contractCode` (`Fin 21`) -/

namespace ContractReg
/-- State header address `st`. -/
abbrev rSt : Fin 21 := ⟨0, by decide⟩
/-- Pre-terminal `p` being contracted. -/
abbrev rP : Fin 21 := ⟨1, by decide⟩
/-- Target terminal `t`. -/
abbrev rT : Fin 21 := ⟨2, by decide⟩
/-- Frontier pointer (updated from `fr` to `fr'`). -/
abbrev rFr : Fin 21 := ⟨3, by decide⟩
/-- Saved address `capPtrBase st n + idx` across `numSubCode`. -/
abbrev rCapSlot : Fin 21 := ⟨4, by decide⟩
/-- `numSubCode` register `rA` (address of `c_t`). -/
abbrev rSubA : Fin 21 := ⟨5, by decide⟩
/-- `numSubCode` register `rB` (address of `w_p`). -/
abbrev rSubB : Fin 21 := ⟨6, by decide⟩
/-- `numSubCode` register `rLimbW` (`ℓ`). -/
abbrev rSubL : Fin 21 := ⟨7, by decide⟩
/-- `numSubCode` register `rOut` (old `fr`). -/
abbrev rSubOut : Fin 21 := ⟨8, by decide⟩
/-- Scratch constant `1`. -/
abbrev rOne : Fin 21 := ⟨9, by decide⟩
/-- Scratch `k`. -/
abbrev rK : Fin 21 := ⟨10, by decide⟩
/-- Scratch `termBase`. -/
abbrev rTPtr : Fin 21 := ⟨11, by decide⟩
/-- Scratch scan counter `j`. -/
abbrev rJ : Fin 21 := ⟨12, by decide⟩
/-- Scratch found index `idx`. -/
abbrev rIdx : Fin 21 := ⟨13, by decide⟩
/-- Scratch address / value. -/
abbrev rAddr : Fin 21 := ⟨14, by decide⟩
/-- Scratch value. -/
abbrev rTmp : Fin 21 := ⟨15, by decide⟩

/-- Bank embedding for `numSubCode` (`Fin 16 → Fin 21`): preserves `rSt (0)`, `rP (1)`, `rT (2)`,
`rCapSlot (4)`, maps `rFr (3) ↦ 3`, `0..2 ↦ 5..7`, and `4..15 ↦ 8..19`. -/
@[expose] def fNumSub (j : Fin 16) : Fin 21 :=
  if j.1 = 3 then ⟨3, by decide⟩
  else if j.1 < 3 then ⟨j.1 + 5, by omega⟩
  else ⟨j.1 + 4, by omega⟩

/-- Bank embedding for `eraseFromAliveCode` (`Fin 12 → Fin 21`): `0 ↦ 0 (rSt)`, `1 ↦ 1 (rP)`,
`j ≥ 2 ↦ j + 3` (preserves `rT (2)` and `rFr (3)`). -/
@[expose] def fEraseAlive (j : Fin 12) : Fin 21 :=
  if j.1 < 2 then ⟨j.1, by omega⟩ else ⟨j.1 + 3, by omega⟩

/-- Bank embedding for `contractCSRCode` (`Fin 16 → Fin 21`): `0..2 ↦ 0..2 (rSt, rP, rT)`,
`j ≥ 3 ↦ j + 1` (preserves `rFr (3)`). -/
@[expose] def fContractCSR (j : Fin 16) : Fin 21 :=
  if j.1 < 3 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

theorem fNumSub_inj : Function.Injective fNumSub := by
  intro a b h
  unfold fNumSub at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem fEraseAlive_inj : Function.Injective fEraseAlive := by
  intro a b h
  unfold fEraseAlive at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem fContractCSR_inj : Function.Injective fContractCSR := by
  intro a b h
  unfold fContractCSR at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

end ContractReg

section Contract
open ContractReg

/-- Loop body scanning `terminals[0 .. k - 1]` to locate `idx = S.terminals.idxOf t`. -/
@[expose] def findTermIdxBody : Code .standard 21 :=
  ram[
    rAddr ← rTPtr + rJ;
    rTmp ← *rAddr;
    if rTmp = rT then [
      rIdx ← rJ;
      rJ ← rK
    ] else [
      rJ ← rJ + rOne
    ]
  ]

/-- Phase 1a: finds `idx = S.terminals.idxOf t` and loads `rCapSlot`, `rSubA`, `rSubB`, `rSubL`
for `numSubCode`. Preserves memory and `rSt`, `rP`, `rT`, `rFr`. -/
@[expose] def contractPrepSubCode : Code .standard 21 :=
  ram[
    rOne ← #1;
    rAddr ← #5; rAddr ← rSt + rAddr; rK ← *rAddr;
    rAddr ← #6; rAddr ← rSt + rAddr; rTPtr ← *rAddr;
    rJ ← #0;
    rIdx ← #0;
    while rJ < rK do [ ⟪findTermIdxBody⟫ ];
    rAddr ← #8; rAddr ← rSt + rAddr; rTmp ← *rAddr;
    rCapSlot ← rTmp + rIdx;
    rSubA ← *rCapSlot;
    rAddr ← #9; rAddr ← rSt + rAddr; rTmp ← *rAddr;
    rAddr ← rTmp + rP;
    rSubB ← *rAddr;
    rAddr ← #1; rAddr ← rSt + rAddr;
    rSubL ← *rAddr
  ]

/-- Phase 1c: stores `rSubOut` into `*rCapSlot` and writes `part[rP] := rT`. -/
@[expose] def contractStoreCapPartCode : Code .standard 21 :=
  ram[
    *rCapSlot ← rSubOut;
    rAddr ← #10; rAddr ← rSt + rAddr; rTmp ← *rAddr;
    rAddr ← rTmp + rP;
    *rAddr ← rT
  ]

/-- Complete routine updating a held state at `rSt` (with frontier `rFr`) to `S.contract rP rT` in
`O(n + m + d_{c_t} + 1)` instructions, advancing `rFr` by `(encodeNum ℓ (c_t - w_p)).length`. -/
@[expose] def contractCode : Code .standard 21 :=
  ram[
    ⟪contractPrepSubCode⟫;
    ⟪numSubCode.rename fNumSub⟫;
    ⟪contractStoreCapPartCode⟫;
    ⟪eraseFromAliveCode.rename fEraseAlive⟫;
    ⟪contractCSRCode.rename fContractCSR⟫
  ]

/-- `contractCode` is `rand`-free. -/
theorem isRandFree_contractCode : contractCode.IsRandFree := by decide +kernel

/-- Loop invariant for `findTermIdxBody`. -/
private structure FindTermIdxInv (mem0 : ℕ → ℕ) (st p t fr : ℕ) (S : Algorithm.GLWState)
    (d : Data 21) : Prop where
  mem_eq : d.mem = mem0
  rSt_eq : d.regs rSt = st
  rP_eq : d.regs rP = p
  rT_eq : d.regs rT = t
  rFr_eq : d.regs rFr = fr
  rOne_eq : d.regs rOne = 1
  rK_eq : d.regs rK = S.terminals.length
  rTPtr_eq : d.regs rTPtr = termBase st S.adj.length
  rJ_le : d.regs rJ ≤ S.terminals.length
  state : (∀ q, q < d.regs rJ → (hq : q < S.terminals.length) → S.terminals[q] ≠ t) ∨
    (d.regs rJ = S.terminals.length ∧ d.regs rIdx = S.terminals.idxOf t)

/-- One iteration of `findTermIdxBody`. -/
private theorem findTermIdxBody_step {mem0 : ℕ → ℕ} {w st ℓ capE fr p t : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w fr) {d : Data 21} (hI : FindTermIdxInv mem0 st p t fr S d)
    (hc : (Cond.lt rJ rK).Holds d) :
    ∃ z, ExecWithin w findTermIdxBody d z 6 ∧
      FindTermIdxInv mem0 st p t fr S z ∧
      S.terminals.length - z.regs rJ < S.terminals.length - d.regs rJ := by
  have hjlt : d.regs rJ < S.terminals.length := by
    simpa only [Cond.holds_lt, hI.rK_eq] using hc
  set j := d.regs rJ with hj
  have hprev : ∀ q, q < j → (hq : q < S.terminals.length) → S.terminals[q] ≠ t := by
    rcases hI.state with h0 | ⟨hjk, _⟩
    · simpa only [← hj] using h0
    · omega
  have hTLen := hwf.terminals_length_le
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hmem_tj : mem0 (termBase st S.adj.length + j) = S.terminals[j] := hS.terms.get j hjlt
  have hfT : Fits w (termBase st S.adj.length + j) :=
    hfit.of_le (by dsimp only [termBase, stateEnd] at hfr ⊢; omega)
  have hfJ1 : Fits w (j + 1) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  refine WP.exists_execWithin ?_
  unfold findTermIdxBody
  wram_exec [hI.mem_eq, hI.rSt_eq, hI.rP_eq, hI.rT_eq, hI.rFr_eq, hI.rOne_eq, hI.rK_eq,
    hI.rTPtr_eq, hj.symm, hmem_tj, hfT, hfJ1]
  · have hidx : S.terminals.idxOf t = j :=
      idxOf_eq_of_first S.terminals t j hjlt (by omega) fun q hq hqj => hprev q hqj hq
    refine ⟨⟨by wram_simp [hI.mem_eq], by wram_simp [hI.rSt_eq], by wram_simp [hI.rP_eq],
      by wram_simp [hI.rT_eq], by wram_simp [hI.rFr_eq], by wram_simp [hI.rOne_eq],
      by wram_simp [hI.rK_eq], by wram_simp [hI.rTPtr_eq], by wram_simp; exact le_refl _,
      Or.inr ⟨by wram_simp, by wram_simp [hidx]⟩⟩, by wram_simp; omega⟩
  · have hne : S.terminals[j] ≠ t := by omega
    refine ⟨⟨by wram_simp [hI.mem_eq], by wram_simp [hI.rSt_eq], by wram_simp [hI.rP_eq],
      by wram_simp [hI.rT_eq], by wram_simp [hI.rFr_eq], by wram_simp [hI.rOne_eq],
      by wram_simp [hI.rK_eq], by wram_simp [hI.rTPtr_eq], by wram_simp; omega,
      Or.inl fun q hq hqlt => ?_⟩, by wram_simp; omega⟩
    wram_simp at hq
    by_cases hqj : q = j
    · subst hqj; exact hne
    · exact hprev q (by omega) hqlt

/-- Specification of `contractPrepSubCode`: prepares the operands of `numSubCode` in
`8 * S.terminals.length + 25` instructions without modifying memory. -/
private theorem contractPrepSubCode_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState}
    {s : Data 21} (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) (hrP : s.regs rP = p) (hrT : s.regs rT = t)
    (hrFr : s.regs rFr = fr) :
    let idx := S.terminals.idxOf t
    ∃ y, ExecWithin w contractPrepSubCode s y (8 * S.terminals.length + 25) ∧
      y.mem = s.mem ∧ y.regs rSt = st ∧ y.regs rP = p ∧ y.regs rT = t ∧ y.regs rFr = fr ∧
      y.regs rCapSlot = capPtrBase st S.adj.length + idx ∧
      y.regs rSubA = s.mem (capPtrBase st S.adj.length + idx) ∧
      y.regs rSubB = s.mem (wtPtrBase st S.adj.length + p) ∧
      y.regs rSubL = ℓ := by
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hTLen := hwf.terminals_length_le
  have hidx_lt : S.terminals.idxOf t < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hf9 : Fits w 9 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa1 : Fits w (st + 1) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa5 : Fits w (st + 5) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa6 : Fits w (st + 6) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa8 : Fits w (st + 8) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa9 : Fits w (st + 9) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfCapS : Fits w (capPtrBase st S.adj.length + S.terminals.idxOf t) :=
    hfit.of_le (by dsimp only [capPtrBase, stateEnd] at hfr ⊢; omega)
  have hfWtP : Fits w (wtPtrBase st S.adj.length + p) :=
    hfit.of_le (by dsimp only [wtPtrBase, stateEnd] at hfr ⊢; omega)
  have hK : s.mem (st + 5) = S.terminals.length := hS.header.k_eq
  have hTP : s.mem (st + 6) = termBase st S.adj.length := hS.header.term_ptr_eq
  have hCP : s.mem (st + 8) = capPtrBase st S.adj.length := hS.header.cap_ptr_eq
  have hWP : s.mem (st + 9) = wtPtrBase st S.adj.length := hS.header.wt_ptr_eq
  have hL : s.mem (st + 1) = ℓ := hS.header.limb_width_eq
  refine WP.exists_execWithin ?_
  unfold contractPrepSubCode
  wram_exec [hrSt, hrP, hrT, hrFr, hK, hTP, hf9, hfa5, hfa6]
  refine WP.name fun z hz => ?_
  have hIz : FindTermIdxInv s.mem st p t fr S z := by
    rw [hz]
    refine ⟨by wram_simp, by wram_simp [hrSt], by wram_simp [hrP], by wram_simp [hrT],
      by wram_simp [hrFr], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; exact Nat.zero_le _, Or.inl fun _ h => by wram_simp at h⟩
  obtain ⟨u, huExec, hIu, hnc⟩ := ExecWithin.loop_invariant (T := 6)
    (FindTermIdxInv s.mem st p t fr S) (fun d => S.terminals.length - d.regs rJ)
    (fun d hI hc => findTermIdxBody_step hwf hS hfit hI hc) hIz
  have hj_eq : u.regs rJ = S.terminals.length := by
    have hge : S.terminals.length ≤ u.regs rJ := by
      simpa only [Cond.holds_lt, hIu.rK_eq, not_lt] using hnc
    exact Nat.le_antisymm hIu.rJ_le hge
  have huIdx : u.regs rIdx = S.terminals.idxOf t := by
    rcases hIu.state with hall | ⟨_, hidx⟩
    · exact absurd (List.getElem_idxOf hidx_lt) (hall _ (hj_eq ▸ hidx_lt) hidx_lt)
    · exact hidx
  have hzJ : z.regs rJ = 0 := by rw [hz]; wram_simp
  refine WP.of_execWithin (huExec.mono (by rw [hzJ])) ?_
  wram_exec [hIu.mem_eq, hIu.rSt_eq, hIu.rP_eq, hIu.rT_eq, hIu.rFr_eq, huIdx, hCP, hWP, hL,
    hf9, hfa1, hfa8, hfa9, hfCapS, hfWtP]
  refine ⟨by wram_simp [hIu.mem_eq], by wram_simp [hIu.rSt_eq], by wram_simp [hIu.rP_eq],
    by wram_simp [hIu.rT_eq], by wram_simp [hIu.rFr_eq], by wram_simp, by wram_simp,
    by wram_simp, by wram_simp⟩

/-- Helper: unchanged header words preserve `HoldsHeader` under capacity/part updates. -/
private theorem holdsHeader_after_sub_store {mem1 mem2 : ℕ → ℕ} {st ℓ capE idx p t : ℕ}
    {S : Algorithm.GLWState} (hh : HoldsHeader mem1 st ℓ capE S)
    (hhdr : ∀ d < 16, mem2 (st + d) = mem1 (st + d)) :
    HoldsHeader mem2 st ℓ capE
      { S with capacities := S.capacities.modify idx (· - S.weights.getD p 0),
               part := S.part.set p t } :=
  ⟨(hhdr 0 (by decide)).trans hh.n_eq, (hhdr 1 (by decide)).trans hh.limb_width_eq,
   (hhdr 2 (by decide)).trans hh.alive_len_eq, (hhdr 3 (by decide)).trans hh.alive_ptr_eq,
   (hhdr 4 (by decide)).trans hh.is_alive_ptr_eq, (hhdr 5 (by decide)).trans hh.k_eq,
   (hhdr 6 (by decide)).trans hh.term_ptr_eq, (hhdr 7 (by decide)).trans hh.is_term_ptr_eq,
   (hhdr 8 (by decide)).trans hh.cap_ptr_eq, (hhdr 9 (by decide)).trans hh.wt_ptr_eq,
   (hhdr 10 (by decide)).trans hh.part_ptr_eq, (hhdr 11 (by decide)).trans hh.off_ptr_eq,
   (hhdr 12 (by decide)).trans hh.edge_ptr_eq, (hhdr 13 (by decide)).trans hh.seen_ptr_eq,
   (hhdr 15 (by decide)).trans hh.cap_edges_eq⟩

/-- Helper: updated capacity pointers satisfy `HoldsState.cap` after storing `fr` at `idx`. -/
private theorem hCap_after_sub_store {mem1 mem2 : ℕ → ℕ} {st ℓ capE fr fr' p t : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS1 : HoldsState mem1 st ℓ capE fr' S)
    (hFr0 : stateEnd st S.adj.length capE ≤ fr) (ht : t ∈ S.terminals)
    (hSubNum : HoldsNum mem1 fr ℓ
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht) - S.weights.getD p 0))
    (hfr'_eq : fr' = fr + (encodeNum ℓ
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht) - S.weights.getD p 0)).length)
    (hmem2 : mem2 = Function.update (Function.update mem1 (capPtrBase st S.adj.length +
      S.terminals.idxOf t) fr) (partBase st S.adj.length + p) t)
    (houtside2 : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → mem2 a = mem1 a)
    (hne_both : ∀ a, a ≠ capPtrBase st S.adj.length + S.terminals.idxOf t →
      a ≠ partBase st S.adj.length + p → mem2 a = mem1 a) :
    let idx := S.terminals.idxOf t
    ∀ j (hj : j < (S.capacities.modify idx (· - S.weights.getD p 0)).length),
      HoldsNum mem2 (mem2 (capPtrBase st S.adj.length + j)) ℓ
        ((S.capacities.modify idx (· - S.weights.getD p 0))[j]'hj) ∧
      NumOutsideState (mem2 (capPtrBase st S.adj.length + j))
        (encodeNum ℓ ((S.capacities.modify idx (· - S.weights.getD p 0))[j]'hj)).length
        st (stateEnd st S.adj.length capE) fr' := by
  intro idx j hj
  have hTLen := hwf.terminals_length_le
  have hidx_lt : idx < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hjc : j < S.capacities.length := by rw [List.length_modify] at hj; exact hj
  rw [List.getElem_modify]
  by_cases hji : idx = j
  · have hji' : j = idx := hji.symm; subst hji'
    have hne_pc : capPtrBase st S.adj.length + idx ≠ partBase st S.adj.length + p := by
      dsimp only [capPtrBase, partBase]; omega
    have hcapPtr : mem2 (capPtrBase st S.adj.length + idx) = fr := by
      rw [hmem2, Function.update_of_ne hne_pc, Function.update_self]
    rw [ite_eq_left rfl, hcapPtr]
    have hout : NumOutsideState fr (encodeNum ℓ (S.capacities[idx] - S.weights.getD p 0)).length
        st (stateEnd st S.adj.length capE) fr' := Or.inr ⟨hFr0, le_of_eq hfr'_eq.symm⟩
    exact ⟨hSubNum.frame_of_inside hout houtside2, hout⟩
  · have hj_lt : j < S.adj.length := by rw [hwf.capacities_len] at hjc; omega
    rw [ite_eq_right hji, hne_both _ (by omega) (by dsimp only [capPtrBase, partBase]; omega)]
    obtain ⟨hnum, hout⟩ := hS1.cap j hjc
    exact ⟨hnum.frame_of_inside hout houtside2, hout⟩

/-- Helper: `part` array preservation after updating `capPtr[idx]` and `part[p]`. -/
private theorem holdsPart_after_sub_store {mem1 mem2 : ℕ → ℕ} {st ℓ capE fr fr' p t idx : ℕ}
    {S : Algorithm.GLWState} (hS1 : HoldsState mem1 st ℓ capE fr' S)
    (hidx_lt : idx < S.adj.length)
    (hmem2 : mem2 = Function.update (Function.update mem1 (capPtrBase st S.adj.length + idx) fr)
      (partBase st S.adj.length + p) t) :
    Block.HoldsList (partBase st S.adj.length) (S.part.set p t) mem2 :=
  (holdsList_set hS1.part p t).frame fun a ha1 _ => by
    have hne_c : a ≠ capPtrBase st S.adj.length + idx := by
      dsimp only [partBase, capPtrBase] at ha1 ⊢; omega
    by_cases hap : a = partBase st S.adj.length + p
    · subst hap; rw [hmem2, Function.update_self, Function.update_self]
    · rw [hmem2, Function.update_of_ne hap, Function.update_of_ne hne_c, Function.update_of_ne hap]

/-- Helper: weight, CSR, and `seen` array preservation after updating `capPtr[idx]` and
`part[p]`. -/
private theorem holdsWtCSRSeen_after_sub_store {mem1 mem2 : ℕ → ℕ} {st ℓ capE fr' p idx : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS1 : HoldsState mem1 st ℓ capE fr' S)
    (hp : p < S.adj.length) (hidx_lt : idx < S.adj.length)
    (houtside2 : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → mem2 a = mem1 a)
    (hne_both : ∀ a, a ≠ capPtrBase st S.adj.length + idx → a ≠ partBase st S.adj.length + p →
      mem2 a = mem1 a)
    (hhdr : ∀ d < 16, mem2 (st + d) = mem1 (st + d)) :
    (∀ v (hv : v < S.weights.length),
      HoldsNum mem2 (mem2 (wtPtrBase st S.adj.length + v)) ℓ S.weights[v] ∧
      NumOutsideState (mem2 (wtPtrBase st S.adj.length + v)) (encodeNum ℓ S.weights[v]).length
        st (stateEnd st S.adj.length capE) fr') ∧
    HoldsCSR mem2 (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj ∧
    (∀ v < S.adj.length, mem2 (seenBase st S.adj.length + v) ≤ mem2 (st + hdrStamp)) :=
  ⟨fun v hv => by
    have hv_lt : v < S.adj.length := hwf.weights_len ▸ hv
    rw [hne_both _ (by dsimp only [capPtrBase, wtPtrBase]; omega)
      (by dsimp only [partBase, wtPtrBase]; omega)]
    obtain ⟨hnum, hout⟩ := hS1.wt v hv
    exact ⟨hnum.frame_of_inside hout houtside2, hout⟩,
   hS1.csr.frame (fun u _ => hne_both _ (by dsimp only [capPtrBase, offBase]; omega)
      (by dsimp only [partBase, offBase]; omega))
    (fun q _ => hne_both _ (by dsimp only [capPtrBase, edgeBase]; omega)
      (by dsimp only [partBase, edgeBase]; omega)),
   fun v hv => by
    rw [hne_both _ (by dsimp only [capPtrBase, seenBase]; omega)
      (by dsimp only [partBase, seenBase]; omega), hhdr 14 (by decide)]
    exact hS1.seen_le v hv⟩

/-- Helper: lift `contractStoreCapPartCode` after `numSubCode` to `HoldsState` for the state with
updated capacity and `part`. -/
private theorem holdsState_after_sub_store {mem0 mem1 mem2 : ℕ → ℕ} {st ℓ capE fr p t : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hSubNum : HoldsNum mem1 fr ℓ
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
          List.idxOf_lt_length_of_mem ht) -
        S.weights.getD p 0))
    (hSubPre : ∀ a, a < fr → mem1 a = mem0 a)
    (hSubPost : ∀ a, fr + (encodeNum ℓ
        (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
            List.idxOf_lt_length_of_mem ht) -
          S.weights.getD p 0)).length ≤ a →
      mem1 a = 0)
    (hmem2 : mem2 = Function.update (Function.update mem1 (capPtrBase st S.adj.length +
        S.terminals.idxOf t) fr) (partBase st S.adj.length + p) t) :
    let idx := S.terminals.idxOf t
    let newCap := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht) -
      S.weights.getD p 0
    let fr' := fr + (encodeNum ℓ newCap).length
    HoldsState mem2 st ℓ capE fr'
      { S with
        capacities := S.capacities.modify idx (· - S.weights.getD p 0)
        part := S.part.set p t } ∧
      ∀ a, a < st ∨ (stateEnd st S.adj.length capE ≤ a ∧ a < fr) → mem2 a = mem0 a := by
  set idx := S.terminals.idxOf t
  have hidx_lt : idx < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hidx_c : idx < S.capacities.length := hwf.capacities_len.symm ▸ hidx_lt
  set newCap := S.capacities[idx]'hidx_c - S.weights.getD p 0
  set fr' := fr + (encodeNum ℓ newCap).length
  have hS1 : HoldsState mem1 st ℓ capE fr' S :=
    hS.frame_above_fr hwf (Nat.le_add_right _ _) hSubPre hSubPost
  have hTLen := hwf.terminals_length_le; have hAlLen := hwf.alive_length_le
  have houtside2 : ∀ a, a < st ∨ stateEnd st S.adj.length capE ≤ a → mem2 a = mem1 a := fun a ha =>
    by rw [hmem2, Function.update_of_ne (by
        dsimp only [partBase, stateEnd] at ha ⊢; rcases ha with h1 | h2 <;> omega),
      Function.update_of_ne (by
        dsimp only [capPtrBase, stateEnd] at ha ⊢; rcases ha with h1 | h2 <;> omega)]
  have hne_both : ∀ a, a ≠ capPtrBase st S.adj.length + idx → a ≠ partBase st S.adj.length + p →
      mem2 a = mem1 a := fun a h1 h2 => by
    rw [hmem2, Function.update_of_ne h2, Function.update_of_ne h1]
  have hhdr : ∀ d < 16, mem2 (st + d) = mem1 (st + d) := fun d hd =>
    hne_both _ (by dsimp only [capPtrBase]; omega) (by dsimp only [partBase]; omega)
  obtain ⟨hWt2, hCSR2, hSeen2⟩ :=
    holdsWtCSRSeen_after_sub_store hwf hS1 hp (by omega) houtside2 hne_both hhdr
  refine ⟨⟨hS1.one_le_limb_width, hS1.edges_le_cap, hS1.state_end_le,
    holdsHeader_after_sub_store hS1.header hhdr,
    hS1.alive.frame fun a _ ha => hne_both a (by dsimp only [aliveBase, capPtrBase] at ha ⊢; omega)
      (by dsimp only [aliveBase, partBase] at ha ⊢; omega),
    fun v hv => by
      dsimp only at hv ⊢
      exact (hne_both _ (by dsimp only [isAliveBase, capPtrBase]; omega)
        (by dsimp only [isAliveBase, partBase]; omega)).trans (hS1.is_alive v hv),
    hS1.terms.frame fun a _ ha => hne_both a (by dsimp only [termBase, capPtrBase] at ha ⊢; omega)
      (by dsimp only [termBase, partBase] at ha ⊢; omega),
    fun v hv => by
      dsimp only at hv ⊢
      exact (hne_both _ (by dsimp only [isTermBase, capPtrBase]; omega)
        (by dsimp only [isTermBase, partBase]; omega)).trans (hS1.is_term v hv),
    hCap_after_sub_store hwf hS1 hS.state_end_le ht hSubNum rfl hmem2 houtside2 hne_both,
    hWt2, holdsPart_after_sub_store hS1 (idx := idx) (by omega) hmem2, hCSR2, hSeen2,
    fun a ha => (houtside2 a (Or.inr (le_trans hS1.state_end_le ha))).trans (hS1.zero_above a ha)⟩,
    fun a ha => (houtside2 a (ha.imp id And.left)).trans (hSubPre a (by
      have := hS.state_end_le; dsimp only [stateEnd] at this; rcases ha with h1 | ⟨_,
        h2⟩ <;> omega))⟩

/-- Helper: `fNumSub` avoids caller registers `{0, 1, 2, 4}`. -/
private theorem fNumSub_ne {r : Fin 21} (hr : r.val ∈ ([0, 1, 2, 4] : List ℕ)) (j : Fin 16) :
    fNumSub j ≠ r := by
  intro hj; unfold fNumSub at hj
  split_ifs at hj <;> simp only [Fin.ext_iff] at hj <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> omega

/-- Helper: stage 3 of `contractCode` (`contractStoreCapPartCode`), writing `capPtr[idx]` and
`part[p]` in 6 instructions. -/
private theorem contractStoreCapPartCode_spec {w st n capE fr fr' p t idx : ℕ} {d2 : Data 21}
    (hp : p < n) (hfr_st : stateEnd st n capE ≤ fr) (hfitFr : Fits w fr)
    (hmem_partPtr : d2.mem (st + 10) = partBase st n)
    (hd2St : d2.regs rSt = st) (hd2P : d2.regs rP = p) (hd2T : d2.regs rT = t)
    (hd2Fr : d2.regs rFr = fr') (hd2CapSlot : d2.regs rCapSlot = capPtrBase st n + idx)
    (hd2Out : d2.regs rSubOut = fr) :
    ∃ d3, ExecWithin w contractStoreCapPartCode d2 d3 6 ∧
      d3.mem = Function.update (Function.update d2.mem (capPtrBase st n + idx) fr)
        (partBase st n + p) t ∧
      d3.regs rSt = st ∧ d3.regs rP = p ∧ d3.regs rT = t ∧ d3.regs rFr = fr' := by
  have hne_10_cap : st + 10 ≠ capPtrBase st n + idx := by dsimp only [capPtrBase]; omega
  refine WP.exists_execWithin ?_
  unfold contractStoreCapPartCode
  wram_exec [hd2St, hd2P, hd2T, hd2Fr, hd2CapSlot, hd2Out, hmem_partPtr, hne_10_cap,
    hfitFr.of_le (show 10 ≤ fr by dsimp only [stateEnd] at hfr_st; omega),
    hfitFr.of_le (show st + 10 ≤ fr by dsimp only [stateEnd] at hfr_st; omega),
    hfitFr.of_le (show partBase st n + p ≤ fr by
      dsimp only [partBase, stateEnd] at hfr_st ⊢; omega)]
  exact ⟨by wram_simp, by wram_simp [hd2St], by wram_simp [hd2P], by wram_simp [hd2T],
    by wram_simp [hd2Fr]⟩

/-- Helper: stages 1–3 of `contractCode` (`contractPrepSubCode`, `numSubCode`,
`contractStoreCapPartCode`), updating `capacities[idx]` and `part[p]`. -/
private theorem contractPhase1_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState} {s : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hle : S.weights.getD p 0 ≤
      S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht))
    (hBaseFit : Fits w (2 * 2 ^ ℓ))
    (hFrFit : Fits w (fr + (encodeNum ℓ
      (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
        List.idxOf_lt_length_of_mem ht))).length))
    (hrSt : s.regs rSt = st) (hrP : s.regs rP = p) (hrT : s.regs rT = t) (hrFr : s.regs rFr = fr) :
    let idx := S.terminals.idxOf t
    let c_t := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht)
    let fr' := fr + (encodeNum ℓ (c_t - S.weights.getD p 0)).length
    ∃ d1 d2 d3, ExecWithin w contractPrepSubCode s d1 (8 * S.terminals.length + 25) ∧
      ExecWithin w (numSubCode.rename fNumSub) d1 d2 (34 * (Nat.digits (2 ^ ℓ) c_t).length + 40) ∧
      ExecWithin w contractStoreCapPartCode d2 d3 6 ∧
      d3.regs rSt = st ∧ d3.regs rP = p ∧ d3.regs rT = t ∧ d3.regs rFr = fr' ∧
      HoldsState d3.mem st ℓ capE fr'
        { S with capacities := S.capacities.modify idx (· - S.weights.getD p 0),
                 part := S.part.set p t } ∧
      (∀ a, a < st ∨ (stateEnd st S.adj.length capE ≤ a ∧ a < fr) → d3.mem a = s.mem a) := by
  set idx := S.terminals.idxOf t
  have hidx_c : idx < S.capacities.length :=
    hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht
  set c_t := S.capacities[idx]'hidx_c
  set w_p := S.weights.getD p 0
  have hwp_eq : S.weights[p]'(hwf.weights_len.symm ▸ hp) = w_p := by
    dsimp only [w_p]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf.weights_len.symm ▸ hp),
      Option.getD_some]
  have hfitFr : Fits w fr := hFrFit.of_le (Nat.le_add_right _ _)
  have hFrFitSub : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ) c_t).length) := by
    rw [length_encodeNum] at hFrFit; exact hFrFit.of_le (by omega)
  obtain ⟨d1, hd1Exec, hd1Mem, hd1St, hd1P, hd1T, hd1Fr, hd1CapSlot, hd1SubA, hd1SubB, hd1SubL⟩ :=
    contractPrepSubCode_spec hwf hS hp ht hfitFr hrSt hrP hrT hrFr
  obtain ⟨hCapNum, hCapOut⟩ := hS.cap idx hidx_c
  obtain ⟨hWtNum, hWtOut⟩ := hS.wt p (hwf.weights_len.symm ▸ hp)
  have hfr_st : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have haFr : s.mem (capPtrBase st S.adj.length + idx) + (encodeNum ℓ c_t).length ≤ fr := by
    dsimp only [c_t]; rcases hCapOut with h1 | ⟨_, h2⟩ <;> dsimp only [stateEnd] at hfr_st <;> omega
  have hbFr : s.mem (wtPtrBase st S.adj.length + p) + (encodeNum ℓ w_p).length ≤ fr := by
    rw [hwp_eq] at hWtOut
    rcases hWtOut with h1 | ⟨_, h2⟩ <;> dsimp only [stateEnd] at hfr_st <;> omega
  obtain ⟨d2, hd2Exec, ⟨hd2Out, hd2Fr, hSubNum, hSubPre, hSubPost, _, _, _⟩, hd2Frame⟩ :=
    ExecWithin.rename_post fNumSub_inj (numSubCode_spec (s := d1.comap fNumSub)
      hS.one_le_limb_width hle hBaseFit
      hFrFitSub haFr hbFr (hd1Mem.symm ▸ hCapNum) (hwp_eq ▸ hd1Mem.symm ▸ hWtNum)
      (fun q hq => hd1Mem.symm ▸ hS.zero_above q hq) hd1SubA hd1SubB hd1SubL hd1Fr)
  have hSubPre0 : ∀ a, a < fr → d2.mem a = s.mem a :=
    fun a ha => (hSubPre a ha).trans (congrFun hd1Mem a)
  obtain ⟨d3, hd3Exec, hd3Mem, hd3St, hd3P, hd3T, hd3Fr⟩ := contractStoreCapPartCode_spec hp hfr_st
    hfitFr ((hSubPre0 _ (by dsimp only [stateEnd] at hfr_st; omega)).trans hS.header.part_ptr_eq)
    ((hd2Frame rSt (fNumSub_ne (by decide))).trans hd1St)
    ((hd2Frame rP (fNumSub_ne (by decide))).trans hd1P)
    ((hd2Frame rT (fNumSub_ne (by decide))).trans hd1T) hd2Fr
    ((hd2Frame rCapSlot (fNumSub_ne (by decide))).trans hd1CapSlot) hd2Out
  obtain ⟨hS3, hFrame30⟩ := holdsState_after_sub_store hwf hS hp ht hSubNum hSubPre0 hSubPost hd3Mem
  exact ⟨d1, d2, d3, hd1Exec, hd2Exec, hd3Exec, hd3St, hd3P, hd3T, hd3Fr, hS3, hFrame30⟩

/-- Helper: stages 4–5 of `contractCode` (`eraseFromAliveCode`, `contractCSRCode`), updating
`alive` and `adj` in place. -/
private theorem contractPhase2_spec {w st ℓ capE fr' p t : ℕ} {S3 : Algorithm.GLWState}
    {d3 : Data 21} (hwf3 : StateWellFormed S3) (hnd : ∀ row ∈ S3.adj, row.Nodup)
    (hS3 : HoldsState d3.mem st ℓ capE fr' S3) (hp : p < S3.adj.length) (hfitFr' : Fits w fr')
    (hd3St : d3.regs rSt = st) (hd3P : d3.regs rP = p) (hd3T : d3.regs rT = t)
    (hd3Fr : d3.regs rFr = fr') :
    ∃ d5, ExecWithin w (Code.seq (eraseFromAliveCode.rename fEraseAlive)
        (contractCSRCode.rename fContractCSR)) d3 d5
        (10 * S3.alive.length + 14 * S3.adj.length + 18 * Algorithm.numEdges S3.adj + 38) ∧
      d5.regs rFr = fr' ∧ d5.regs rSt = st ∧ d5.regs rP = p ∧ d5.regs rT = t ∧
      HoldsState d5.mem st ℓ capE fr'
        { S3 with alive := S3.alive.erase p, adj := Algorithm.contractInto S3.adj p t } ∧
      (∀ a, a < st ∨ stateEnd st S3.adj.length capE ≤ a → d5.mem a = d3.mem a) := by
  obtain ⟨d4, hd4Exec, ⟨hALen4, hAlive4, hIsA4, hOut4, hd4St, hd4P⟩, hd4Frame⟩ :=
    ExecWithin.rename_post fEraseAlive_inj
      (eraseFromAliveCode_spec hwf3 hS3 hp hfitFr' hd3St hd3P)
  have hd4T : d4.regs rT = t :=
    (hd4Frame rT fun j hj => by unfold fEraseAlive at hj; split_ifs at hj <;>
      simp only [Fin.ext_iff] at hj <;> omega).trans hd3T
  have hd4Fr : d4.regs rFr = fr' :=
    (hd4Frame rFr fun j hj => by unfold fEraseAlive at hj; split_ifs at hj <;>
      simp only [Fin.ext_iff] at hj <;> omega).trans hd3Fr
  obtain ⟨hS4, hOut4'⟩ := holdsState_of_eraseFromAlive hwf3 hS3 hp hALen4 hAlive4 hIsA4 hOut4
  have hwf4 : StateWellFormed { S3 with alive := S3.alive.erase p } :=
    ⟨hwf3.alive_nodup.erase p, fun x hx => hwf3.alive_lt x (List.mem_of_mem_erase hx),
     hwf3.terminals_nodup, hwf3.terminals_lt, hwf3.capacities_len, hwf3.weights_len,
     hwf3.part_len, hwf3.adj_lt⟩
  obtain ⟨d5, hd5Exec, ⟨hCSR5, hOut5, hd5St, hd5P, hd5T⟩, hd5Frame⟩ :=
    ExecWithin.rename_post fContractCSR_inj
      (contractCSRCode_spec (S := { S3 with alive := S3.alive.erase p })
        hnd hS4 hfitFr' hd4St hd4P hd4T)
  have hd5Fr : d5.regs rFr = fr' :=
    (hd5Frame rFr fun j hj => by unfold fContractCSR at hj; split_ifs at hj <;>
      simp only [Fin.ext_iff] at hj <;> omega).trans hd4Fr
  have hframe5 : ∀ q, q < offBase st S3.adj.length ∨ stateEnd st S3.adj.length capE ≤ q →
      d5.mem q = d4.mem q := fun q hq =>
    hOut5 q (hq.imp id fun h2 => by
      have := hS3.edges_le_cap; dsimp only [edgeBase, stateEnd] at h2 ⊢; omega)
  exact ⟨d5, (hd4Exec.seq hd5Exec).mono (by dsimp only; omega), hd5Fr, hd5St, hd5P, hd5T,
    HoldsState.with_csr hwf4 hS4 (contractInto_length S3.adj p t)
      (Nat.le_trans (numEdges_contractInto_le S3.adj p t) hS3.edges_le_cap) hCSR5 hframe5,
    fun a ha => (hframe5 a (ha.imp (fun h1 => by dsimp only [offBase]; omega) id)).trans
      (hOut4' a ha)⟩

/-- Postcondition of `contractCode`: `rFr` advances to `fr'`, input registers are preserved,
memory holds `S.contract p t` at `fr'`, and memory `< st` or in `[stateEnd, fr)` is unchanged. -/
structure ContractPost (st ℓ capE fr fr' p t : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 21) : Prop where
  /-- Frontier register `rFr` equals `fr'`. -/
  regs_rFr_eq : y.regs rFr = fr'
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Contracted vertex register `rP` is preserved. -/
  regs_rP_eq : y.regs rP = p
  /-- Target terminal register `rT` is preserved. -/
  regs_rT_eq : y.regs rT = t
  /-- Updated memory holds `S.contract p t` with frontier `fr'`. -/
  holdsState : HoldsState y.mem st ℓ capE fr' (S.contract p t)
  /-- Memory below `st` or in `[stateEnd st n capE, fr)` is unchanged. -/
  mem_out : ∀ a, a < st ∨ (stateEnd st S.adj.length capE ≤ a ∧ a < fr) → y.mem a = mem₀ a

/-- Specification of `contractCode`: updates a held state at `rSt` to `S.contract p t` in
`32 * n + 18 * m + 34 * d_{c_t} + 110` instructions, advancing `rFr` from `fr` to
`fr + (encodeNum ℓ (c_t - w_p)).length` and preserving all memory `< st` and in `[stateEnd, fr)`. -/
theorem contractCode_spec {w st ℓ capE fr p t : ℕ} {S : Algorithm.GLWState} {s : Data 21}
    (hwf : StateWellFormed S) (hnd : ∀ row ∈ S.adj, row.Nodup)
    (hS : HoldsState s.mem st ℓ capE fr S)
    (hp : p < S.adj.length) (ht : t ∈ S.terminals)
    (hle : S.weights.getD p 0 ≤
      S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht))
    (hBaseFit : Fits w (2 * 2 ^ ℓ))
    (hFrFit : Fits w (fr + (encodeNum ℓ
        (S.capacities[S.terminals.idxOf t]'(hwf.capacities_len.symm ▸
          List.idxOf_lt_length_of_mem ht))).length))
    (hrSt : s.regs rSt = st) (hrP : s.regs rP = p) (hrT : s.regs rT = t)
    (hrFr : s.regs rFr = fr) :
    let idx := S.terminals.idxOf t
    let c_t := S.capacities[idx]'(hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht)
    let fr' := fr + (encodeNum ℓ (c_t - S.weights.getD p 0)).length
    ∃ y, ExecWithin w contractCode s y
        (32 * S.adj.length + 18 * Algorithm.numEdges S.adj +
          34 * (Nat.digits (2 ^ ℓ) c_t).length + 110) ∧
      ContractPost st ℓ capE fr fr' p t S s.mem y := by
  set idx := S.terminals.idxOf t
  have hidx_c : idx < S.capacities.length :=
    hwf.capacities_len.symm ▸ List.idxOf_lt_length_of_mem ht
  set c_t := S.capacities[idx]'hidx_c
  set w_p := S.weights.getD p 0
  have hfitFr' : Fits w (fr + (encodeNum ℓ (c_t - w_p)).length) := by
    have hdig_le : (Nat.digits (2 ^ ℓ) (c_t - w_p)).length ≤ (Nat.digits (2 ^ ℓ) c_t).length := by
      by_contra hgt
      have hlt := lt_of_digits_length_lt (two_le_two_pow hS.one_le_limb_width) (Nat.lt_of_not_ge
        hgt)
      omega
    exact hFrFit.of_le (by rw [length_encodeNum, length_encodeNum]; omega)
  obtain ⟨d1, d2, d3, hd1Exec, hd2Exec, hd3Exec, hd3St, hd3P, hd3T, hd3Fr, hS3, hFrame30⟩ :=
    contractPhase1_spec hwf hS hp ht hle hBaseFit hFrFit hrSt hrP hrT hrFr
  have hwf3 : StateWellFormed { S with
      capacities := S.capacities.modify idx (· - w_p), part := S.part.set p t } :=
    ⟨hwf.alive_nodup, hwf.alive_lt, hwf.terminals_nodup, hwf.terminals_lt,
     by rw [List.length_modify, hwf.capacities_len], hwf.weights_len,
     by rw [List.length_set, hwf.part_len], hwf.adj_lt⟩
  obtain ⟨d5, hd5Exec, hd5Fr, hd5St, hd5P, hd5T, hS5, hFrame53⟩ :=
    contractPhase2_spec hwf3 hnd hS3 hp hfitFr' hd3St hd3P hd3T hd3Fr
  have hAlLen := hwf.alive_length_le
  have hTLen := hwf.terminals_length_le
  exact ⟨d5, (hd1Exec.seq (hd2Exec.seq (hd3Exec.seq hd5Exec))).mono
    (by dsimp only [c_t, idx]; omega), ⟨hd5Fr, hd5St, hd5P, hd5T, hS5, fun a ha =>
    (hFrame53 a (ha.imp id And.left)).trans (hFrame30 a ha)⟩⟩

end Contract

end Papers.arxiv_2608_30945.RAM.Ops

end
