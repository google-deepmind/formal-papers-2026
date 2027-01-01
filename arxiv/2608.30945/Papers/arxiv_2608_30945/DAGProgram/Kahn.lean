/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.KahnQueue

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Kahn's canonical topological sort on the word RAM (`O(1 + n + m)`)

This file implements and verifies `kahnCode`, which runs from `PreKahnState I x` on any valid
acyclic weighted instance `I` in `35 * n + 18 * m + 10` instructions and writes
`rank[v] = (canonicalTopoOrder I.adj I.terminals).idxOf v` for every vertex `v < n`.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Phase 1b: Main Kahn BFS loop (`kahnMainLoop`) -/

/-- Main Kahn dequeue/relax loop (`while qHead < qTail`). -/
@[expose] def kahnMainLoop : Code .standard 40 :=
  ram[
    while rCurTerm < rRem do [
      rVal1 ← rQueueB + rCurTerm;
      rP ← *rVal1;
      rKey1 ← rRankB + rP;
      *rKey1 ← rCurTerm;
      rCurTerm ← rCurTerm + cOne;
      rVal1 ← rFwdOffB + rP;
      rJ ← *rVal1;
      rVal1 ← rVal1 + cOne;
      rJEnd ← *rVal1;
      ⟪kahnRelaxInner⟫
    ]
  ]

/-- `kahnMainLoop` is `rand`-free. -/
theorem isRandFree_kahnMainLoop : kahnMainLoop.IsRandFree := by decide +kernel

/-- `KahnMem` after dequeuing `u` and writing `rank[u] = st.revOrder.length`. -/
private theorem kahnMem_dequeue {I : WeightedInstance} {u : ℕ} {rest : List ℕ} {st : KahnState}
    {x s₁ : Data 40} (hq : st.queue = u :: rest) (hu_not_rev : u ∉ st.revOrder)
    (hkv : KahnValid I.n I.terminals st) (hkm : KahnMem I st x)
    (hqh : s₁.regs rCurTerm = st.revOrder.length + 1)
    (hqt : s₁.regs rRem = st.revOrder.length + st.queue.length)
    (hs₁_mem : s₁.mem = Function.update x.mem (rankBase I.n I.terminals.length I.m + u)
      st.revOrder.length) :
    KahnMem I { queue := rest, inDeg := st.inDeg, revOrder := u :: st.revOrder } s₁ := by
  have hqlen : st.queue.length = rest.length + 1 := by rw [hq, List.length_cons]
  have hdisj_id_q : inDegBase I.n I.terminals.length I.m + I.n ≤
      queueBase I.n I.terminals.length I.m := by simp only [queueBase]; omega
  have hdisj_q_rk : queueBase I.n I.terminals.length I.m + I.n ≤
      rankBase I.n I.terminals.length I.m := by simp only [rankBase]; omega
  refine ⟨by dsimp only; rw [List.length_cons]; exact hqh,
    by dsimp only; rw [List.length_cons]; omega,
    fun v hv => by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hkm.in_deg v hv,
    hkm.in_deg_le, ?_, ?_⟩
  · intro j hj1
    dsimp only at hj1 ⊢
    have hsum_dq : (u :: st.revOrder).length + j < I.n := by
      have := hkv.total_le; simp only [List.length_cons] at *; omega
    rw [hs₁_mem, Function.update_of_ne (by simp only [rankBase]; omega)]
    have h := hkm.queue (j + 1) (by omega)
    have hidx : st.revOrder.length + (j + 1) = (u :: st.revOrder).length + j := by
      simp only [List.length_cons]; omega
    rw [← hidx, h]; simp only [hq, List.getElem_cons_succ]
  · intro j hj1
    dsimp only at hj1 ⊢
    have hj' : j < st.revOrder.length + 1 := by simpa only [List.length_cons] using hj1
    have hget_r : (u :: st.revOrder).reverse[j]'(by rw [List.length_reverse]; exact hj1) =
        (st.revOrder.reverse ++ [u])[j]'(by
          rw [List.length_append, List.length_reverse, List.length_singleton]; exact hj') := by
      simp only [List.reverse_cons]
    rw [hs₁_mem, hget_r]
    by_cases hjl : j = st.revOrder.length
    · subst hjl; rw [List.getElem_append_right (by rw [List.length_reverse])]
      simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton, Function.update_self]
    · have hlt : j < st.revOrder.length := by omega
      rw [List.getElem_append_left (by rw [List.length_reverse]; exact hlt)]
      have hne_u : st.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hlt) ≠ u :=
        fun heq => hu_not_rev (heq ▸ List.mem_reverse.mp (List.getElem_mem _))
      rw [Function.update_of_ne (by omega)]; exact hkm.rank j hlt

/-- Postcondition of `kahnMainLoop` for `rem` remaining steps from `st`. -/
private def KahnMainLoopPost (I : WeightedInstance) (w rem : ℕ) (st : KahnState)
    (x : Data 40) : Prop :=
  ∃ y, ExecWithin w kahnMainLoop x y (13 * rem + 18 * unemittedEdges I.adj st.revOrder + 2) ∧
    y.regs rCurTerm = ((kahnStep I.adj I.terminals)^[rem] st).revOrder.length ∧
    (∀ j (hj : j < ((kahnStep I.adj I.terminals)^[rem] st).revOrder.length),
      y.mem (rankBase I.n I.terminals.length I.m +
        ((kahnStep I.adj I.terminals)^[rem] st).revOrder.reverse[j]'(by
          rw [List.length_reverse]; exact hj)) = j) ∧
    (∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
        a < rankBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r)

/-- Region order and word-size bounds for one dequeue step of `kahnMainLoop`. -/
private structure KahnMainBounds (I : WeightedInstance) (w u revLen : ℕ) : Prop where
  disj_fo_id : fwdOffBase I.n I.terminals.length I.m + (I.n + 1) ≤
    inDegBase I.n I.terminals.length I.m
  disj_id_q : inDegBase I.n I.terminals.length I.m + I.n ≤ queueBase I.n I.terminals.length I.m
  disj_q_rk : queueBase I.n I.terminals.length I.m + I.n ≤ rankBase I.n I.terminals.length I.m
  f1 : Fits w (queueBase I.n I.terminals.length I.m + revLen)
  f2 : Fits w (rankBase I.n I.terminals.length I.m + u)
  f3 : Fits w (revLen + 1)
  f4 : Fits w (fwdOffBase I.n I.terminals.length I.m + u)
  f5 : Fits w (fwdOffBase I.n I.terminals.length I.m + u + 1)
  ne_fo_rk : fwdOffBase I.n I.terminals.length I.m + u ≠ rankBase I.n I.terminals.length I.m + u
  ne_fo1_rk : fwdOffBase I.n I.terminals.length I.m + u + 1 ≠
    rankBase I.n I.terminals.length I.m + u

/-- Proves `KahnMainBounds` for one dequeue iteration of `kahnMainLoop`. -/
private theorem kahnMainBounds_mk {I : WeightedInstance} {w u revLen : ℕ}
    (hfit : FitsEnvelope I w) (hu : u < I.n) (hrev : revLen < I.n) :
    KahnMainBounds I w u revLen := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have h1 : fwdOffBase I.n I.terminals.length I.m + (I.n + 1) ≤
      inDegBase I.n I.terminals.length I.m := by simp only [inDegBase]; omega
  have h2 : inDegBase I.n I.terminals.length I.m + I.n ≤
      queueBase I.n I.terminals.length I.m := by simp only [queueBase]; omega
  have h3 : queueBase I.n I.terminals.length I.m + I.n ≤
      rankBase I.n I.terminals.length I.m := by simp only [rankBase]; omega
  have h4 : rankBase I.n I.terminals.length I.m + I.n ≤ topAddr I.n I.terminals.length I.m := by
    simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase, revEdgeBase,
      revCurBase, revOffBase]; omega
  exact ⟨h1, h2, h3, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), by omega, by omega⟩

/-- Pure dequeue facts for one active iteration of `kahnMainLoop`. -/
private theorem kahnMainLoop_deq_facts {I : WeightedInstance} {u : ℕ} {rest : List ℕ}
    {st : KahnState} (hq : st.queue = u :: rest) (hkv : KahnValid I.n I.terminals st) :
    u < I.adj.length ∧ u ∉ st.revOrder ∧
      KahnValid I.n I.terminals
        { queue := rest, inDeg := st.inDeg, revOrder := u :: st.revOrder } ∧
      (∀ (hu : u < I.adj.length), kahnStep I.adj I.terminals st =
        let res := kahnRelaxNeighbors I.n I.terminals I.adj[u] st.inDeg rest
        { queue := res.2, inDeg := res.1, revOrder := u :: st.revOrder }) := by
  have hu : u < I.adj.length := (hkv.queue_spec u (hq ▸ List.mem_cons_self)).left
  have hu_not_rev : u ∉ st.revOrder := fun hmem => by
    have hnd := hkv.nodup; rw [hq] at hnd
    obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
    exact hdisj u (List.mem_reverse.mpr hmem) u List.mem_cons_self rfl
  have hkv_dq : KahnValid I.n I.terminals
      { queue := rest, inDeg := st.inDeg, revOrder := u :: st.revOrder } := by
    have hst_eq : st = { queue := u :: rest, inDeg := st.inDeg, revOrder := st.revOrder } := by
      cases st; simp only at hq; subst hq; rfl
    exact kahnValid_dequeue (hst_eq ▸ hkv)
  refine ⟨hu, hu_not_rev, hkv_dq, fun hu' => ?_⟩
  simp only [kahnStep, hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu',
    Option.getD_some]

/-- Transfers input, `isTerm`, and `fwdOff` memory invariants across `kahnRelaxInner`. -/
private theorem kahnMainLoop_post_relax_frame {I : WeightedInstance} {x s₂ : Data 40}
    (hin : InputMem I x.mem)
    (hit : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hs₂_below : ∀ a, a < inDegBase I.n I.terminals.length I.m → s₂.mem a = x.mem a) :
    InputMem I s₂.mem ∧
      (∀ v, v < I.n → s₂.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) ∧
      (∀ v, v ≤ I.n → s₂.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) :=
  ⟨hin.of_eq_below fun a ha => hs₂_below a (by
      simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega),
    fun v hv => (hs₂_below _ (by simp only [inDegBase, fwdOffBase]; omega)).trans (hit v hv),
    fun v hv => (hs₂_below _ (by simp only [inDegBase]; omega)).trans (hfo v hv)⟩

/-- Active dequeue-and-relax iteration of `kahnMainLoop` when `st.queue = u :: rest`. -/
private theorem kahnMainLoop_step {I : WeightedInstance} {w rem u : ℕ} {rest : List ℕ}
    {st : KahnState} {x : Data 40} (hvalid : I.IsValid) (hfit : FitsEnvelope I w)
    (hrem : st.revOrder.length + (rem + 1) = I.n) (hq : st.queue = u :: rest)
    (hkv : KahnValid I.n I.terminals st) (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hin : InputMem I x.mem)
    (hit : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hkm : KahnMem I st x)
    (hih : ∀ s₂, LayoutRegs I.n I.terminals.length I.m s₂ → InputMem I s₂.mem →
      (∀ v, v < I.n → s₂.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v ≤ I.n → s₂.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) →
      KahnMem I (kahnStep I.adj I.terminals st) s₂ →
      KahnMainLoopPost I w rem (kahnStep I.adj I.terminals st) s₂) :
    KahnMainLoopPost I w (rem + 1) st x := by
  have hqlen : st.queue.length = rest.length + 1 := by rw [hq, List.length_cons]
  obtain ⟨hu, hu_not_rev, hkv_dq, hstep_eq_fn⟩ := kahnMainLoop_deq_facts hq hkv
  have hu_n : u < I.n := hu; have hstep_eq := hstep_eq_fn hu
  have hunem := unemittedEdges_cons I.adj hu hu_not_rev
  obtain ⟨hdisj_fo_id, hdisj_id_q, hdisj_q_rk, hf1, hf2, hf3, hf4, hf5, hne_fo_rk, hne_fo1_rk⟩ :=
    kahnMainBounds_mk hfit hu (by omega : st.revOrder.length < I.n)
  have hq0 : x.mem (queueBase I.n I.terminals.length I.m + st.revOrder.length) = u := by
    have h := hkm.queue 0 (by omega); simp only [Nat.add_zero] at h
    rw [h]; simp only [hq, List.getElem_cons_zero]
  have hfo_u1 : x.mem (fwdOffBase I.n I.terminals.length I.m + u + 1) =
      fwdOffset I.adj u + I.adj[u].length := by
    rw [Nat.add_assoc, hfo (u + 1) (by omega), fwdOffset_succ hu]
  let st_dq : KahnState := { queue := rest, inDeg := st.inDeg, revOrder := u :: st.revOrder }
  apply WP.exists_execWithin; unfold kahnMainLoop
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hkm.q_head, hkm.q_tail, hqlen]; omega)
  wram_exec [hL.regs_cOne_eq, hL.regs_rQueueB_eq, hL.regs_rRankB_eq, hL.regs_rFwdOffB_eq,
    hkm.q_head, hq0, hfo u (by omega), hfo_u1, hne_fo_rk, hne_fo1_rk]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem =
      Function.update x.mem (rankBase I.n I.terminals.length I.m + u) st.revOrder.length := by
    subst hs₁; simp only [Data.set_mem, Data.write_mem]
  have hkm_dq := kahnMem_dequeue hq hu_not_rev hkv hkm (by subst hs₁; wram_simp)
    (by subst hs₁; wram_simp [hkm.q_tail]) hs₁_mem
  obtain ⟨s₂, hs₂_ex, hs₂_km, hs₂_out, hs₂_reg⟩ :=
    kahnRelaxInner_spec hvalid hfit hu I.adj[u] 0 st_dq s₁ (by omega)
      (fun _ _ => by simp only [Nat.zero_add]) hkv_dq
      (hL.of_eq fun r hr => by subst hs₁; wram_simp)
      (hin.of_eq_below fun a ha => by rw [hs₁_mem, Function.update_of_ne (by
        simp only [rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)])
      (fun v hv => by rw [hs₁_mem, Function.update_of_ne (by
        simp only [rankBase, queueBase, inDegBase, fwdOffBase]; omega)]; exact hit v hv)
      hkm_dq (by subst hs₁; wram_simp) (by subst hs₁; wram_simp)
  have hs₂_L : LayoutRegs I.n I.terminals.length I.m s₂ := hL.of_eq fun r hr =>
    (hs₂_reg r (by omega) (fun h => by subst h; exact absurd hr (by decide))
      (fun h => by subst h; exact absurd hr (by decide))).trans (by subst hs₁; wram_simp)
  obtain ⟨hs₂_in, hs₂_it, hs₂_fo⟩ := kahnMainLoop_post_relax_frame hin hit hfo
    (fun a ha => by rw [hs₂_out a (by omega) (by omega), hs₁_mem, Function.update_of_ne (by omega)])
  obtain ⟨y, hy_ex, hy_head, hy_rank, hy_out, hy_reg⟩ :=
    hih s₂ hs₂_L hs₂_in hs₂_it hs₂_fo (by rw [hstep_eq]; exact hs₂_km)
  simp only [Function.iterate_succ_apply]
  apply WP.of_execWithin hs₂_ex; apply WP.of_execWithin hy_ex
  refine ⟨by rw [show (kahnStep I.adj I.terminals st).revOrder = u :: st.revOrder by rw [hstep_eq]]
      at hy_ex ⊢; omega, hy_head, hy_rank,
    fun a ha => by rw [hy_out a ha, hs₂_out a (by omega) (by omega), hs₁_mem,
      Function.update_of_ne (by omega)],
    fun r hr => (hy_reg r hr).trans ((hs₂_reg r (by omega)
      (fun h => by subst h; exact absurd hr (by decide))
      (fun h => by subst h; exact absurd hr (by decide))).trans (by subst hs₁; wram_simp))⟩

/-- Main Kahn loop specification: runs to completion from any valid `KahnState` in
`13 * (n - st.revOrder.length) + 18 * unemittedEdges I.adj st.revOrder + 2` instructions,
reaching `(kahnStep I.adj I.terminals)^[n - st.revOrder.length] st`. -/
private theorem kahnMainLoop_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) :
    ∀ (rem : ℕ) (st : KahnState) (x : Data 40),
      st.revOrder.length + rem = I.n → KahnValid I.n I.terminals st →
      LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      (∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) →
      KahnMem I st x → KahnMainLoopPost I w rem st x := by
  intro rem; induction rem with
  | zero =>
    intro st x hrem hkv _ _ _ _ hkm
    have hq_nil : st.queue = [] := List.eq_nil_of_length_eq_zero (by have := hkv.total_le; omega)
    have hexit : ¬ (Cond.lt rCurTerm rRem).Holds x := by
      simp only [Cond.Holds]; rw [hkm.q_head, hkm.q_tail, hq_nil, List.length_nil]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hkm.q_head, hkm.rank,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro st x hrem hkv hL hin hit hfo hkm
    cases hq : st.queue with
    | nil =>
      have hexit : ¬ (Cond.lt rCurTerm rRem).Holds x := by
        simp only [Cond.Holds]; rw [hkm.q_head, hkm.q_tail, hq, List.length_nil]; omega
      have hfin : (kahnStep I.adj I.terminals)^[rem + 1] st = st :=
        kahnStep_iterate_of_queue_nil I.adj I.terminals hq (rem + 1)
      simp only [KahnMainLoopPost, hfin]
      exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hkm.q_head, hkm.rank,
        fun _ _ => rfl, fun _ _ => rfl⟩
    | cons u rest =>
      have hu : u < I.adj.length := (hkv.queue_spec u (hq ▸ List.mem_cons_self)).1
      have hstep_rev : (kahnStep I.adj I.terminals st).revOrder = u :: st.revOrder := by
        simp only [kahnStep, hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
          Option.getD_some]
      exact kahnMainLoop_step hvalid hfit hrem hq hkv hL hin hit hfo hkm fun s₂ =>
        ih (kahnStep I.adj I.terminals st) s₂ (by rw [hstep_rev, List.length_cons]; omega)
          (kahnValid_step I.adj I.terminals hkv)

/-! ### Phase 1c: Assign ranks to terminals (`kahnRankTermsCode`) and assemble `kahnCode` -/

/-- Assigns `rank[t_i] = rCurTerm + i` for `0 ≤ i < k`. -/
@[expose] def kahnRankTermsCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    while rPos < rK do [
      rVal1 ← rTermB + rPos;
      rVal1 ← *rVal1;
      rKey1 ← rRankB + rVal1;
      *rKey1 ← rCurTerm;
      rCurTerm ← rCurTerm + cOne;
      rPos ← rPos + cOne
    ]
  ]

/-- `kahnRankTermsCode` is `rand`-free. -/
theorem isRandFree_kahnRankTermsCode : kahnRankTermsCode.IsRandFree := by decide +kernel

/-- Loop invariant proof for `kahnRankTermsCode`. -/
private theorem kahnRankTermsLoop_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (baseRank : ℕ)
    (hbase_le : baseRank + I.terminals.length ≤ I.n) :
    ∀ (rem i : ℕ) (x : Data 40) (hik : i + rem = I.terminals.length),
      LayoutRegs I.n I.terminals.length I.m x →
      InputMem I x.mem →
      x.regs rPos = i →
      x.regs rCurTerm = baseRank + i →
      (∀ j (hj : j < i),
        x.mem (rankBase I.n I.terminals.length I.m + I.terminals[j]'(by omega)) = baseRank + j) →
      ∃ y, ExecWithin w
          (ram[
            while rPos < rK do [
              rVal1 ← rTermB + rPos;
              rVal1 ← *rVal1;
              rKey1 ← rRankB + rVal1;
              *rKey1 ← rCurTerm;
              rCurTerm ← rCurTerm + cOne;
              rPos ← rPos + cOne
            ]
          ]) x y (8 * rem + 2) ∧
        (∀ j (hj : j < I.terminals.length),
          y.mem (rankBase I.n I.terminals.length I.m + I.terminals[j]) = baseRank + j) ∧
        (∀ a, (∀ t ∈ I.terminals, a ≠ rankBase I.n I.terminals.length I.m + t) →
          y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) := by
  intro rem; induction rem with
  | zero =>
    intro i x hik hL _ hpos _ hrk
    have hi : i = I.terminals.length := by omega
    subst hi
    have hexit : ¬ (Cond.lt rPos rK).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rK_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hrk, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro i x hik hL hin hpos hcur hrk
    have hi : i < I.terminals.length := by omega
    have ht_lt : I.terminals[i] < I.n := hvalid.data.terminals_lt _ (List.getElem_mem hi)
    have htop := topAddr_eq I.n I.terminals.length I.m
    have hrk_top : rankBase I.n I.terminals.length I.m + I.n ≤
        topAddr I.n I.terminals.length I.m := by
      simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase,
        revEdgeBase, revCurBase, revOffBase]; omega
    have hf1 : Fits w (termBase I.n I.terminals.length I.m + i) :=
      hfit.of_le (by simp only [termBase]; omega)
    have hf2 : Fits w (rankBase I.n I.terminals.length I.m + I.terminals[i]) :=
      hfit.of_le (by omega)
    have hf3 : Fits w (baseRank + i + 1) := hfit.of_le (by omega)
    have hf4 : Fits w (i + 1) := hfit.of_le (by omega)
    apply WP.exists_execWithin
    apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rK_eq]; omega)
    wram_exec [hL.regs_cOne_eq, hL.regs_rTermB_eq, hL.regs_rRankB_eq, hpos, hcur, hin.term i hi]
    apply WP.name; intro s₁ hs₁
    have hs₁_mem : s₁.mem = Function.update x.mem
        (rankBase I.n I.terminals.length I.m + I.terminals[i]) (baseRank + i) := by
      subst hs₁; simp only [Data.set_mem, Data.write_mem]
    obtain ⟨y, hy_ex, hy_rk, hy_out, hy_reg⟩ :=
      ih (i + 1) s₁ (by omega) (hL.of_eq fun r hr => by subst hs₁; wram_simp)
        (hin.of_eq_below fun a ha => by
          rw [hs₁_mem, Function.update_of_ne (by
            simp only [rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)])
        (by rw [hs₁, Data.set_regs_self]) (by subst hs₁; wram_simp; omega)
        (fun j hj => by
          rw [hs₁_mem]
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]
          · have hne : I.terminals[j]'(by omega) ≠ I.terminals[i] := fun heq =>
              hji ((List.Nodup.getElem_inj_iff hvalid.data.terminals_nodup).mp heq)
            rw [Function.update_of_ne (by omega)]; exact hrk j (by omega))
    apply WP.of_execWithin hy_ex
    refine ⟨by omega, hy_rk, fun a ha => ?_,
      fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩
    rw [hy_out a ha, hs₁_mem, Function.update_of_ne (ha _ (List.getElem_mem hi))]

/-- Complete Kahn canonical topological sort pass (`O(1 + n + m)`). -/
@[expose] def kahnCode : Code .standard 40 :=
  kahnInitQueueCode.seq (kahnMainLoop.seq kahnRankTermsCode)

/-- `kahnCode` is `rand`-free. -/
theorem isRandFree_kahnCode : kahnCode.IsRandFree := by decide +kernel

/-- Postcondition bundle after `kahnCode`: every vertex `< n` has its exact canonical topological
rank stored at `rankBase + v`, and all Phase-2 arrays are ready. -/
structure PostKahnState (I : WeightedInstance) (y : Data 40) : Prop where
  /-- Band-0 registers match `(n, k, m)`. -/
  layout : LayoutRegs I.n I.terminals.length I.m y
  /-- Read-only input memory is preserved. -/
  input : InputMem I y.mem
  /-- Output header holds `n`. -/
  out_header : y.mem (outBase I.n I.terminals.length I.m) = I.n
  /-- `part[v] = v` for `0 ≤ v < n`. -/
  part : ∀ v, v < I.n → y.mem (partBase I.n I.terminals.length I.m + v) = v
  /-- `rank[v] = (canonicalTopoOrder I.adj I.terminals).idxOf v` for `0 ≤ v < n`. -/
  rank : ∀ v, v < I.n → y.mem (rankBase I.n I.terminals.length I.m + v) =
    (canonicalTopoOrder I.adj I.terminals).idxOf v
  /-- `revOff[v] = revOffset I.adj I.terminals v` for `0 ≤ v ≤ n`. -/
  rev_off : ∀ v, v ≤ I.n → y.mem (revOffBase I.n I.terminals.length I.m + v) =
    revOffset I.adj I.terminals v
  /-- `revEdge` holds the reverse of `nonTerminalInNeighbors I.adj I.terminals`. -/
  rev_edge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
    y.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
      ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
        rw [List.length_reverse]; exact ht)
  /-- `used[v] = 1` iff `v ∈ I.terminals`. -/
  used : ∀ v, v < I.n → y.mem (usedBase I.n I.terminals.length I.m + v) =
    if I.terminals.contains v then 1 else 0
  /-- `remCap[i] = I.capacities.getD i 0`. -/
  rem_cap : ∀ i, i < I.terminals.length →
    y.mem (remCapBase I.n I.terminals.length I.m + i) = I.capacities.getD i 0
  /-- Heap arrays `heapSize`, `inHeap`, `heapData` and above are still all `0`. -/
  zero_high : ∀ a, heapSizeBase I.n I.terminals.length I.m ≤ a → y.mem a = 0

/-- Specification of `kahnRankTermsCode` in `8 * k + 3` instructions. -/
private theorem kahnRankTermsCode_spec {I : WeightedInstance} {w baseRank : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w)
    (hbase_le : baseRank + I.terminals.length ≤ I.n) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hhead : x.regs rCurTerm = baseRank) :
    ∃ y, ExecWithin w kahnRankTermsCode x y (8 * I.terminals.length + 3) ∧
      (∀ j (hj : j < I.terminals.length),
        y.mem (rankBase I.n I.terminals.length I.m + I.terminals[j]) = baseRank + j) ∧
      (∀ a, (∀ t ∈ I.terminals, a ≠ rankBase I.n I.terminals.length I.m + t) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) := by
  apply WP.exists_execWithin; unfold kahnRankTermsCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₃ hs₃
  obtain ⟨y, hy_ex, hy_rk, hy_out, hy_reg⟩ :=
    kahnRankTermsLoop_spec hvalid hfit baseRank hbase_le I.terminals.length 0 s₃ (by omega)
      (hL.of_eq fun r hr => by subst hs₃; wram_simp) (by subst hs₃; exact hin)
      (by rw [hs₃, Data.set_regs_self]) (by subst hs₃; wram_simp [hhead]) (fun _ hj => by omega)
  apply WP.of_execWithin hy_ex
  exact ⟨by omega, hy_rk, fun a ha => (hy_out a ha).trans (by subst hs₃; rfl),
    fun r hr => (hy_reg r hr).trans (by subst hs₃; wram_simp)⟩

/-- Verifies `rank[v] = (canonicalTopoOrder I.adj I.terminals).idxOf v` from non-terminal and
terminal rank writes. -/
private theorem kahnCode_rank_spec {I : WeightedInstance} {s₂ y : Data 40}
    (hord_spec : (canonicalTopoOrder I.adj I.terminals).Nodup ∧
      ∀ v, v ∈ canonicalTopoOrder I.adj I.terminals ↔ v < I.n)
    (hs₂_rk : let final := (kahnStep I.adj I.terminals)^[I.n] (initKahnState I.adj I.terminals)
      ∀ j (hj : j < final.revOrder.length),
        s₂.mem (rankBase I.n I.terminals.length I.m +
          final.revOrder.reverse[j]'(by rw [List.length_reverse]; exact hj)) = j)
    (hy_trk : let final := (kahnStep I.adj I.terminals)^[I.n] (initKahnState I.adj I.terminals)
      ∀ j (hj : j < I.terminals.length),
        y.mem (rankBase I.n I.terminals.length I.m + I.terminals[j]) = final.revOrder.length + j)
    (hy_out : ∀ a, (∀ t ∈ I.terminals, a ≠ rankBase I.n I.terminals.length I.m + t) →
      y.mem a = s₂.mem a) :
    ∀ v, v < I.n → y.mem (rankBase I.n I.terminals.length I.m + v) =
      (canonicalTopoOrder I.adj I.terminals).idxOf v := by
  set final := (kahnStep I.adj I.terminals)^[I.n] (initKahnState I.adj I.terminals)
  obtain ⟨hord_nd, hord_mem⟩ := hord_spec
  intro v hv
  have hv_mem : v ∈ canonicalTopoOrder I.adj I.terminals := (hord_mem v).mpr hv
  have hord_def :
      canonicalTopoOrder I.adj I.terminals = final.revOrder.reverse ++ I.terminals := rfl
  have hidx_lt : (canonicalTopoOrder I.adj I.terminals).idxOf v <
      (canonicalTopoOrder I.adj I.terminals).length := List.idxOf_lt_length_iff.mpr hv_mem
  have hget_idx : (canonicalTopoOrder I.adj I.terminals)[
      (canonicalTopoOrder I.adj I.terminals).idxOf v]'hidx_lt = v := List.getElem_idxOf hidx_lt
  set idx := (canonicalTopoOrder I.adj I.terminals).idxOf v
  have hord_sum : (canonicalTopoOrder I.adj I.terminals).length =
      final.revOrder.length + I.terminals.length := by
    rw [hord_def, List.length_append, List.length_reverse]
  by_cases hlt : idx < final.revOrder.length
  · have hv_eq : final.revOrder.reverse[idx]'(by rw [List.length_reverse]; exact hlt) = v := by
      rw [← hget_idx]
      exact (List.getElem_append_left (as := final.revOrder.reverse) (bs := I.terminals)
        (i := idx) (by rw [List.length_reverse]; exact hlt)
        (h' := by rw [← hord_def]; exact hidx_lt)).symm
    have hv_nt : ∀ t ∈ I.terminals, v ≠ t := fun t ht hvt => by
      obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp (hord_def ▸ hord_nd)
      exact hdisj v (hv_eq ▸ List.getElem_mem _) t ht hvt
    rw [hy_out _ (fun t ht => by have := hv_nt t ht; omega), ← hv_eq]
    exact hs₂_rk idx hlt
  · have hj_lt : idx - final.revOrder.length < I.terminals.length := by
      rw [hord_sum] at hidx_lt; omega
    have hv_eq : I.terminals[idx - final.revOrder.length]'hj_lt = v := by
      rw [← hget_idx]
      have h1 := List.getElem_append_right (as := final.revOrder.reverse) (bs := I.terminals)
        (i := idx) (by rw [List.length_reverse]; omega) (h₂ := by rw [← hord_def]; exact hidx_lt)
      simp only [List.length_reverse] at h1; exact h1.symm
    rw [← hv_eq, hy_trk (idx - final.revOrder.length) hj_lt]; omega

/-- Assembles `PostKahnState I y` from the untouched-memory frame and rank postcondition. -/
private theorem kahnCode_assemble {I : WeightedInstance} {x y : Data 40} (hx : PreKahnState I x)
    (hy_L : LayoutRegs I.n I.terminals.length I.m y)
    (hy_below : ∀ a, a < inDegBase I.n I.terminals.length I.m → y.mem a = x.mem a)
    (hy_above : ∀ a, revOffBase I.n I.terminals.length I.m ≤ a → y.mem a = x.mem a)
    (hy_rk : ∀ v, v < I.n → y.mem (rankBase I.n I.terminals.length I.m + v) =
      (canonicalTopoOrder I.adj I.terminals).idxOf v) :
    PostKahnState I y :=
  ⟨hy_L, hx.input.of_eq_below fun a ha => hy_below a (by
      simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega),
    (hy_below _ (by simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega)).trans
      hx.out_header,
    fun v hv => (hy_below _ (by simp only [inDegBase, fwdOffBase, isTermBase]; omega)).trans
      (hx.part v hv),
    hy_rk, fun v hv => (hy_above _ (by omega)).trans (hx.rev_off v hv),
    fun v hv t ht => (hy_above _ (by simp only [revEdgeBase, revCurBase]; omega)).trans
      (hx.rev_edge v hv t ht),
    fun v hv => (hy_above _ (by simp only [usedBase, revEdgeBase, revCurBase]; omega)).trans
      (hx.used v hv),
    fun i hi => (hy_above _ (by
      simp only [remCapBase, usedBase, revEdgeBase, revCurBase]; omega)).trans (hx.rem_cap i hi),
    fun a ha => (hy_above _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase] at ha; omega)).trans
      (hx.zero_high a ha)⟩

/-- The canonical topological order of a valid acyclic instance has length `I.n`. -/
private theorem canonicalTopoOrder_length {I : WeightedInstance}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) :
    (canonicalTopoOrder I.adj I.terminals).length = I.n := by
  obtain ⟨hord_nd, hord_mem⟩ := canonicalTopoOrder_nodup_and_mem hvalid.data.terminals_nodup
    hvalid.data.terminals_lt hacyc
  have hn_eq : I.adj.length = I.n := rfl
  have h1 := length_le_of_nodup_lt hord_nd (fun v hv => (hord_mem v).mp hv)
  have h2 := Finset.card_le_card (show Finset.range I.n ⊆
    (canonicalTopoOrder I.adj I.terminals).toFinset from fun v hv =>
      List.mem_toFinset.mpr ((hord_mem v).mpr (Finset.mem_range.mp hv)))
  rw [Finset.card_range, List.toFinset_card_of_nodup hord_nd] at h2; omega

/-- Specification of `kahnCode` from `PreKahnState I x` under `I.IsValid` and `I.graph.IsAcyclic`,
in `35 * n + 18 * m + 10` instructions. -/
theorem kahnCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) (hfit : FitsEnvelope I w)
    {x : Data 40} (hx : PreKahnState I x) :
    ∃ y, ExecWithin w kahnCode x y (35 * I.n + 18 * I.m + 10) ∧ PostKahnState I y := by
  have hk_le : I.terminals.length ≤ I.n := terminals_length_le_n hvalid
  have hord_spec := canonicalTopoOrder_nodup_and_mem hvalid.data.terminals_nodup
    hvalid.data.terminals_lt hacyc
  have hord_len := canonicalTopoOrder_length hvalid hacyc
  obtain ⟨s₁, hs₁_ex, hs₁_head, hs₁_rem, hs₁_q, hs₁_out, hs₁_reg⟩ :=
    kahnInitQueueCode_spec hfit hx.layout hx.is_term hx.in_deg
  have hs₁_L := hx.layout.of_eq hs₁_reg
  have hs₁_notq : ∀ a, a < queueBase I.n I.terminals.length I.m → s₁.mem a = x.mem a :=
    fun a ha => hs₁_out a (by omega)
  have hkm0 : KahnMem I (initKahnState I.adj I.terminals) s₁ :=
    ⟨hs₁_head, by simpa only [initKahnState, List.length_nil, Nat.zero_add] using hs₁_rem,
      fun v hv => (hs₁_notq _ (by simp only [queueBase]; omega)).trans (hx.in_deg v hv),
      fun v hv => (inDegPrefix_le_inNbrPrefix I.adj I.terminals I.n v hv).trans
        ((revDegOf_le_revOffset_n I.adj I.terminals hv).trans (revOffset_n_le_m I.adj I.terminals)),
      fun j hj => by simpa only [initKahnState, List.length_nil, Nat.zero_add] using hs₁_q j hj,
      fun _ hj => by simp only [initKahnState, List.length_nil] at hj; omega⟩
  obtain ⟨s₂, hs₂_ex, hs₂_head, hs₂_rk, hs₂_out, hs₂_reg⟩ :=
    kahnMainLoop_spec hvalid hfit I.n (initKahnState I.adj I.terminals) s₁
      (by simp only [initKahnState, List.length_nil, Nat.zero_add])
      (kahnValid_init I.adj I.terminals) hs₁_L
      (hx.input.of_eq_below fun a ha => hs₁_notq a (by
        simp only [queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega))
      (fun v hv => (hs₁_notq _ (by simp only [queueBase, inDegBase, fwdOffBase]; omega)).trans
        (hx.is_term v hv))
      (fun v hv => (hs₁_notq _ (by simp only [queueBase, inDegBase]; omega)).trans
        (hx.fwd_off v hv))
      hkm0
  rw [show (initKahnState I.adj I.terminals).revOrder = [] from rfl, unemittedEdges_nil,
    show (I.adj.map List.length).sum = I.m from rfl] at hs₂_ex
  set final := (kahnStep I.adj I.terminals)^[I.n] (initKahnState I.adj I.terminals)
  have hbase_le : final.revOrder.length + I.terminals.length ≤ I.n := by
    have hlen : (final.revOrder.reverse ++ I.terminals).length = I.n := hord_len
    simp only [List.length_append, List.length_reverse] at hlen; omega
  have hs₂_L := hs₁_L.of_eq hs₂_reg
  have hs₂_below : ∀ a, a < inDegBase I.n I.terminals.length I.m → s₂.mem a = x.mem a := fun a ha =>
    (hs₂_out a (by omega)).trans (hs₁_notq a (by simp only [queueBase]; omega))
  have hs₂_above : ∀ a, revOffBase I.n I.terminals.length I.m ≤ a → s₂.mem a = x.mem a :=
    fun a ha => (hs₂_out a (by simp only [revOffBase] at ha; omega)).trans
      (hs₁_out a (by simp only [revOffBase, rankBase] at ha; omega))
  obtain ⟨y, hy_ex, hy_trk, hy_out, hy_reg⟩ := kahnRankTermsCode_spec hvalid hfit hbase_le hs₂_L
    (hx.input.of_eq_below fun a ha => hs₂_below a (by
      simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega)) hs₂_head
  refine ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono (by omega),
    kahnCode_assemble hx (hs₂_L.of_eq hy_reg)
      (fun a ha => (hy_out a fun t _ => by simp only [rankBase, queueBase]; omega).trans
        (hs₂_below a ha))
      (fun a ha => (hy_out a fun t ht => by
        have ht_lt : t < I.n := hvalid.data.terminals_lt t ht
        simp only [revOffBase] at ha; omega).trans (hs₂_above a ha))
      (kahnCode_rank_spec hord_spec hs₂_rk hy_trk hy_out)⟩

end Papers.arxiv_2608_30945.DAGProgram

end
