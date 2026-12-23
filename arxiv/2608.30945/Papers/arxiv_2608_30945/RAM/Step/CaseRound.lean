/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Step.CaseAlive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_30945.GLW.HallSet
import Papers.arxiv_2608_30945.GLW.RoundAndRemove
import Papers.arxiv_2608_30945.RAM.Bridge.Matching
import Papers.arxiv_2608_30945.RAM.Matching.HallSetMath
import Papers.arxiv_2608_30945.RAM.Step.CaseSafe
import Papers.arxiv_2608_30945.RAM.Step.RoundPrep

/-!
# Operation (iv) (`roundAndRemoveWith`) on the word RAM

Verifies the conditional matching call `roundTailMatchCode`, the full Operation (iv) branch
`roundRemoveCode`, and the `StepAccountRoundRemove` case `stepCode_case_roundRemove` of
`stepCode F C`, using `buildPtsCode_spec` and `unpackMatchCode_spec` from `RoundPrep`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM MinCostFlow
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Weighted
open StepReg Matching.MatchRoutineReg

/-- Helper: distinctness of `stepRegs` registers from distinct indices. -/
private theorem stepReg_ne {F : FlowOracle} {C : StepCallees}
    {r1 r2 : Fin (stepRegs F C)} (h : r1.1 ≠ r2.1) : r1 ≠ r2 :=
  fun heq => h (congrArg Fin.val heq)

/-! ## Pure `RoundAndRemove` structural facts -/

/-- When `D` is nonempty, `D.erase (D.headD 0) = D.tail`. -/
private theorem erase_headD_eq_tail {D : List ℕ} (hne : D ≠ []) : D.erase (D.headD 0) = D.tail := by
  cases D with
  | nil => exact absurd rfl hne
  | cons a xs => simp only [List.headD_cons, List.erase_cons_head, List.tail_cons]

/-- Shifting a `Block.HoldsList` base pointer by `1` holds `D.tail`. -/
private theorem holdsList_tail {mem : ℕ → ℕ} {ptr : ℕ} {D : List ℕ}
    (h : Block.HoldsList ptr D mem) : Block.HoldsList (ptr + 1) D.tail mem := by
  cases D with
  | nil =>
    intro i
    exact False.elim (by have := i.2; simp only [List.tail_nil, List.length_nil] at this; omega)
  | cons a xs =>
    intro i
    have hi : i.1 < xs.length := by have := i.2; simpa only [List.tail_cons] using this
    have h1 := h.get (i.1 + 1) (by simp only [List.length_cons]; omega)
    simp only [Block.read, Fin.getElem_fin]
    rw [show ptr + 1 + i.1 = ptr + (i.1 + 1) by omega]
    exact h1

/-- Helper: `Ops.roundAndRemoveState S D tD pts M` strictly decreases `terminals.length` when
`D` is a nonempty subset of `S.terminals`. -/
private theorem roundAndRemoveState_terminals_lt {S : Algorithm.GLWState} {D pts : List ℕ}
    {M : List (ℕ × ℕ)} (hwf : StateWellFormed S) (hD_ne : D ≠ [])
    (hD_sub : ∀ t ∈ D, t ∈ S.terminals) :
    (Ops.roundAndRemoveState S D (D.headD 0) pts M).terminals.length < S.terminals.length := by
  set tD := D.headD 0
  dsimp only [Ops.roundAndRemoveState]; rw [List.length_map]
  have htD_mem : tD ∈ D := by
    cases hD : D with
    | nil => exact absurd hD hD_ne
    | cons a xs => simp only [tD, hD, List.headD_cons, List.mem_cons, true_or]
  have hi_t : S.terminals.idxOf tD < S.terminals.length :=
    List.idxOf_lt_length_of_mem (hD_sub tD htD_mem)
  have hzip_len : (S.terminals.zip S.capacities).length = S.terminals.length := by
    rw [List.length_zip, hwf.capacities_len, Nat.min_self]
  set pair := (S.terminals.zip S.capacities)[S.terminals.idxOf tD]'(by omega)
  have hpair_fst : pair.1 = tD := by simp only [pair, List.getElem_zip, List.getElem_idxOf hi_t]
  have hfilt_lt : ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).length <
      (S.terminals.zip S.capacities).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨pair, List.getElem_mem _, by
      simp only [hpair_fst, decide_eq_true_eq, not_not]; exact htD_mem⟩
  omega

/-- Structural facts about `RoundAndRemove` when no saturating matching exists: existence of `M`
for `(pts, D.tail)`, size bounds, and strict decrease of `terminals.length`. -/
private theorem roundAndRemove_facts (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = none) :
    let D := S.hallDeficientSetWith (flowMatchingOracle F)
    let tD := D.headD 0
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    D.Nodup ∧ D ≠ [] ∧ (∀ t ∈ D, t ∈ S.terminals) ∧
    ∃ M, flowMatchingOracle F S.adj pts D.tail = some M ∧
      M.length = D.tail.length ∧
      (∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length) ∧
      D.tail.length ≤ I.m ∧ pts.length ≤ I.m ∧
      (2 ≤ D.length → 1 ≤ min I.terminals.length I.m) ∧
      (Ops.roundAndRemoveState S D tD pts M).terminals.length < S.terminals.length := by
  intro D tD pts
  have hM := flowMatchingOracle_isMatchingOracle F
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  obtain ⟨hD_nd, hD_ne, hD_sub, _⟩ := hallDeficientSetWith_spec hM hinv hmatch
  have hEr : D.erase tD = D.tail := erase_headD_eq_tail hD_ne
  obtain ⟨S_rr, hRR, _, _⟩ := roundAndRemoveWith_step hM hinv hcap hmatch
  unfold Algorithm.GLWState.roundAndRemoveWith at hRR; simp only [bind, Option.bind] at hRR
  cases hM_eq : flowMatchingOracle F S.adj pts (D.erase tD) with
  | none => rw [hM_eq] at hRR; cases hRR
  | some M =>
    have hM_tail : flowMatchingOracle F S.adj pts D.tail = some M := hEr ▸ hM_eq
    have hpts_nd : pts.Nodup := (Matching.nonterminals_nodup hwf).filter _
    have hpts_lt : ∀ p ∈ pts, p < S.adj.length := fun p hp =>
      Matching.nonterminals_lt hwf p (List.mem_filter.mp hp).left
    have hDtail_sub : ∀ t ∈ D.tail, t ∈ D := fun t ht => (List.tail_sublist D).subset ht
    have hDtail_nd : D.tail.Nodup := hD_nd.sublist (List.tail_sublist D)
    have hDtail_lt : ∀ t ∈ D.tail, t < S.adj.length := fun t ht =>
      hwf.terminals_lt t (hD_sub t (hDtail_sub t ht))
    have hdisj : List.Disjoint pts D.tail := fun x hx ht => by
      have hm := (List.mem_filter.mp (List.mem_filter.mp hx).left).right
      exact (by simpa only [decide_eq_true_eq] using hm : x ∉ S.terminals)
        (hD_sub x (hDtail_sub x ht))
    have hspec := hM.some_spec (hinv.isNormalized.of_subset fun t ht => hD_sub t (hDtail_sub t ht))
      hpts_nd hDtail_nd hdisj hpts_lt hDtail_lt hM_tail
    have hMlen : M.length = D.tail.length := by
      have := congrArg List.length hspec.map_snd; simpa only [List.length_map] using this
    have hDtail_m : D.tail.length ≤ I.m :=
      (terminals_le_numEdges_of_matching hpts_nd hpts_lt hDtail_nd hspec).trans hedges
    have hpts_m : pts.length ≤ I.m :=
      (List.length_filter_le _ _).trans ((glwInv_nonterminals_le_edges hpos hinv).trans hedges)
    have hM_lt : ∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length := fun pt hpt =>
      ⟨hpts_lt pt.1 (hspec.fst_mem pt hpt), hDtail_lt pt.2 (by
        have : pt.2 ∈ M.map Prod.snd := List.mem_map.mpr ⟨pt, hpt, rfl⟩
        rwa [hspec.map_snd] at this)⟩
    have hmin_pos : 2 ≤ D.length → 1 ≤ min I.terminals.length I.m := fun h2 => by
      have h1 : 1 ≤ D.tail.length := by simp only [List.length_tail]; omega
      have hD_k : D.length ≤ I.terminals.length :=
        (hD_nd.subperm fun _ hx => hinv.terminals_sub_orig (hD_sub _ hx)).length_le
      omega
    exact ⟨hD_nd, hD_ne, hD_sub, M, hM_tail, hMlen, hM_lt, hDtail_m, hpts_m, hmin_pos,
      roundAndRemoveState_terminals_lt hwf hD_ne hD_sub⟩

/-! ## Verification of `roundTailMatchCode` and `roundRemoveCode` -/

/-- Helper: loads header word `x.mem (st + c)` into `matchBank F C dst` via `rTmp1` before
continuation `rest`, preserving memory, caller registers `< 16`, and all other `matchBank` slots. -/
private theorem exec_loadHdrToMB_seq (F : FlowOracle) (C : StepCallees)
    {w st c v : ℕ} {x : Data (stepRegs F C)} (dst : Fin (Matching.matchRoutineRegs F))
    (rest : Code .standard (stepRegs F C))
    (hrSt : x.regs (rSt F C) = st) (hfitC : Fits w c) (hfitSt : Fits w (st + c))
    (hmem : x.mem (st + c) = v) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.const (rTmp1 F C) c)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb dst) (rTmp1 F C))) <| rest) x y (T + 3)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      (∀ i : Fin (Matching.matchRoutineRegs F), i ≠ dst → z.regs (mb i) = x.regs (mb i)) ∧
      z.regs (mb dst) = v := by
  intro mb
  have hcal : ∀ (d : Data (stepRegs F C)) (t : Fin (stepRegs F C)) (_ : 16 ≤ t.1) (val : ℕ)
      (r : Fin (stepRegs F C)) (_ : r.1 < 16), (d.set t val).regs r = d.regs r :=
    fun d t ht val r hr => set_regs_ne (by omega) d val
  have hmb : ∀ (i : Fin (Matching.matchRoutineRegs F)), 16 ≤ (mb i).1 := fun i => by
    simp only [mb, matchBank]; omega
  let d1 := x.set (rTmp1 F C) c
  let d2 := d1.set (rTmp1 F C) (d1.regs (rSt F C) + d1.regs (rTmp1 F C))
  let d3 := d2.set (mb dst) (d2.mem (d2.regs (rTmp1 F C)))
  have hst1 : d1.regs (rSt F C) = st :=
    (hcal _ _ (by dsimp only; omega) _ _ (by dsimp only; omega)).trans hrSt
  have hd2T : d2.regs (rTmp1 F C) = st + c := by
    dsimp only [d2]; rw [set_regs_self, hst1]; exact congrArg (st + ·) (set_regs_self _ _ _)
  refine ⟨d3, fun y T hR => ((ExecWithin.const hfitC).seq ((ExecWithin.bin (f := .add) (by
      dsimp only [BinOp.eval]; rw [hst1, set_regs_self]; exact hfitSt)).seq
    (ExecWithin.load.seq hR))).mono (by omega), rfl,
    fun r hr => (hcal _ _ (hmb dst) _ _ hr).trans
      ((hcal _ _ (by dsimp only; omega) _ _ hr).trans
        (hcal _ _ (by dsimp only; omega) _ _ hr)),
    fun i hi => by
      dsimp only [d3, d2, d1]
      rw [set_regs_ne (fun h => hi (matchBank_inj F C (Fin.ext h.symm))),
        set_regs_ne (by simp only [matchBank]; omega),
        set_regs_ne (by simp only [matchBank]; omega)],
    by dsimp only [d3]; rw [set_regs_self, hd2T]; exact hmem⟩

/-- Helper: first 7 staging instructions of `roundTailMatchCode`, loading `(mrN, mrOff, mrEdge)`
into `matchBank F C` before continuation `rest`. -/
private theorem exec_stageRoundTail1_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr3 : ℕ} {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr3 S) (hfit : Fits w fr3)
    (hrSt : x.regs (rSt F C) = st) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 11)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrOff F)) (rTmp1 F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 12)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <| rest) x y (T + 7)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      z.regs (mb (mrN F)) = S.adj.length ∧ z.regs (mb (mrOff F)) = offBase st S.adj.length ∧
      z.regs (mb (mrEdge F)) = edgeBase st S.adj.length := by
  intro mb
  have hse := hS.state_end_le
  have hfitSt : ∀ c ≤ 12, Fits w (st + c) := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfitC : ∀ c ≤ 12, Fits w c := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hN : x.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq
  let d1 := x.set (mb (mrN F)) (x.mem (x.regs (rSt F C)))
  have hd1Cal : ∀ r : Fin (stepRegs F C), r.1 < 16 → d1.regs r = x.regs r :=
    fun r hr => set_regs_ne (by simp only [mb, matchBank]; omega) _ _
  let restEdge : Code .standard (stepRegs F C) :=
    Code.seq (.op (.const (rTmp1 F C) 12)) <|
    Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
    Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <| rest
  obtain ⟨d4, hd4Wrap, hd4Mem, hd4Cal, hd4Mb, hd4Off⟩ := exec_loadHdrToMB_seq F C (mrOff F)
    restEdge ((hd1Cal _ (by dsimp only; omega)).trans hrSt)
    (hfitC 11 (by decide)) (hfitSt 11 (by decide)) hS.header.off_ptr_eq
  obtain ⟨d7, hd7Wrap, hd7Mem, hd7Cal, hd7Mb, hd7Edge⟩ := exec_loadHdrToMB_seq F C (mrEdge F)
    rest ((hd4Cal _ (by dsimp only; omega)).trans ((hd1Cal _ (by dsimp only; omega)).trans hrSt))
    (hfitC 12 (by decide)) (hfitSt 12 (by decide)) (hd4Mem ▸ hS.header.edge_ptr_eq)
  have hne : ∀ a b : Fin (Matching.matchRoutineRegs F), a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h heq => h (congrArg Fin.val heq)
  exact ⟨d7, fun y T hR => (ExecWithin.load.seq (hd4Wrap y (T + 3) (hd7Wrap y T hR))).mono
      (by omega), hd7Mem.trans hd4Mem,
    fun r hr => (hd7Cal r hr).trans ((hd4Cal r hr).trans (hd1Cal r hr)),
    by rw [hd7Mb _ (hne _ _ (by dsimp only; omega)), hd4Mb _ (hne _ _ (by dsimp only; omega)),
      set_regs_self, hrSt]; exact hN,
    by rw [hd7Mb _ (hne _ _ (by dsimp only; omega)), hd4Off], hd7Edge⟩

/-- Helper: final 5 staging instructions of `roundTailMatchCode`, writing `(mrPsPtr, mrPsLen,
mrTsPtr, mrTsLen, mrFr)` into `matchBank F C` while preserving caller registers `< 16` and earlier
`matchBank` slots. -/
private theorem exec_stageRoundTail2_seq (F : FlowOracle) (C : StepCallees)
    {w fr3 dPtr ptsPtr ptsLen dTailLen : ℕ} {d7 : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C)) (hdPtr1 : Fits w (dPtr + 1))
    (hrFr : d7.regs (rFr F C) = fr3) (hrOne : d7.regs (rOne F C) = 1)
    (hrDPtr : d7.regs (rDPtr F C) = dPtr) (hrPtsPtr : d7.regs (rPtsPtr F C) = ptsPtr)
    (hrPtsLen : d7.regs (rPtsLen F C) = ptsLen) (hrMLen : d7.regs (rMLen F C) = dTailLen) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.copy (mb (mrPsPtr F)) (rPtsPtr F C))) <|
           Code.seq (.op (.copy (mb (mrPsLen F)) (rPtsLen F C))) <|
           Code.seq (.op (.bin .add (mb (mrTsPtr F)) (rDPtr F C) (rOne F C))) <|
           Code.seq (.op (.copy (mb (mrTsLen F)) (rMLen F C))) <|
           Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest) d7 y (T + 5)) ∧
      z.mem = d7.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = d7.regs r) ∧
      (∀ i : Fin (Matching.matchRoutineRegs F), i.1 < 3 → z.regs (mb i) = d7.regs (mb i)) ∧
      z.regs (mb (mrPsPtr F)) = ptsPtr ∧ z.regs (mb (mrPsLen F)) = ptsLen ∧
      z.regs (mb (mrTsPtr F)) = dPtr + 1 ∧ z.regs (mb (mrTsLen F)) = dTailLen ∧
      z.regs (mb (mrFr F)) = fr3 := by
  intro mb
  let d8 := d7.set (mb (mrPsPtr F)) (d7.regs (rPtsPtr F C))
  let d9 := d8.set (mb (mrPsLen F)) (d8.regs (rPtsLen F C))
  let d10 := d9.set (mb (mrTsPtr F)) (d9.regs (rDPtr F C) + d9.regs (rOne F C))
  let d11 := d10.set (mb (mrTsLen F)) (d10.regs (rMLen F C))
  let d12 := d11.set (mb (mrFr F)) (d11.regs (rFr F C))
  have hcal : ∀ (d : Data (stepRegs F C)) (i : Fin (Matching.matchRoutineRegs F)) (v : ℕ)
      (r : Fin (stepRegs F C)), r.1 < 16 → (d.set (mb i) v).regs r = d.regs r :=
    fun d i v r hr => set_regs_ne (by simp only [mb, matchBank]; omega) d v
  have h8 : ∀ r : Fin (stepRegs F C), r.1 < 16 → d8.regs r = d7.regs r := fun r hr =>
    hcal _ _ _ _ hr
  have h9 : ∀ r : Fin (stepRegs F C), r.1 < 16 → d9.regs r = d7.regs r := fun r hr =>
    (hcal _ _ _ _ hr).trans (h8 r hr)
  have h10 : ∀ r : Fin (stepRegs F C), r.1 < 16 → d10.regs r = d7.regs r := fun r hr =>
    (hcal _ _ _ _ hr).trans (h9 r hr)
  have h11 : ∀ r : Fin (stepRegs F C), r.1 < 16 → d11.regs r = d7.regs r := fun r hr =>
    (hcal _ _ _ _ hr).trans (h10 r hr)
  have hdp9 := h9 (rDPtr F C) (by dsimp only; omega)
  have ho9 := h9 (rOne F C) (by dsimp only; omega)
  refine ⟨d12, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq ((ExecWithin.bin (f := .add)
      (by dsimp only [BinOp.eval]; rw [hdp9, hrDPtr, ho9, hrOne]; exact hdPtr1)).seq
    (ExecWithin.copy.seq (ExecWithin.copy.seq hR))))).mono (by omega), rfl,
    fun r hr => (hcal _ _ _ _ hr).trans (h11 r hr),
    fun i hi => by
      dsimp only [d12, d11, d10, d9, d8]
      repeat rw [set_regs_ne (by simp only [mb, matchBank]; omega)],
    by dsimp only [d12, d11, d10, d9, d8]
       repeat rw [set_regs_ne (by simp only [mb, matchBank]; omega)]
       rw [set_regs_self, hrPtsPtr],
    by dsimp only [d12, d11, d10, d9]
       repeat rw [set_regs_ne (by simp only [mb, matchBank]; omega)]
       rw [set_regs_self, h8 _ (by dsimp only; omega), hrPtsLen],
    by dsimp only [d12, d11, d10]
       repeat rw [set_regs_ne (by simp only [mb, matchBank]; omega)]
       rw [set_regs_self, hdp9, hrDPtr, ho9, hrOne],
    by dsimp only [d12, d11]
       rw [set_regs_ne (by simp only [mb, matchBank]; omega), set_regs_self,
         h10 _ (by dsimp only; omega), hrMLen],
    by dsimp only [d12]; rw [set_regs_self, h11 _ (by dsimp only; omega), hrFr]⟩

/-- Helper: execute the 12 staging instructions of `roundTailMatchCode` before continuation
`rest`. -/
private theorem exec_stageRoundTail_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr3 dPtr ptsPtr ptsLen dTailLen : ℕ} {S : Algorithm.GLWState}
    {x : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (hS : HoldsState x.mem st ℓ capE fr3 S) (hfit : Fits w fr3)
    (hdPtr1 : Fits w (dPtr + 1))
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr3)
    (hrOne : x.regs (rOne F C) = 1) (hrDPtr : x.regs (rDPtr F C) = dPtr)
    (hrPtsPtr : x.regs (rPtsPtr F C) = ptsPtr) (hrPtsLen : x.regs (rPtsLen F C) = ptsLen)
    (hrMLen : x.regs (rMLen F C) = dTailLen) :
    let mb := matchBank F C
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.load (mb (mrN F)) (rSt F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 11)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrOff F)) (rTmp1 F C))) <|
           Code.seq (.op (.const (rTmp1 F C) 12)) <|
           Code.seq (.op (.bin .add (rTmp1 F C) (rSt F C) (rTmp1 F C))) <|
           Code.seq (.op (.load (mb (mrEdge F)) (rTmp1 F C))) <|
           Code.seq (.op (.copy (mb (mrPsPtr F)) (rPtsPtr F C))) <|
           Code.seq (.op (.copy (mb (mrPsLen F)) (rPtsLen F C))) <|
           Code.seq (.op (.bin .add (mb (mrTsPtr F)) (rDPtr F C) (rOne F C))) <|
           Code.seq (.op (.copy (mb (mrTsLen F)) (rMLen F C))) <|
           Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest) x y (T + 12)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 16 → z.regs r = x.regs r) ∧
      z.regs (mb (mrN F)) = S.adj.length ∧ z.regs (mb (mrOff F)) = offBase st S.adj.length ∧
      z.regs (mb (mrEdge F)) = edgeBase st S.adj.length ∧ z.regs (mb (mrPsPtr F)) = ptsPtr ∧
      z.regs (mb (mrPsLen F)) = ptsLen ∧ z.regs (mb (mrTsPtr F)) = dPtr + 1 ∧
      z.regs (mb (mrTsLen F)) = dTailLen ∧ z.regs (mb (mrFr F)) = fr3 := by
  intro mb
  let tail : Code .standard (stepRegs F C) :=
    Code.seq (.op (.copy (mb (mrPsPtr F)) (rPtsPtr F C))) <|
    Code.seq (.op (.copy (mb (mrPsLen F)) (rPtsLen F C))) <|
    Code.seq (.op (.bin .add (mb (mrTsPtr F)) (rDPtr F C) (rOne F C))) <|
    Code.seq (.op (.copy (mb (mrTsLen F)) (rMLen F C))) <|
    Code.seq (.op (.copy (mb (mrFr F)) (rFr F C))) <| rest
  obtain ⟨d7, hd7Wrap, hd7Mem, hd7Cal, hd7N, hd7Off, hd7Edge⟩ :=
    exec_stageRoundTail1_seq F C tail hS hfit hrSt
  obtain ⟨d12, hd12Wrap, hd12Mem, hd12Cal, hd12Mb, hPsP, hPsL, hTsP, hTsL, hFr⟩ :=
    exec_stageRoundTail2_seq F C rest hdPtr1
      ((hd7Cal _ (by dsimp only; omega)).trans hrFr)
      ((hd7Cal _ (by dsimp only; omega)).trans hrOne)
      ((hd7Cal _ (by dsimp only; omega)).trans hrDPtr)
      ((hd7Cal _ (by dsimp only; omega)).trans hrPtsPtr)
      ((hd7Cal _ (by dsimp only; omega)).trans hrPtsLen)
      ((hd7Cal _ (by dsimp only; omega)).trans hrMLen)
  exact ⟨d12, fun y T hR => (hd7Wrap y (T + 5) (hd12Wrap y T hR)).mono (by omega),
    hd12Mem.trans hd7Mem, fun r hr => (hd12Cal r hr).trans (hd7Cal r hr),
    (hd12Mb (mrN F) (by dsimp only; omega)).trans hd7N,
    (hd12Mb (mrOff F) (by dsimp only; omega)).trans hd7Off,
    (hd12Mb (mrEdge F) (by dsimp only; omega)).trans hd7Edge, hPsP, hPsL, hTsP, hTsL, hFr⟩

/-- Helper: real-arithmetic time bound for `exec_roundTailMatch`. -/
private theorem roundTailMatch_time_le (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {D pts : List ℕ} {Tmatch : ℕ}
    (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ p ∈ pts, p < S.adj.length)
    (hpts_m : pts.length ≤ I.m) (hDtail_m : D.tail.length ≤ I.m)
    (henc_lin : (matchingFlowInstance S.adj pts D.tail).encode.length + 1 ≤ 28 * (I.n + I.m + 1))
    (hTmatch : (Tmatch : ℝ) ≤
        ((21 * S.adj.length + 87 * pts.length + 90 * Matching.psDegSum S.adj pts +
          85 * D.tail.length + 275 : ℕ) : ℝ) +
        (flowCallConst F : ℝ) *
          (timeBound F.K F.ε (matchingFlowInstance S.adj pts D.tail) +
            ((matchingFlowInstance S.adj pts D.tail).encode.length : ℝ) + 1)) :
    ((Tmatch + 2 + 12 : ℕ) : ℝ) ≤ (28 * flowCallConst F + 295 : ℕ) *
      (timeBound F.K F.ε (matchingFlowInstance S.adj pts D.tail) + ((I.n : ℝ) + I.m + 1)) := by
  have hdeg : Matching.psDegSum S.adj pts ≤ I.m :=
    (Matching.psDegSum_le_edgeCount hpts_nd hpts_lt).trans hedges
  have hT_nat : 14 + (21 * S.adj.length + 87 * pts.length + 90 * Matching.psDegSum S.adj pts +
      85 * D.tail.length + 275) ≤ 295 * (I.n + I.m + 1) := by have := hinv.adj_len; omega
  have hT_nat_r : ((14 + (21 * S.adj.length + 87 * pts.length + 90 * Matching.psDegSum S.adj pts +
      85 * D.tail.length + 275) : ℕ) : ℝ) ≤ (295 : ℝ) * ((I.n : ℝ) + I.m + 1) := by
    exact_mod_cast hT_nat
  have henc_r : (((matchingFlowInstance S.adj pts D.tail).encode.length + 1 : ℕ) : ℝ) ≤
      (28 : ℝ) * ((I.n : ℝ) + I.m + 1) := by exact_mod_cast henc_lin
  have htb_nn : (0 : ℝ) ≤ timeBound F.K F.ε (matchingFlowInstance S.adj pts D.tail) :=
    timeBound_nonneg F _
  have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hnm_nn : (0 : ℝ) ≤ (I.n : ℝ) + I.m + 1 := by positivity
  push_cast at hTmatch hT_nat_r henc_r ⊢
  nlinarith only [hTmatch, hT_nat_r, henc_r, htb_nn, hfc_nn, hnm_nn]

/-- Helper: bounds needed for `Matching.matchingRoutineCSR_spec` inside `exec_roundTailMatch`. -/
private theorem exec_roundTailMatch_prep (F : FlowOracle) {I : WeightedInstance}
    {st ℓ fr3 dPtr ptsPtr L : ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {mem : ℕ → ℕ}
    (hwf : StateWellFormed S) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals) (hD2 : 2 ≤ D.length)
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ p ∈ pts, p < S.adj.length)
    (hpts_m : pts.length ≤ I.m) (hDtail_m : D.tail.length ≤ I.m)
    (hS : HoldsState mem st ℓ I.m fr3 S)
    (hdEnd : dPtr + D.length ≤ fr3) (hptsEnd : ptsPtr + pts.length ≤ fr3) :
    (∀ t ∈ D.tail, t < S.adj.length) ∧ D.tail.length ≤ I.terminals.length ∧
      (matchingFlowInstance S.adj pts D.tail).bitLength ≤ 48 * L ^ 2 ∧
      (matchingFlowInstance S.adj pts D.tail).encode.length + 1 ≤ 28 * (I.n + I.m + 1) ∧
      Matching.matchingFrontierDelta F S.adj pts D.tail ≤ 2 * (L + 1) ^ (F.c * 7) ∧
      (offBase st S.adj.length + S.adj.length + 1 ≤ fr3 ∧
       edgeBase st S.adj.length + edgeCount S.adj ≤ fr3 ∧
       ptsPtr + pts.length ≤ fr3 ∧ (dPtr + 1) + D.tail.length ≤ fr3) := by
  have hDtail_lt : ∀ t ∈ D.tail, t < S.adj.length := fun t ht =>
    hwf.terminals_lt t (hD_sub t ((List.tail_sublist D).subset ht))
  have hDtail_k : D.tail.length ≤ I.terminals.length := by
    have hDk := (hD_nd.subperm fun _ ht => hinv.terminals_sub_orig (hD_sub _ ht)).length_le
    simp only [List.length_tail]; omega
  obtain ⟨hbl_sq, _, henc_lin⟩ := matchingEncode_size_le_sq (I := I) (le_of_eq hinv.adj_len) hedges
    hpts_nd hpts_lt hDtail_lt hpts_m hDtail_m hL_ge
  have hdelta := matchingFrontierDelta_le_pow F (I := I) (le_of_eq hinv.adj_len) hedges
    hpts_nd hpts_lt hDtail_lt hpts_m hDtail_m hL_ge
  have hbelow : offBase st S.adj.length + S.adj.length + 1 ≤ fr3 ∧
      edgeBase st S.adj.length + edgeCount S.adj ≤ fr3 ∧
      ptsPtr + pts.length ≤ fr3 ∧ (dPtr + 1) + D.tail.length ≤ fr3 := by
    have hse := hS.state_end_le; have hcapE := hS.edges_le_cap
    have hec : edgeCount S.adj = Algorithm.numEdges S.adj := rfl
    dsimp only [offBase, edgeBase, stateEnd] at hse ⊢; simp only [List.length_tail]; omega
  exact ⟨hDtail_lt, hDtail_k, hbl_sq, henc_lin, hdelta, hbelow⟩

/-- Helper: execute `roundTailMatchCode F C` when `2 ≤ D.length`. -/
private theorem exec_roundTailMatch (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr3 dPtr ptsPtr L : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)} {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals) (hD2 : 2 ≤ D.length)
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ p ∈ pts, p < S.adj.length)
    (hpts_m : pts.length ≤ I.m) (hDtail_m : D.tail.length ≤ I.m)
    (hM_eq : flowMatchingOracle F S.adj pts D.tail = some M)
    (hS : HoldsState x.mem st ℓ I.m fr3 S)
    (hD : Block.HoldsList dPtr D x.mem) (hdEnd : dPtr + D.length ≤ fr3)
    (hPts : Block.HoldsList ptsPtr pts x.mem) (hptsEnd : ptsPtr + pts.length ≤ fr3)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr3)
    (hrOne : x.regs (rOne F C) = 1) (hrDPtr : x.regs (rDPtr F C) = dPtr)
    (hrPtsPtr : x.regs (rPtsPtr F C) = ptsPtr) (hrPtsLen : x.regs (rPtsLen F C) = pts.length)
    (hrMLen : x.regs (rMLen F C) = D.tail.length)
    (hwin : fr3 + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w) :
    let inst := matchingFlowInstance S.adj pts D.tail
    ∃ y fr4 T,
      ExecWithin w (roundTailMatchCode F C) x y T ∧
      HoldsState y.mem st ℓ I.m fr4 S ∧
      Matching.HoldsMatching y.mem (y.regs (rMPtr F C)) M ∧
      y.regs (rMPtr F C) + 2 * M.length ≤ fr4 ∧
      (∀ a < fr3, y.mem a = x.mem a) ∧
      (∀ a, fr4 ≤ a → y.mem a = 0) ∧
      (∀ r : Fin (stepRegs F C), r.1 < 16 → r ≠ rFr F C → r ≠ rMPtr F C → y.regs r = x.regs r) ∧
      y.regs (rFr F C) = fr4 ∧
      fr3 ≤ fr4 ∧ fr4 ≤ fr3 + 2 * (L + 1) ^ (F.c * 7) ∧
      MatchingFlowSize inst I.n I.m I.terminals.length ∧
      (T : ℝ) ≤ (28 * flowCallConst F + 295 : ℕ) *
        (timeBound F.K F.ε inst + ((I.n : ℝ) + I.m + 1)) := by
  intro inst
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  have hL3 : 3 ≤ L := by omega
  obtain ⟨hDtail_lt, hDtail_k, hbl_sq, henc_lin, hdelta, hbelow⟩ := exec_roundTailMatch_prep F hwf
    hinv hedges hL_ge hD_nd hD_sub hD2 hpts_nd hpts_lt hpts_m hDtail_m hS hdEnd hptsEnd
  have hfit3 : Fits w fr3 := fits_iff.mpr (by omega)
  let mb := matchBank F C
  let tailC : Code .standard (stepRegs F C) :=
    Code.seq ((Matching.matchingRoutineCSR F).rename mb) <|
    Code.seq (.op (.copy (rFr F C) (mb (mrFr F)))) <| .op (.copy (rMPtr F C) (mb (mrOutPtr F)))
  obtain ⟨c1, hc1Wrap, hc1Mem, hc1Cal, hc1N, hc1Off, hc1Edge, hc1PsP, hc1PsL, hc1TsP, hc1TsL,
      hc1Fr⟩ := exec_stageRoundTail_seq F C tailC hS hfit3 (hfit3.of_le (by omega)) hrSt hrFr
    hrOne hrDPtr hrPtsPtr hrPtsLen hrMLen
  obtain ⟨c2₀, Tmatch, hc2₀, hMP₀, hTmatch⟩ :=
    Matching.matchingRoutineCSR_spec F (x := c1.comap mb)
      ⟨hc1N, hc1Off, hc1Edge, hc1PsP, hc1PsL, hc1TsP, hc1TsL, hc1Fr⟩
      (hc1Mem ▸ hS.csr) (hc1Mem ▸ hPts) (hc1Mem ▸ holdsList_tail hD)
      hpts_nd hpts_lt hDtail_lt hwf.adj_lt hbelow (hc1Mem ▸ hS.zero_above)
      (by omega) (bitLength_lt_of_match_window hL3 hbl_sq hwin)
  obtain ⟨c2, hc2Exec, hMP, hc2Frame⟩ :=
    ExecWithin.rename_post (matchBank_inj F C) ⟨c2₀, hc2₀, hMP₀⟩
  let y1 := c2.set (rFr F C) (c2.regs (mb (mrFr F)))
  let y := y1.set (rMPtr F C) (y1.regs (mb (mrOutPtr F)))
  set fr4 := c2.regs (mb (mrFr F))
  obtain ⟨_, hMEnd, hHM⟩ := hMP.holds_some M ((hC.matchingOracle_eq S.adj pts D.tail).trans hM_eq)
  have hyMPtr : y.regs (rMPtr F C) = c2.regs (mb (mrOutPtr F)) := by
    dsimp only [y, y1]; rw [set_regs_self, set_regs_ne (by simp only [mb, matchBank]; omega)]
  have hyPre : ∀ a < fr3, y.mem a = x.mem a := fun a ha =>
    (hMP.frame_below a ha).trans (by rw [Data.comap_mem, hc1Mem])
  exact ⟨y, fr4, Tmatch + 2 + 12,
    hc1Wrap y (Tmatch + 2) ((hc2Exec.seq (ExecWithin.copy.seq ExecWithin.copy)).mono (by omega)),
    hS.frame_above_fr hwf hMP.fr_ge hyPre (fun a ha => hMP.zero_above a ha),
    hyMPtr ▸ hHM, hyMPtr ▸ hMEnd, hyPre, fun a ha => hMP.zero_above a ha,
    fun r hr hne1 hne2 => by
      dsimp only [y, y1]
      rw [set_regs_ne (fun h => hne2 (Fin.ext h.symm)),
        set_regs_ne (fun h => hne1 (Fin.ext h.symm)),
        hc2Frame r fun j => matchBank_ne_caller F C j (by omega), hc1Cal r hr],
    by dsimp only [y, y1]; rw [set_regs_ne (by dsimp only; omega), set_regs_self], hMP.fr_ge,
    by have := hMP.fr_le; dsimp only [Data.comap, Function.comp_apply, fr4, mb] at this ⊢; omega,
    Matching.matchingFlowSize_of_bounds (le_of_eq hinv.adj_len) hedges hpts_nd hpts_lt hpts_m
      hDtail_m hDtail_k,
    roundTailMatch_time_le F hinv hedges hpts_nd hpts_lt hpts_m hDtail_m henc_lin hTmatch⟩

/-- Intermediate postcondition after running `hallSet`, loading `tD`, running `buildPtsCode`,
and computing `rMLen = D.length - 1`. -/
private structure HallPtsPost (F : FlowOracle) (C : StepCallees) (I : WeightedInstance)
    (st ℓ fr1 L : ℕ) (S : Algorithm.GLWState) (D pts : List ℕ) (z : Data (stepRegs F C))
    (fr3 Thall : ℕ) (hallCalls : List MinCostFlow.Instance) : Prop where
  holdsState : HoldsState z.mem st ℓ I.m fr3 S
  holds_D : Block.HoldsList (z.regs (rDPtr F C)) D z.mem
  dPtr_ge : fr1 ≤ z.regs (rDPtr F C)
  dPtr_end : z.regs (rDPtr F C) + D.length ≤ fr3
  holds_pts : Block.HoldsList (z.regs (rPtsPtr F C)) pts z.mem
  ptsPtr_ge : fr1 ≤ z.regs (rPtsPtr F C)
  ptsPtr_end : z.regs (rPtsPtr F C) + pts.length ≤ fr3
  regs_rSt_eq : z.regs (rSt F C) = st
  regs_rFr_eq : z.regs (rFr F C) = fr3
  regs_rZero_eq : z.regs (rZero F C) = 0
  regs_rOne_eq : z.regs (rOne F C) = 1
  regs_rDLen_eq : z.regs (rDLen F C) = D.length
  regs_rTD_eq : z.regs (rTD F C) = D.headD 0
  regs_rPtsLen_eq : z.regs (rPtsLen F C) = pts.length
  regs_rMLen_eq : z.regs (rMLen F C) = D.tail.length
  fr_ge : fr1 ≤ fr3
  fr_le : fr3 ≤ fr1 + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr + 2 * S.adj.length
  calls_len : hallCalls.length ≤ C.hallSet.cCalls * (min I.terminals.length I.m) ^ 2
  calls_size : ∀ inst ∈ hallCalls, MatchingFlowSize inst I.n I.m I.terminals.length
  time_le : (Thall : ℝ) ≤ (C.hallSet.cTime : ℝ) *
    ((hallCalls.map (timeBound F.K F.ε)).sum +
      ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
      ((I.n : ℝ) + I.m + 1))

/-- Helper: extracts `(rDPtr, rDLen, rFr)` from `hallBank F C` and loads `rTD = *rDPtr` before
continuation `rest`. -/
private theorem exec_hallExtract_seq (F : FlowOracle) (C : StepCallees)
    {w st fr2 dLen tD : ℕ} {b : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (hbSt : b.regs (rSt F C) = st) (hbZero : b.regs (rZero F C) = 0)
    (hbOne : b.regs (rOne F C) = 1)
    (hbOutLen : b.regs (hallBank F C C.hallSet.rOutLen) = dLen)
    (hbFr : b.regs (hallBank F C C.hallSet.rFr) = fr2)
    (hbTD : b.mem (b.regs (hallBank F C C.hallSet.rOutPtr)) = tD) :
    let hb := hallBank F C
    ∃ c4 : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest c4 y T →
        ExecWithin w
          (Code.seq (.op (.copy (rDPtr F C) (hb C.hallSet.rOutPtr))) <|
           Code.seq (.op (.copy (rDLen F C) (hb C.hallSet.rOutLen))) <|
           Code.seq (.op (.copy (rFr F C) (hb C.hallSet.rFr))) <|
           Code.seq (.op (.load (rTD F C) (rDPtr F C))) <| rest) b y (T + 4)) ∧
      c4.mem = b.mem ∧ c4.regs (rDPtr F C) = b.regs (hb C.hallSet.rOutPtr) ∧
      c4.regs (rSt F C) = st ∧ c4.regs (rFr F C) = fr2 ∧ c4.regs (rZero F C) = 0 ∧
      c4.regs (rOne F C) = 1 ∧ c4.regs (rDLen F C) = dLen ∧ c4.regs (rTD F C) = tD := by
  intro hb
  let c1 := b.set (rDPtr F C) (b.regs (hb C.hallSet.rOutPtr))
  let c2 := c1.set (rDLen F C) (c1.regs (hb C.hallSet.rOutLen))
  let c3 := c2.set (rFr F C) (c2.regs (hb C.hallSet.rFr))
  let c4 := c3.set (rTD F C) (c3.mem (c3.regs (rDPtr F C)))
  refine ⟨c4, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.load.seq hR)))).mono (by omega), rfl,
    by dsimp only [c4, c3, c2, c1]; repeat rw [set_regs_ne (by dsimp only; omega)]
       rw [set_regs_self],
    by dsimp only [c4, c3, c2, c1]; repeat rw [set_regs_ne (by dsimp only; omega)]
       exact hbSt,
    by dsimp only [c4, c3, c2, c1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [hb, hallBank]; omega),
         set_regs_ne (by simp only [hb, hallBank]; omega)]; exact hbFr,
    by dsimp only [c4, c3, c2, c1]; repeat rw [set_regs_ne (by dsimp only; omega)]
       exact hbZero,
    by dsimp only [c4, c3, c2, c1]; repeat rw [set_regs_ne (by dsimp only; omega)]
       exact hbOne,
    by dsimp only [c4, c3, c2, c1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [hb, hallBank]; omega)]; exact hbOutLen,
    by dsimp only [c4, c3, c2, c1, Data.set_mem]
       rw [set_regs_self, set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega),
         set_regs_self]; exact hbTD⟩

/-- Helper: runs `C.hallSet.code` in `hallBank F C`, extracts `(rDPtr, rDLen, rFr)`, and loads
`rTD = D.headD 0` before continuation `rest`. -/
private theorem exec_hallPhase_seq (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr1 L : ℕ} {S : Algorithm.GLWState}
    {x : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = none)
    (hS : HoldsState x.mem st ℓ I.m fr1 S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr1)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1)
    (hwin : fr1 + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr < 2 ^ w) :
    let D := S.hallDeficientSetWith (flowMatchingOracle F)
    let hb := hallBank F C
    ∃ (c4 : Data (stepRegs F C)) (fr2 Thall : ℕ) (hallCalls : List MinCostFlow.Instance),
      (∀ y T, ExecWithin w rest c4 y T →
        ExecWithin w
          (Code.seq (.op (.copy (hb C.hallSet.rSt) (rSt F C))) <|
           Code.seq (.op (.copy (hb C.hallSet.rFr) (rFr F C))) <|
           Code.seq (C.hallSet.code.rename hb) <|
           Code.seq (.op (.copy (rDPtr F C) (hb C.hallSet.rOutPtr))) <|
           Code.seq (.op (.copy (rDLen F C) (hb C.hallSet.rOutLen))) <|
           Code.seq (.op (.copy (rFr F C) (hb C.hallSet.rFr))) <|
           Code.seq (.op (.load (rTD F C) (rDPtr F C))) <| rest)
          x y (Thall + 6 + T)) ∧
      HoldsState c4.mem st ℓ I.m fr2 S ∧
      Block.HoldsList (c4.regs (rDPtr F C)) D c4.mem ∧
      fr1 ≤ c4.regs (rDPtr F C) ∧ c4.regs (rDPtr F C) + D.length ≤ fr2 ∧
      c4.regs (rSt F C) = st ∧ c4.regs (rFr F C) = fr2 ∧
      c4.regs (rZero F C) = 0 ∧ c4.regs (rOne F C) = 1 ∧
      c4.regs (rDLen F C) = D.length ∧ c4.regs (rTD F C) = D.headD 0 ∧
      fr1 ≤ fr2 ∧ fr2 ≤ fr1 + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr ∧
      hallCalls.length ≤ C.hallSet.cCalls * (min I.terminals.length I.m) ^ 2 ∧
      (∀ inst ∈ hallCalls, MatchingFlowSize inst I.n I.m I.terminals.length) ∧
      (Thall : ℝ) ≤ (C.hallSet.cTime : ℝ) *
        ((hallCalls.map (timeBound F.K F.ε)).sum +
          ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) := by
  intro D hb
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  have hDeq : S.hallDeficientSetWith (Matching.ramMatchingOracle F) = D := by
    dsimp only [D]; congr 1; funext a b c; exact hC.matchingOracle_eq a b c
  obtain ⟨_, hD_ne, _, _⟩ :=
    hallDeficientSetWith_spec (flowMatchingOracle_isMatchingOracle F) hinv hmatch
  let a1 := x.set (hb C.hallSet.rSt) (x.regs (rSt F C))
  let a2 := a1.set (hb C.hallSet.rFr) (a1.regs (rFr F C))
  have ha2St : a2.regs (hb C.hallSet.rSt) = st := by
    dsimp only [a2, a1]
    rw [set_regs_ne (by simp only [hb, hallBank]
                        intro h; exact hC.hallSet_spec.rSt_ne_rFr (Fin.ext (by omega)).symm),
      set_regs_self, hrSt]
  have ha2Fr : a2.regs (hb C.hallSet.rFr) = fr1 := by
    dsimp only [a2, a1]; rw [set_regs_self, set_regs_ne (by simp only [hb, hallBank]; omega), hrFr]
  obtain ⟨b₀, fr2, Thall, hallCalls, hb₀, hHP₀⟩ :=
    hC.hallSet_spec.exec (w := w) hval hpos hinv halive hedges hL_ge (x := a2.comap hb) hS ha2St
      ha2Fr hwin
  obtain ⟨b, hbExec, hHP, hbFrame⟩ := ExecWithin.rename_post
    (Q := fun s => HallSetPost F C.hallSet I st fr1 L S x.mem s fr2 Thall hallCalls)
    (hallBank_inj F C) ⟨b₀, hb₀, hHP₀⟩
  have hbCal : ∀ r : Fin (stepRegs F C), r.1 < 18 → b.regs r = x.regs r := fun r hr => by
    rw [hbFrame r fun j => hallBank_ne_caller F C j hr]; dsimp only [a2, a1]
    rw [set_regs_ne (by simp only [hb, hallBank]; omega),
      set_regs_ne (by simp only [hb, hallBank]; omega)]
  have hHoldD : Block.HoldsList (b.regs (hb C.hallSet.rOutPtr)) D b.mem := hDeq ▸ hHP.holds_D
  have hTDVal : b.mem (b.regs (hb C.hallSet.rOutPtr)) = D.headD 0 := by
    cases hD' : D with
    | nil => exact absurd hD' hD_ne
    | cons a xs =>
      have h0 := hHoldD.get 0 (by rw [hD']; simp only [List.length_cons]; omega)
      simpa only [hD', add_zero, List.getElem_cons_zero, List.headD_cons] using h0
  obtain ⟨c4, hc4Wrap, hc4Mem, hc4DPtr, hc4St, hc4Fr, hc4Zero, hc4One, hc4DLen, hc4TD⟩ :=
    exec_hallExtract_seq F C rest ((hbCal _ (by dsimp only; omega)).trans hrSt)
      ((hbCal _ (by dsimp only; omega)).trans hrZero)
      ((hbCal _ (by dsimp only; omega)).trans hrOne) (hDeq ▸ hHP.regs_rOutLen_eq) hHP.regs_rFr_eq
      hTDVal
  exact ⟨c4, fr2, Thall, hallCalls, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq
      (hbExec.seq (hc4Wrap y T hR)))).mono (by omega),
    hc4Mem ▸ hS.frame_above_fr hwf hHP.fr_ge hHP.frame_below hHP.zero_above,
    hc4Mem ▸ hc4DPtr ▸ hHoldD, hc4DPtr ▸ hHP.outPtr_ge, hc4DPtr ▸ (hDeq ▸ hHP.outPtr_end),
    hc4St, hc4Fr, hc4Zero, hc4One, hc4DLen, hc4TD,
    hHP.fr_ge, hHP.fr_le, hHP.calls_len, hHP.calls_size, hHP.time_le⟩

/-- Helper: extracts `(rPtsPtr, rPtsLen, rFr)` from `smallBank` (`21`) after `buildPtsCode` and
computes `rMLen = D.length - 1` before continuation `rest`. -/
private theorem exec_ptsExtract_seq (F : FlowOracle) (C : StepCallees)
    {w st ptsPtr ptsLen fr3 dLen tD : ℕ} {p : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C)) (hfitMLen : Fits w (dLen - 1))
    (hpSt : p.regs (rSt F C) = st) (hpZero : p.regs (rZero F C) = 0)
    (hpOne : p.regs (rOne F C) = 1) (hpDLen : p.regs (rDLen F C) = dLen)
    (hpTD : p.regs (rTD F C) = tD)
    (hpPtsP : p.regs (smallBank F C (by decide : 21 ≤ 23) BuildPtsReg.rPtsPtr) = ptsPtr)
    (hpPtsL : p.regs (smallBank F C (by decide : 21 ≤ 23) BuildPtsReg.rPtsLen) = ptsLen)
    (hpFr : p.regs (smallBank F C (by decide : 21 ≤ 23) BuildPtsReg.rFr) = fr3) :
    let sbPts := smallBank F C (by decide : 21 ≤ 23)
    ∃ z, (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.copy (rPtsPtr F C) (sbPts BuildPtsReg.rPtsPtr))) <|
           Code.seq (.op (.copy (rPtsLen F C) (sbPts BuildPtsReg.rPtsLen))) <|
           Code.seq (.op (.copy (rFr F C) (sbPts BuildPtsReg.rFr))) <|
           Code.seq (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) <| rest) p y (T + 4)) ∧
      z.mem = p.mem ∧ z.regs (rDPtr F C) = p.regs (rDPtr F C) ∧
      z.regs (rPtsPtr F C) = ptsPtr ∧ z.regs (rSt F C) = st ∧ z.regs (rFr F C) = fr3 ∧
      z.regs (rZero F C) = 0 ∧ z.regs (rOne F C) = 1 ∧ z.regs (rDLen F C) = dLen ∧
      z.regs (rTD F C) = tD ∧ z.regs (rPtsLen F C) = ptsLen ∧ z.regs (rMLen F C) = dLen - 1 := by
  intro sbPts
  let z1 := p.set (rPtsPtr F C) (p.regs (sbPts BuildPtsReg.rPtsPtr))
  let z2 := z1.set (rPtsLen F C) (z1.regs (sbPts BuildPtsReg.rPtsLen))
  let z3 := z2.set (rFr F C) (z2.regs (sbPts BuildPtsReg.rFr))
  let z := z3.set (rMLen F C) (z3.regs (rDLen F C) - z3.regs (rOne F C))
  have hz3K : ∀ r : Fin (stepRegs F C),
      r ≠ rPtsPtr F C → r ≠ rPtsLen F C → r ≠ rFr F C → z3.regs r = p.regs r :=
    fun r h1 h2 h3 => by
      dsimp only [z3, z2, z1]
      rw [set_regs_ne (fun h => h3 (Fin.ext h.symm)),
        set_regs_ne (fun h => h2 (Fin.ext h.symm)), set_regs_ne (fun h => h1 (Fin.ext h.symm))]
  have hz3DLen : z3.regs (rDLen F C) = dLen :=
    (hz3K _ (stepReg_ne (by dsimp only; omega)) (stepReg_ne (by dsimp only; omega))
      (stepReg_ne (by dsimp only; omega))).trans hpDLen
  have hz3One : z3.regs (rOne F C) = 1 :=
    (hz3K _ (stepReg_ne (by dsimp only; omega)) (stepReg_ne (by dsimp only; omega))
      (stepReg_ne (by dsimp only; omega))).trans hpOne
  have hSub : ExecWithin (B := .standard) w
      (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) z3 z 1 :=
    ExecWithin.bin (f := .sub) (by dsimp only [BinOp.eval]; rw [hz3DLen, hz3One]; exact hfitMLen)
  refine ⟨z, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq (hSub.seq hR)))).mono (by omega), rfl,
    by dsimp only [z]; rw [set_regs_ne (by dsimp only; omega)]
       exact hz3K _ (stepReg_ne (by dsimp only; omega)) (stepReg_ne (by dsimp only; omega))
         (stepReg_ne (by dsimp only; omega)),
    by dsimp only [z, z3, z2, z1]; repeat rw [set_regs_ne (by dsimp only; omega)]
       rw [set_regs_self]; exact hpPtsP,
    by dsimp only [z]; rw [set_regs_ne (by dsimp only; omega)]
       exact (hz3K _ (stepReg_ne (by dsimp only; omega)) (stepReg_ne (by dsimp only; omega))
         (stepReg_ne (by dsimp only; omega))).trans hpSt,
    by dsimp only [z, z3, z2, z1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [sbPts, smallBank]; omega),
         set_regs_ne (by simp only [sbPts, smallBank]; omega)]; exact hpFr,
    by dsimp only [z]; rw [set_regs_ne (by dsimp only; omega)]
       exact (hz3K _ (stepReg_ne (by dsimp only; omega)) (stepReg_ne (by dsimp only; omega))
         (stepReg_ne (by dsimp only; omega))).trans hpZero,
    by dsimp only [z]; rw [set_regs_ne (by dsimp only; omega), hz3One],
    by dsimp only [z]; rw [set_regs_ne (by dsimp only; omega), hz3DLen],
    by dsimp only [z]; rw [set_regs_ne (by dsimp only; omega)]
       exact (hz3K _ (stepReg_ne (by dsimp only; omega)) (stepReg_ne (by dsimp only; omega))
         (stepReg_ne (by dsimp only; omega))).trans hpTD,
    by dsimp only [z, z3, z2, z1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [sbPts, smallBank]; omega)]; exact hpPtsL,
    by dsimp only [z]; rw [set_regs_self, hz3DLen, hz3One]⟩

/-- Helper: stages `(rSt, rFr, rDPtr, rDLen)` into `smallBank` (`21`) and runs `buildPtsCode`
before continuation `rest`. -/
private theorem exec_buildPtsCall_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr2 : ℕ} {S : Algorithm.GLWState} {D : List ℕ}
    {c4 : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (hwf : StateWellFormed S) (hSb : HoldsState c4.mem st ℓ capE fr2 S)
    (hD_lt : ∀ t ∈ D, t < S.adj.length)
    (hHoldD : Block.HoldsList (c4.regs (rDPtr F C)) D c4.mem)
    (hDEnd : c4.regs (rDPtr F C) + D.length ≤ fr2)
    (hfitPts : Fits w (fr2 + S.adj.length + S.alive.length))
    (hc4St : c4.regs (rSt F C) = st) (hc4Fr : c4.regs (rFr F C) = fr2)
    (hc4DLen : c4.regs (rDLen F C) = D.length) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    let sbPts := smallBank F C (by decide : 21 ≤ 23)
    ∃ p, (∀ y T, ExecWithin w rest p y T →
        ExecWithin w
          (Code.seq (.op (.copy (sbPts BuildPtsReg.rSt) (rSt F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rFr) (rFr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rDPtr) (rDPtr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rDLen) (rDLen F C))) <|
           Code.seq (buildPtsCode.rename sbPts) <| rest)
          c4 y (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 34 + T)) ∧
      Block.HoldsList (fr2 + S.adj.length) pts p.mem ∧
      (∀ a < fr2, p.mem a = c4.mem a) ∧
      (∀ a, fr2 + S.adj.length + pts.length ≤ a → p.mem a = 0) ∧
      (∀ r : Fin (stepRegs F C), r.1 < 18 → p.regs r = c4.regs r) ∧
      p.regs (sbPts BuildPtsReg.rPtsPtr) = fr2 + S.adj.length ∧
      p.regs (sbPts BuildPtsReg.rPtsLen) = pts.length ∧
      p.regs (sbPts BuildPtsReg.rFr) = fr2 + S.adj.length + pts.length := by
  intro pts sbPts
  let c5 := c4.set (sbPts BuildPtsReg.rSt) (c4.regs (rSt F C))
  let c6 := c5.set (sbPts BuildPtsReg.rFr) (c5.regs (rFr F C))
  let c7 := c6.set (sbPts BuildPtsReg.rDPtr) (c6.regs (rDPtr F C))
  let c8 := c7.set (sbPts BuildPtsReg.rDLen) (c7.regs (rDLen F C))
  have hc8Cal : ∀ r : Fin (stepRegs F C), r.1 < 18 → c8.regs r = c4.regs r := fun r hr => by
    dsimp only [c8, c7, c6, c5]; repeat rw [set_regs_ne (by simp only [sbPts, smallBank]; omega)]
  obtain ⟨p₀, hp₀Exec, ⟨hp₀Hold, hp₀Pre, hp₀Zero, _, _, _, hp₀PtsP, hp₀PtsL, hp₀Fr⟩⟩ :=
    buildPtsCode_spec (x := c8.comap sbPts) hwf hSb hHoldD hD_lt hDEnd hfitPts
      (by dsimp only [Data.comap, Function.comp_apply, c8, c7, c6, c5]
          repeat rw [set_regs_ne (by simp only [sbPts, smallBank]; omega)]
          rw [set_regs_self, hc4St])
      (by dsimp only [Data.comap, Function.comp_apply, c8, c7, c6, c5]
          rw [set_regs_ne (by simp only [sbPts, smallBank]; omega),
            set_regs_ne (by simp only [sbPts, smallBank]; omega), set_regs_self,
            set_regs_ne (by simp only [sbPts, smallBank]; omega), hc4Fr])
      (by dsimp only [Data.comap, Function.comp_apply, c8, c7, c6, c5]
          rw [set_regs_ne (by simp only [sbPts, smallBank]; omega), set_regs_self,
            set_regs_ne (by simp only [sbPts, smallBank]; omega),
            set_regs_ne (by simp only [sbPts, smallBank]; omega)])
      (by dsimp only [Data.comap, Function.comp_apply, c8, c7, c6, c5]
          rw [set_regs_self, set_regs_ne (by simp only [sbPts, smallBank]; omega),
            set_regs_ne (by simp only [sbPts, smallBank]; omega),
            set_regs_ne (by simp only [sbPts, smallBank]; omega), hc4DLen])
  obtain ⟨p, hpExec, ⟨hpHold, hpPre, hpZero, hpPtsP, hpPtsL, hpFr⟩, hpFrame⟩ :=
    ExecWithin.rename_post
      (Q := fun s => Block.HoldsList (fr2 + S.adj.length) pts s.mem ∧
        (∀ a < fr2, s.mem a = c4.mem a) ∧
        (∀ a, fr2 + S.adj.length + pts.length ≤ a → s.mem a = 0) ∧
        s.regs BuildPtsReg.rPtsPtr = fr2 + S.adj.length ∧
        s.regs BuildPtsReg.rPtsLen = pts.length ∧
        s.regs BuildPtsReg.rFr = fr2 + S.adj.length + pts.length)
      (smallBank_inj F C (by decide : 21 ≤ 23))
      ⟨p₀, hp₀Exec, hp₀Hold, hp₀Pre, hp₀Zero, hp₀PtsP, hp₀PtsL, hp₀Fr⟩
  exact ⟨p, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq (hpExec.seq hR))))).mono (by omega),
    hpHold, hpPre, hpZero, fun r hr => (hpFrame r fun j => smallBank_ne_caller F C _ j hr).trans
      (hc8Cal r hr), hpPtsP, hpPtsL, hpFr⟩

/-- Helper: runs `buildPtsCode` in `smallBank` (`21`), extracts `(rPtsPtr, rPtsLen, rFr)`, and
computes `rMLen = D.length - 1` before continuation `rest`. -/
private theorem exec_ptsPhase_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 fr2 : ℕ} {S : Algorithm.GLWState} {D : List ℕ}
    {c4 : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (hwf : StateWellFormed S) (hSb : HoldsState c4.mem st ℓ capE fr2 S)
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hHoldD : Block.HoldsList (c4.regs (rDPtr F C)) D c4.mem)
    (hDGe : fr1 ≤ c4.regs (rDPtr F C)) (hDEnd : c4.regs (rDPtr F C) + D.length ≤ fr2)
    (hfr12 : fr1 ≤ fr2) (hfitPts : Fits w (fr2 + S.adj.length + S.alive.length))
    (hc4St : c4.regs (rSt F C) = st) (hc4Fr : c4.regs (rFr F C) = fr2)
    (hc4Zero : c4.regs (rZero F C) = 0) (hc4One : c4.regs (rOne F C) = 1)
    (hc4DLen : c4.regs (rDLen F C) = D.length) (hc4TD : c4.regs (rTD F C) = D.headD 0) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    let sbPts := smallBank F C (by decide : 21 ≤ 23)
    let fr3 := fr2 + S.adj.length + pts.length
    ∃ z, (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.copy (sbPts BuildPtsReg.rSt) (rSt F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rFr) (rFr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rDPtr) (rDPtr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rDLen) (rDLen F C))) <|
           Code.seq (buildPtsCode.rename sbPts) <|
           Code.seq (.op (.copy (rPtsPtr F C) (sbPts BuildPtsReg.rPtsPtr))) <|
           Code.seq (.op (.copy (rPtsLen F C) (sbPts BuildPtsReg.rPtsLen))) <|
           Code.seq (.op (.copy (rFr F C) (sbPts BuildPtsReg.rFr))) <|
           Code.seq (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) <| rest)
          c4 y (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 38 + T)) ∧
      HoldsState z.mem st ℓ capE fr3 S ∧
      Block.HoldsList (z.regs (rDPtr F C)) D z.mem ∧
      fr1 ≤ z.regs (rDPtr F C) ∧ z.regs (rDPtr F C) + D.length ≤ fr3 ∧
      Block.HoldsList (z.regs (rPtsPtr F C)) pts z.mem ∧
      fr1 ≤ z.regs (rPtsPtr F C) ∧ z.regs (rPtsPtr F C) + pts.length ≤ fr3 ∧
      z.regs (rSt F C) = st ∧ z.regs (rFr F C) = fr3 ∧
      z.regs (rZero F C) = 0 ∧ z.regs (rOne F C) = 1 ∧
      z.regs (rDLen F C) = D.length ∧ z.regs (rTD F C) = D.headD 0 ∧
      z.regs (rPtsLen F C) = pts.length ∧ z.regs (rMLen F C) = D.tail.length := by
  intro pts sbPts fr3
  have hD_lt : ∀ t ∈ D, t < S.adj.length := fun t ht => hwf.terminals_lt t (hD_sub t ht)
  let extCode : Code .standard (stepRegs F C) :=
    Code.seq (.op (.copy (rPtsPtr F C) (sbPts BuildPtsReg.rPtsPtr))) <|
    Code.seq (.op (.copy (rPtsLen F C) (sbPts BuildPtsReg.rPtsLen))) <|
    Code.seq (.op (.copy (rFr F C) (sbPts BuildPtsReg.rFr))) <|
    Code.seq (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) <| rest
  obtain ⟨p, hpWrap, hpHold, hpPre, hpZero, hpCal, hpPtsP, hpPtsL, hpFr⟩ :=
    exec_buildPtsCall_seq F C extCode hwf hSb hD_lt hHoldD hDEnd hfitPts hc4St hc4Fr hc4DLen
  have hfitMLen : Fits w (D.length - 1) := by
    have h1 : D.length ≤ S.terminals.length := (hD_nd.subperm hD_sub).length_le
    have := hwf.terminals_length_le; exact hfitPts.of_le (by omega)
  obtain ⟨z, hzWrap, hzMem, hzDPtr0, hzPtsPtr, hzSt, hzFr, hzZero, hzOne, hzDLen, hzTD, hzPtsL,
      hzMLen⟩ := exec_ptsExtract_seq F C rest hfitMLen
    ((hpCal _ (by dsimp only; omega)).trans hc4St) ((hpCal _ (by dsimp only; omega)).trans hc4Zero)
    ((hpCal _ (by dsimp only; omega)).trans hc4One) ((hpCal _ (by dsimp only; omega)).trans hc4DLen)
    ((hpCal _ (by dsimp only; omega)).trans hc4TD) hpPtsP hpPtsL hpFr
  have hzDPtr : z.regs (rDPtr F C) = c4.regs (rDPtr F C) :=
    hzDPtr0.trans (hpCal _ (by dsimp only; omega))
  exact ⟨z, fun y T hR => (hpWrap y (T + 4) (hzWrap y T hR)).mono (by omega),
    hzMem ▸ hSb.frame_above_fr hwf (by dsimp only [fr3]; omega) hpPre hpZero,
    hzMem ▸ hzDPtr ▸ hHoldD.frame fun a _ ha => hpPre a (by omega),
    hzDPtr ▸ hDGe, hzDPtr ▸ (by dsimp only [fr3]; omega),
    hzMem ▸ hzPtsPtr ▸ hpHold, hzPtsPtr ▸ (by omega), hzPtsPtr ▸ (by dsimp only [fr3]; omega),
    hzSt, hzFr, hzZero, hzOne, hzDLen, hzTD, hzPtsL, hzMLen.trans (List.length_tail).symm⟩

/-- Helper: execute the `hallSet` + `tD` + `buildPtsCode` + `rMLen` prefix of `roundRemoveCode`
before continuation `rest`. -/
private theorem exec_hallAndPts_seq (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr1 L : ℕ} {S : Algorithm.GLWState}
    {x : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = none)
    (hS : HoldsState x.mem st ℓ I.m fr1 S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr1)
    (hrZero : x.regs (rZero F C) = 0) (hrOne : x.regs (rOne F C) = 1)
    (hwin : fr1 + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr + 2 * S.adj.length < 2 ^ w) :
    let D := S.hallDeficientSetWith (flowMatchingOracle F)
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    let hb := hallBank F C
    let sbPts := smallBank F C (by decide : 21 ≤ 23)
    ∃ z fr3 Thall hallCalls,
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.copy (hb C.hallSet.rSt) (rSt F C))) <|
           Code.seq (.op (.copy (hb C.hallSet.rFr) (rFr F C))) <|
           Code.seq (C.hallSet.code.rename hb) <|
           Code.seq (.op (.copy (rDPtr F C) (hb C.hallSet.rOutPtr))) <|
           Code.seq (.op (.copy (rDLen F C) (hb C.hallSet.rOutLen))) <|
           Code.seq (.op (.copy (rFr F C) (hb C.hallSet.rFr))) <|
           Code.seq (.op (.load (rTD F C) (rDPtr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rSt) (rSt F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rFr) (rFr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rDPtr) (rDPtr F C))) <|
           Code.seq (.op (.copy (sbPts BuildPtsReg.rDLen) (rDLen F C))) <|
           Code.seq (buildPtsCode.rename sbPts) <|
           Code.seq (.op (.copy (rPtsPtr F C) (sbPts BuildPtsReg.rPtsPtr))) <|
           Code.seq (.op (.copy (rPtsLen F C) (sbPts BuildPtsReg.rPtsLen))) <|
           Code.seq (.op (.copy (rFr F C) (sbPts BuildPtsReg.rFr))) <|
           Code.seq (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) <| rest)
          x y (Thall + (20 * S.alive.length + 10 * Algorithm.numEdges S.adj +
            7 * D.length + 44) + T)) ∧
      HallPtsPost F C I st ℓ fr1 L S D pts z fr3 Thall hallCalls := by
  intro D pts hb sbPts
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  obtain ⟨hD_nd, _, hD_sub, _⟩ :=
    hallDeficientSetWith_spec (flowMatchingOracle_isMatchingOracle F) hinv hmatch
  let ptsRest : Code .standard (stepRegs F C) :=
    Code.seq (.op (.copy (sbPts BuildPtsReg.rSt) (rSt F C))) <|
    Code.seq (.op (.copy (sbPts BuildPtsReg.rFr) (rFr F C))) <|
    Code.seq (.op (.copy (sbPts BuildPtsReg.rDPtr) (rDPtr F C))) <|
    Code.seq (.op (.copy (sbPts BuildPtsReg.rDLen) (rDLen F C))) <|
    Code.seq (buildPtsCode.rename sbPts) <|
    Code.seq (.op (.copy (rPtsPtr F C) (sbPts BuildPtsReg.rPtsPtr))) <|
    Code.seq (.op (.copy (rPtsLen F C) (sbPts BuildPtsReg.rPtsLen))) <|
    Code.seq (.op (.copy (rFr F C) (sbPts BuildPtsReg.rFr))) <|
    Code.seq (.op (.bin .sub (rMLen F C) (rDLen F C) (rOne F C))) <| rest
  obtain ⟨c4, fr2, Thall, hallCalls, hc4Wrap, hSb, hHoldD, hDGe, hDEnd, hc4St, hc4Fr, hc4Zero,
      hc4One, hc4DLen, hc4TD, hfr12, hfr2Le, hCallsLen, hCallsSize, hTimeLe⟩ :=
    exec_hallPhase_seq F C hC (w := w) ptsRest hval hpos hinv halive hedges hL_ge hmatch hS hrSt
      hrFr hrZero hrOne (by omega)
  have hfitPts : Fits w (fr2 + S.adj.length + S.alive.length) :=
    fits_iff.mpr (by have := hwf.alive_length_le; omega)
  obtain ⟨z, hzWrap, hSp, hHoldD', hDGe', hDEnd', hpHold, hPtsGe, hPtsEnd, hzSt, hzFr, hzZero,
      hzOne, hzDLen, hzTD, hzPtsL, hzMLen⟩ :=
    exec_ptsPhase_seq F C rest hwf hSb hD_nd hD_sub hHoldD hDGe hDEnd hfr12 hfitPts hc4St hc4Fr
      hc4Zero hc4One hc4DLen hc4TD
  have hpts_le_n : pts.length ≤ S.adj.length :=
    (List.length_filter_le _ _).trans (Matching.nonterminals_length_le hwf)
  exact ⟨z, fr2 + S.adj.length + pts.length, Thall, hallCalls,
    fun y T hR => (hc4Wrap y _ (hzWrap y T hR)).mono (by
      have : D.length = (S.hallDeficientSetWith (flowMatchingOracle F)).length := rfl; omega),
    ⟨hSp, hHoldD', hDGe', hDEnd', hpHold, hPtsGe, hPtsEnd, hzSt, hzFr, hzZero, hzOne, hzDLen,
     hzTD, hzPtsL, hzMLen, by omega, by omega, hCallsLen, hCallsSize, hTimeLe⟩⟩

/-- Helper: real-arithmetic time bound for Operation (iv) (`StepAccountRoundRemove.time_le`). -/
private theorem roundRemove_time_le (F : FlowOracle) (C : StepCallees) (I : WeightedInstance)
    {cStep Ttop Thall Ttail Tlin : ℕ} {topM hallCalls tailCalls : List MinCostFlow.Instance}
    (hcStep : 57 * flowCallConst F + 950 + C.hallSet.cTime ≤ cStep)
    (hTtop : (Ttop : ℝ) ≤ (29 * flowCallConst F + 350 : ℕ) *
      ((topM.map (timeBound F.K F.ε)).sum + ((I.n : ℝ) + I.m + 1)))
    (hThall : (Thall : ℝ) ≤ (C.hallSet.cTime : ℝ) *
      ((hallCalls.map (timeBound F.K F.ε)).sum +
        ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1)))
    (hTtail : (Ttail : ℝ) ≤ (28 * flowCallConst F + 295 : ℕ) *
      ((tailCalls.map (timeBound F.K F.ε)).sum + ((I.n : ℝ) + I.m + 1)))
    (hTlin : Tlin ≤ 300 * (I.n + I.m + 1)) :
    ((Tlin + Ttop + Thall + Ttail : ℕ) : ℝ) ≤
      (cStep : ℝ) * ((topM.map (timeBound F.K F.ε)).sum +
        (((hallCalls ++ tailCalls).map (timeBound F.K F.ε)).sum) +
        ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
        ((I.n : ℝ) + I.m + 1)) := by
  have htop_nn : (0 : ℝ) ≤ (topM.map (timeBound F.K F.ε)).sum :=
    List.sum_nonneg fun r hr => by
      obtain ⟨inst, _, rfl⟩ := List.mem_map.mp hr; exact timeBound_nonneg F inst
  have hhall_nn : (0 : ℝ) ≤ (hallCalls.map (timeBound F.K F.ε)).sum :=
    List.sum_nonneg fun r hr => by
      obtain ⟨inst, _, rfl⟩ := List.mem_map.mp hr; exact timeBound_nonneg F inst
  have htail_nn : (0 : ℝ) ≤ (tailCalls.map (timeBound F.K F.ε)).sum :=
    List.sum_nonneg fun r hr => by
      obtain ⟨inst, _, rfl⟩ := List.mem_map.mp hr; exact timeBound_nonneg F inst
  have hsq_nn : (0 : ℝ) ≤ ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) := by
    positivity
  have hnm_nn : (0 : ℝ) ≤ (I.n : ℝ) + I.m + 1 := by positivity
  have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  have hhs_nn : (0 : ℝ) ≤ (C.hallSet.cTime : ℝ) := Nat.cast_nonneg _
  have hTlin_r : (Tlin : ℝ) ≤ (300 : ℝ) * ((I.n : ℝ) + I.m + 1) := by exact_mod_cast hTlin
  have hcStep_r : (57 * (flowCallConst F : ℝ) + 950 + C.hallSet.cTime : ℝ) ≤ (cStep : ℝ) := by
    exact_mod_cast hcStep
  have h1 : (29 * (flowCallConst F : ℝ) + 350) * (topM.map (timeBound F.K F.ε)).sum ≤
      (cStep : ℝ) * (topM.map (timeBound F.K F.ε)).sum :=
    mul_le_mul_of_nonneg_right (by linarith) htop_nn
  have h2 : (C.hallSet.cTime : ℝ) * (hallCalls.map (timeBound F.K F.ε)).sum ≤
      (cStep : ℝ) * (hallCalls.map (timeBound F.K F.ε)).sum :=
    mul_le_mul_of_nonneg_right (by linarith) hhall_nn
  have h3 : (28 * (flowCallConst F : ℝ) + 295) * (tailCalls.map (timeBound F.K F.ε)).sum ≤
      (cStep : ℝ) * (tailCalls.map (timeBound F.K F.ε)).sum :=
    mul_le_mul_of_nonneg_right (by linarith) htail_nn
  have h4 : (C.hallSet.cTime : ℝ) *
      (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1)) ≤
      (cStep : ℝ) * (((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq_nn
  have h5 : (57 * (flowCallConst F : ℝ) + 945 + C.hallSet.cTime) * ((I.n : ℝ) + I.m + 1) ≤
      (cStep : ℝ) * ((I.n : ℝ) + I.m + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hnm_nn
  rw [List.map_append, List.sum_append]
  push_cast at hTtop hThall hTtail hTlin_r h4 ⊢
  linarith only [hTtop, hThall, hTtail, hTlin_r, h1, h2, h3, h4, h5]

/-- Helper: executes the conditional tail-matching branch (`roundTailMatchCode` when `2 ≤ D.length`,
or `rMPtr := rFr` when `D.length = 1`). -/
private theorem exec_roundTailBranch (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr1 fr3 L Thall : ℕ}
    {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)}
    {hallCalls : List MinCostFlow.Instance} {z4 : Data (stepRegs F C)}
    (hval : I.IsValid) (hinv : GLWInv I S) (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ p ∈ pts, p < S.adj.length)
    (hpts_m : pts.length ≤ I.m) (hDtail_m : D.tail.length ≤ I.m)
    (hM_tail : flowMatchingOracle F S.adj pts D.tail = some M) (hMlen : M.length = D.tail.length)
    (hmin_pos : 2 ≤ D.length → 1 ≤ min I.terminals.length I.m)
    (hz4P : HallPtsPost F C I st ℓ fr1 L S D pts z4 fr3 Thall hallCalls)
    (hwin : fr3 + 3 * (L + 1) ^ (F.c * 7) < 2 ^ w) :
    ∃ (z5 : Data (stepRegs F C)) (fr4 Ttail : ℕ) (tailCalls : List MinCostFlow.Instance),
      ExecWithin w (Code.branch (.lt (rZero F C) (rMLen F C))
        (roundTailMatchCode F C) (.op (.copy (rMPtr F C) (rFr F C)))) z4 z5 (Ttail + 2) ∧
      HoldsState z5.mem st ℓ I.m fr4 S ∧
      Matching.HoldsMatching z5.mem (z5.regs (rMPtr F C)) M ∧
      z5.regs (rMPtr F C) + 2 * M.length ≤ fr4 ∧
      (∀ a < fr3, z5.mem a = z4.mem a) ∧
      (∀ r : Fin (stepRegs F C), r.1 < 16 → r ≠ rFr F C → r ≠ rMPtr F C →
        z5.regs r = z4.regs r) ∧
      z5.regs (rFr F C) = fr4 ∧
      fr3 ≤ fr4 ∧ fr4 ≤ fr3 + 2 * (L + 1) ^ (F.c * 7) ∧
      tailCalls.length ≤ (min I.terminals.length I.m) ^ 2 ∧
      (∀ inst ∈ tailCalls, MatchingFlowSize inst I.n I.m I.terminals.length) ∧
      (Ttail : ℝ) ≤ (28 * flowCallConst F + 295 : ℕ) *
        ((tailCalls.map (timeBound F.K F.ε)).sum + ((I.n : ℝ) + I.m + 1)) := by
  by_cases hD2 : 2 ≤ D.length
  · have hcond : (Cond.lt (rZero F C) (rMLen F C)).Holds z4 := by
      simp only [Cond.holds_lt, hz4P.regs_rZero_eq, hz4P.regs_rMLen_eq, List.length_tail]; omega
    obtain ⟨z5, fr4, Ttail, hz5Exec, hSz5, hHM5, hMEnd5, hz5Pre, _, hz5Keep, hz5Fr,
        hfr34, hfr4Le, hMFS, hTtail⟩ :=
      exec_roundTailMatch F C hC (w := w) hval hinv hedges hL_ge hD_nd hD_sub hD2 hpts_nd hpts_lt
        hpts_m hDtail_m hM_tail hz4P.holdsState hz4P.holds_D hz4P.dPtr_end hz4P.holds_pts
        hz4P.ptsPtr_end hz4P.regs_rSt_eq hz4P.regs_rFr_eq hz4P.regs_rOne_eq rfl rfl
        hz4P.regs_rPtsLen_eq hz4P.regs_rMLen_eq hwin
    refine ⟨z5, fr4, Ttail, [matchingFlowInstance S.adj pts D.tail],
      (ExecWithin.branch_pos hcond hz5Exec).mono (by omega), hSz5, hHM5, hMEnd5, hz5Pre,
      hz5Keep, hz5Fr, hfr34, hfr4Le, Nat.one_le_pow 2 _ (hmin_pos hD2),
      fun inst hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hMFS, ?_⟩
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hTtail
  · have htail0 : D.tail.length = 0 := by simp only [List.length_tail]; omega
    have hM0 : M = [] := List.eq_nil_of_length_eq_zero (hMlen.trans htail0)
    have hcond : ¬ (Cond.lt (rZero F C) (rMLen F C)).Holds z4 := by
      simp only [Cond.holds_lt, hz4P.regs_rZero_eq, hz4P.regs_rMLen_eq]; rw [htail0]; omega
    let z5 := z4.set (rMPtr F C) (z4.regs (rFr F C))
    have hNilM : Matching.HoldsMatching z5.mem (z5.regs (rMPtr F C)) M := by
      rw [hM0]; exact Matching.holdsMatching_nil _ _
    refine ⟨z5, fr3, 1, [], (ExecWithin.branch_neg hcond ExecWithin.copy).mono (by omega),
      hz4P.holdsState, hNilM,
      by dsimp only [z5]; rw [set_regs_self, hz4P.regs_rFr_eq, hM0, List.length_nil]; omega,
      fun _ _ => rfl, fun r _ _ hne => set_regs_ne (fun h => hne (Fin.ext h.symm)) _ _,
      by dsimp only [z5]; rw [set_regs_ne (by dsimp only; omega), hz4P.regs_rFr_eq],
      le_rfl, Nat.le_add_right _ _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp only [List.map_nil, List.sum_nil, zero_add]
    have hfc_nn : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
    have hnm : (0 : ℝ) ≤ (I.n : ℝ) + I.m := by positivity
    push_cast; nlinarith only [hfc_nn, hnm]

/-- Post-branch code fragment of `roundRemoveCode F C`: unpacks `M` and runs
`Ops.roundAndRemoveUpdateCode`. -/
private def roundRemovePostBranch (F : FlowOracle) (C : StepCallees) :
    Code .standard (stepRegs F C) :=
  let sbUnp := smallBank F C (by decide : 10 ≤ 23)
  let sbRR := smallBank F C (by decide : 23 ≤ 23)
  Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMPtr) (rMPtr F C))) <|
  Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMLen) (rMLen F C))) <|
  Code.seq (.op (.copy (sbUnp UnpackMatchReg.rFr) (rFr F C))) <|
  Code.seq (unpackMatchCode.rename sbUnp) <|
  Code.seq (.op (.copy (rMFst F C) (sbUnp UnpackMatchReg.rMFst))) <|
  Code.seq (.op (.copy (rMSnd F C) (sbUnp UnpackMatchReg.rMSnd))) <|
  Code.seq (.op (.copy (rFr F C) (sbUnp UnpackMatchReg.rFr))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rSt) (rSt F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rFr) (rFr F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rDPtr) (rDPtr F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rDLen) (rDLen F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rTD) (rTD F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsPtr) (rPtsPtr F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsLen) (rPtsLen F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMFst) (rMFst F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMSnd) (rMSnd F C))) <|
  Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMLen) (rMLen F C))) <|
  Code.seq (Ops.roundAndRemoveUpdateCode.rename sbRR) <|
  .op (.copy (rFr F C) (sbRR Ops.RoundAndRemoveReg.rFr))

/-- Helper: pure vertex/length bounds for `D`, `pts`, and `M` inside `exec_roundRemoveBody`. -/
private theorem exec_roundRemoveBody_prep (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {D : List ℕ} {M : List (ℕ × ℕ)} {L : ℕ}
    (hwf : StateWellFormed S) (hinv : GLWInv I S)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hD_nd : D.Nodup) (hD_ne : D ≠ []) (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hMlen : M.length = D.tail.length) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    5 * S.adj.length ≤ (L + 1) ^ (F.c * 7) ∧ (∀ t ∈ D, t < S.adj.length) ∧
      D.headD 0 < S.adj.length ∧ pts.Nodup ∧ (∀ p ∈ pts, p < S.adj.length) ∧
      D.length ≤ S.adj.length ∧ pts.length ≤ S.adj.length ∧ M.length ≤ S.adj.length := by
  intro pts
  have h5n_le : 5 * S.adj.length ≤ (L + 1) ^ (F.c * 7) := by
    have hL3 : 3 ≤ L := by omega
    have h1 := hinv.adj_len; have hfc : 1 ≤ F.c := F.c_pos
    have h2 : 5 * L ≤ (L + 1) ^ 2 := by nlinarith only [hL3]
    have h3 : (L + 1) ^ 2 ≤ (L + 1) ^ (F.c * 7) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hD_lt : ∀ t ∈ D, t < S.adj.length := fun t ht => hwf.terminals_lt t (hD_sub t ht)
  have htD_lt : D.headD 0 < S.adj.length := hD_lt _ (by
    cases hD' : D with
    | nil => exact absurd hD' hD_ne
    | cons a xs => simp only [List.headD_cons, List.mem_cons, true_or])
  have hD_len_le : D.length ≤ S.adj.length :=
    (hD_nd.subperm hD_sub).length_le.trans hwf.terminals_length_le
  exact ⟨h5n_le, hD_lt, htD_lt, (Matching.nonterminals_nodup hwf).filter _,
    fun p hp => Matching.nonterminals_lt hwf p (List.mem_filter.mp hp).left, hD_len_le,
    (List.length_filter_le _ _).trans (Matching.nonterminals_length_le hwf),
    by rw [hMlen, List.length_tail]; omega⟩

/-- Helper: executes `roundRemoveCode F C` on state `z3` after `topMatchCode` returns `none`. -/
private theorem exec_roundRemoveBody (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr fr1 L Ttop : ℕ}
    {S : Algorithm.GLWState} {topM : List MinCostFlow.Instance} {z3 : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = none)
    (hz3P : TopMatchPost F C I st ℓ fr L S z3 fr1 Ttop topM)
    (hwin : fr + 7 * (L + 1) ^ (F.c * 7) + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr < 2 ^ w) :
    let D := S.hallDeficientSetWith (flowMatchingOracle F)
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    ∃ (y : Data (stepRegs F C)) (M : List (ℕ × ℕ)) (fr4 Thall Ttail : ℕ)
      (hallCalls tailCalls : List MinCostFlow.Instance),
      flowMatchingOracle F S.adj pts D.tail = some M ∧ D ≠ [] ∧
      M.length = D.tail.length ∧ D.length ≤ S.adj.length ∧ pts.length ≤ S.adj.length ∧
      (Ops.roundAndRemoveState S D (D.headD 0) pts M).terminals.length < S.terminals.length ∧
      ExecWithin w (roundRemoveCode F C) z3 y
        (Thall + (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 44) +
          ((Ttail + 2) + (42 * S.adj.length + 12 * Algorithm.numEdges S.adj +
            14 * D.length + 14 * pts.length + 22 * M.length + 106))) ∧
      HoldsState y.mem st ℓ I.m (fr4 + 2 * M.length)
        (Ops.roundAndRemoveState S D (D.headD 0) pts M) ∧
      y.regs (rSt F C) = st ∧ y.regs (rFr F C) = fr4 + 2 * M.length ∧
      fr1 ≤ fr4 ∧ fr4 + 2 * M.length ≤
        fr + 7 * (L + 1) ^ (F.c * 7) + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr ∧
      hallCalls.length ≤ C.hallSet.cCalls * (min I.terminals.length I.m) ^ 2 ∧
      tailCalls.length ≤ (min I.terminals.length I.m) ^ 2 ∧
      (∀ inst ∈ hallCalls ++ tailCalls, MatchingFlowSize inst I.n I.m I.terminals.length) ∧
      (Thall : ℝ) ≤ (C.hallSet.cTime : ℝ) *
        ((hallCalls.map (timeBound F.K F.ε)).sum +
          ((min I.terminals.length I.m : ℕ) : ℝ) ^ 2 * ((I.n : ℝ) + I.m + 1) +
          ((I.n : ℝ) + I.m + 1)) ∧
      (Ttail : ℝ) ≤ (28 * flowCallConst F + 295 : ℕ) *
        ((tailCalls.map (timeBound F.K F.ε)).sum + ((I.n : ℝ) + I.m + 1)) := by
  intro D pts
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  obtain ⟨hD_nd, hD_ne, hD_sub, M, hM_tail, hMlen, hM_lt, hDtail_m, hpts_m, hmin_pos, hterms_lt⟩ :=
    roundAndRemove_facts F hval hpos hinv hedges hcap hmatch
  obtain ⟨h5n_le, hD_lt, htD_lt, hpts_nd, hpts_lt, hD_len_le, hpts_len_le, hM_len_le⟩ :=
    exec_roundRemoveBody_prep F hwf hinv hL_ge hD_nd hD_ne hD_sub hMlen
  let tailBranch : Code .standard (stepRegs F C) :=
    Code.seq (Code.branch (.lt (rZero F C) (rMLen F C))
      (roundTailMatchCode F C) (.op (.copy (rMPtr F C) (rFr F C))))
      (roundRemovePostBranch F C)
  obtain ⟨z4, fr3, Thall, hallCalls, hz4Wrap, hz4P⟩ :=
    exec_hallAndPts_seq F C hC (w := w) tailBranch hval hpos hinv halive hedges hL_ge hmatch
      hz3P.holdsState hz3P.regs_rSt_eq hz3P.regs_rFr_eq hz3P.regs_rZero_eq hz3P.regs_rOne_eq
      (by have := hz3P.fr_le; omega)
  obtain ⟨z5, fr4, Ttail, tailCalls, hz5Br, hSz5, hM5, hM5End, hz5Pre, hz5Keep, hz5Fr,
      hfr34, hfr4Le, hTailCallsLen, hTailCallsSize, hTtail⟩ :=
    exec_roundTailBranch F C hC (w := w) hval hinv hedges hL_ge hD_nd hD_sub hpts_nd hpts_lt hpts_m
      hDtail_m hM_tail hMlen hmin_pos hz4P (by have := hz3P.fr_le; have := hz4P.fr_le; omega)
  have hz5DPtr : z5.regs (rDPtr F C) = z4.regs (rDPtr F C) :=
    hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
      (stepReg_ne (by dsimp only; omega))
  have hz5PtsPtr : z5.regs (rPtsPtr F C) = z4.regs (rPtsPtr F C) :=
    hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
      (stepReg_ne (by dsimp only; omega))
  obtain ⟨y, hyPost, hSy, hySt, hyFr⟩ :=
    exec_roundUnpackAndUpdate F C (w := w) hwf hSz5
      (hz5DPtr.symm ▸ hz4P.holds_D.frame fun a _ ha => hz5Pre a (by have := hz4P.dPtr_end; omega))
      hD_lt (hz5DPtr ▸ hz4P.dPtr_ge) (hz5DPtr ▸ hz4P.dPtr_end.trans hfr34)
      hz3P.holdsState.state_end_le (hz4P.fr_ge.trans hfr34)
      (hz5PtsPtr.symm ▸ hz4P.holds_pts.frame fun a _ ha =>
        hz5Pre a (by have := hz4P.ptsPtr_end; omega))
      hpts_lt (hz5PtsPtr ▸ hz4P.ptsPtr_ge) (hz5PtsPtr ▸ hz4P.ptsPtr_end.trans hfr34)
      hM5 hM_lt hM5End htD_lt
      ((hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
        (stepReg_ne (by dsimp only; omega))).trans hz4P.regs_rSt_eq) hz5Fr
      ((hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
        (stepReg_ne (by dsimp only; omega))).trans hz4P.regs_rDLen_eq)
      ((hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
        (stepReg_ne (by dsimp only; omega))).trans hz4P.regs_rTD_eq)
      ((hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
        (stepReg_ne (by dsimp only; omega))).trans hz4P.regs_rPtsLen_eq)
      ((hz5Keep _ (by dsimp only; omega) (stepReg_ne (by dsimp only; omega))
        (stepReg_ne (by dsimp only; omega))).trans (hz4P.regs_rMLen_eq.trans hMlen.symm))
      (fits_iff.mpr (by have := hz3P.fr_le; have := hz4P.fr_le; omega))
  exact ⟨y, M, fr4, Thall, Ttail, hallCalls, tailCalls, hM_tail, hD_ne, hMlen, hD_len_le,
    hpts_len_le, hterms_lt, hz4Wrap y _ (hz5Br.seq hyPost), hSy, hySt, hyFr, hz4P.fr_ge.trans hfr34,
    by have := hz3P.fr_le; have := hz4P.fr_le; omega, hz4P.calls_len, hTailCallsLen,
    fun inst hi => (List.mem_append.mp hi).elim (hz4P.calls_size inst) (hTailCallsSize inst),
    hz4P.time_le, hTtail⟩

/-- Operation (iv) (`roundAndRemoveWith`) case of `stepCode F C`: when neither a zero-capacity
terminal nor a leaf pre-terminal exists and `flowMatchingOracle F` returns `none`, `stepCode F C`
transitions to `S'` with `StepAccountRoundRemove`. -/
theorem stepCode_case_roundRemove (F : FlowOracle) (C : StepCallees) (hC : StepCalleesSpec F C)
    {I : WeightedInstance} {w st ℓ fr L cStep cRound cEss : ℕ}
    {S : Algorithm.GLWState} {x : Data (stepRegs F C)}
    (hval : I.IsValid) (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (halive : S.alive ≠ [])
    (hedges : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    (hmatch : flowMatchingOracle F S.adj S.nonterminals S.terminals = none)
    (hS : HoldsState x.mem st ℓ I.m fr S)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr)
    (hwin : fr + 7 * (L + 1) ^ (F.c * 7) + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr < 2 ^ w)
    (hcStep : 57 * flowCallConst F + 950 + C.hallSet.cTime ≤ cStep)
    (hcRound : C.hallSet.cCalls + 1 ≤ cRound) :
    ∃ y S' fr' T topM roundM,
      ExecWithin w (stepCode F C) x y T ∧
      StepCodePost F C I st ℓ fr fr'
        (fr + 7 * (L + 1) ^ (F.c * 7) + C.hallSet.cFr * (L + 1) ^ C.hallSet.dFr)
        cStep cRound cEss T S S' topM roundM [] [] y := by
  have hwf := Weighted.GLWInv.toStateWellFormed hval hinv
  set D := S.hallDeficientSetWith (flowMatchingOracle F)
  set pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
  obtain ⟨z2, hz2P⟩ :=
    exec_stepToMatchAndOperate F C (w := w) hwf hcap hleaf hS (fits_iff.mpr (by omega)) hrSt hrFr
  obtain ⟨z3, fr1, Ttop, topM, hz3Exec, hz3P⟩ := topMatchCode_spec F C hC (w := w) hval hpos hinv
    hedges hL_ge (hz2P.mem_eq ▸ hS) hz2P.regs_rSt_eq hz2P.regs_rFr_eq hz2P.regs_rZero_eq
    hz2P.regs_rOne_eq (by omega)
  obtain ⟨y, M, fr4, Thall, Ttail, hallCalls, tailCalls, hM_tail, hD_ne, hMlen, hD_len_le,
      hpts_len_le, hterms_lt, hRoundExec, hSy, hySt, hyFr, hfr14, hfrEndLe, hHallLen, hTailLen,
      hCallsSize, hThall, hTtail⟩ :=
    exec_roundRemoveBody F C hC hval hpos hinv halive hedges hL_ge hcap hmatch hz3P hwin
  have hcond3 : ¬ (Cond.lt (rZero F C) (rFound F C)).Holds z3 := by
    have hz3Found : z3.regs (rFound F C) = 0 := by rw [hz3P.regs_rFound_eq, hmatch]; rfl
    simp only [Cond.holds_lt, hz3P.regs_rZero_eq, hz3Found, lt_self_iff_false, not_false_eq_true]
  have hMatchOp : ExecWithin w (matchAndOperateCode F C) z2 y
      (Ttop + (Thall + (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 44) +
        ((Ttail + 2) + (42 * S.adj.length + 12 * Algorithm.numEdges S.adj +
          14 * D.length + 14 * pts.length + 22 * M.length + 106)) + 2)) := by
    unfold matchAndOperateCode; exact hz3Exec.seq (ExecWithin.branch_neg hcond3 hRoundExec)
  set S' := Ops.roundAndRemoveState S D (D.headD 0) pts M
  have hStepEq : S.stepWith (flowMatchingOracle F)
      (flowSplitAssignmentOracle F (flowEssentialOracle F)) = some S' := by
    unfold Algorithm.GLWState.stepWith; simp only [halive, ↓reduceIte, hcap, hleaf, hmatch]
    exact Ops.roundAndRemoveWith_eq ((erase_headD_eq_tail hD_ne).symm ▸ hM_tail)
  set Tlin := 12 * S.terminals.length + 23 * S.alive.length + 49 +
    (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 44) +
    (2 + (42 * S.adj.length + 12 * Algorithm.numEdges S.adj +
      14 * D.length + 14 * pts.length + 22 * M.length + 106) + 2)
  have hTlin_le : Tlin ≤ 300 * (I.n + I.m + 1) := by
    have hD_le : D.length ≤ S.adj.length := hD_len_le
    have hpts_le : pts.length ≤ S.adj.length := hpts_len_le
    have hM_le : M.length ≤ S.adj.length := by
      rw [hMlen, List.length_tail]; exact Nat.sub_le _ 1 |>.trans hD_len_le
    have := hinv.adj_len; have := hwf.alive_length_le; have := hwf.terminals_length_le
    dsimp only [Tlin]; omega
  refine ⟨y, S', fr4 + 2 * M.length, Tlin + Ttop + Thall + Ttail, topM, hallCalls ++ tailCalls,
    (hz2P.wrap_exec y _ hMatchOp).mono (by dsimp only [Tlin]; omega), ⟨hSy, hySt, hyFr,
    by have := hz3P.fr_ge; omega, hfrEndLe,
    ⟨hStepEq, numEdges_deleteVertices_le S.adj (D ++ pts), List.length_filter_le _ _,
      le_of_lt hterms_lt, hz3P.topM_len, hz3P.topM_size, .roundRemove,
      ⟨hterms_lt, rfl, rfl, ?_, hCallsSize,
        roundRemove_time_le F C I hcStep hz3P.time_le hThall hTtail hTlin_le⟩⟩⟩⟩
  rw [List.length_append]
  have h2 : (C.hallSet.cCalls + 1) * (min I.terminals.length I.m) ^ 2 ≤
      cRound * (min I.terminals.length I.m) ^ 2 := Nat.mul_le_mul_right _ hcRound
  have h3 : (C.hallSet.cCalls + 1) * (min I.terminals.length I.m) ^ 2 =
      C.hallSet.cCalls * (min I.terminals.length I.m) ^ 2 + (min I.terminals.length I.m) ^ 2 := by
    ring
  omega

end Papers.arxiv_2608_30945.RAM.Step

end
