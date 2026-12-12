/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Step.Dispatch

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Papers.arxiv_2608_30945.RAM.Matching.HallSetMath
import Papers.arxiv_2608_30945.RAM.Step.CaseAlive

/-!
# Flow-free helpers for Operation (iv) (`buildPtsCode` and `unpackMatchCode`)

Proves:
* `buildPtsCode_spec`: verifies `buildPtsCode`, building
  `pts = S.nonterminals.filter (fun p => (S.adj.getD p []).any (· ∈ D))` at `fr + n` and advancing
  `rFr` to `fr + n + pts.length`, in `20 * |alive| + 10 * |E| + 7 * |D| + 30` instructions.
* `unpackMatchCode_spec`: verifies `unpackMatchCode`, splitting an interleaved `HoldsMatching` into
  `M.map Prod.fst` at `fr` and `M.map Prod.snd` at `fr + M.length`, advancing `rFr` to
  `fr + 2 * M.length`, in `11 * |M| + 8` instructions.
* `exec_roundUnpackAndUpdate`: composes `unpackMatchCode` and `Ops.roundAndRemoveUpdateCode`
  inside `stepRegs F C`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Step

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Helper 1: `buildPtsCode_spec` -/

section BuildPtsSpec
open BuildPtsReg

/-- Prefix of `pts` built from the first `i` live vertices. -/
private def ptsPrefix (S : Algorithm.GLWState) (D : List ℕ) (i : ℕ) : List ℕ :=
  ((S.alive.take i).filter (· ∉ S.terminals)).filter fun p => (S.adj.getD p []).any (· ∈ D)

/-- Inner loop invariant of `buildPtsScanNonterm` scanning out-neighbours of `v`. -/
private structure BuildPtsInnerInv (mem0 : ℕ → ℕ) (fr edgePtr offV : ℕ)
    (row D : List ℕ) (d : Data 21) : Prop where
  mem_eq : d.mem = mem0
  regs_rInD_eq : d.regs rInD = fr
  regs_rZero_eq : d.regs rZero = 0
  regs_rOne_eq : d.regs rOne = 1
  regs_rEdgePtr_eq : d.regs rEdgePtr = edgePtr
  regs_rEnd_eq : d.regs rEnd = offV + row.length
  off_le_rE : offV ≤ d.regs rE
  rE_le : d.regs rE ≤ offV + row.length
  regs_rHit_eq : d.regs rHit = if (row.take (d.regs rE - offV)).any (· ∈ D) then 1 else 0

/-- One step of `buildPtsInnerBody`. -/
private theorem buildPtsInnerBody_step {w fr edgePtr offV n : ℕ} {mem0 : ℕ → ℕ}
    {row D : List ℕ} {d : Data 21}
    (hRow : ∀ j (hj : j < row.length), mem0 (edgePtr + (offV + j)) = row[j])
    (hRowLt : ∀ u ∈ row, u < n)
    (hInD : ∀ u < n, mem0 (fr + u) = if u ∈ D then 1 else 0)
    (hfitE : Fits w (edgePtr + (offV + row.length))) (hfitInD : Fits w (fr + n))
    (hf1 : Fits w 1)
    (hI : BuildPtsInnerInv mem0 fr edgePtr offV row D d)
    (hc : (Cond.lt rE rEnd).Holds d) :
    ∃ y, ExecWithin w buildPtsInnerBody d y 8 ∧
      BuildPtsInnerInv mem0 fr edgePtr offV row D y ∧
      (offV + row.length) - y.regs rE < (offV + row.length) - d.regs rE ∧
      ∀ r : Fin 21, r ≠ rE → r ≠ rHit → r ≠ rTmp → y.regs r = d.regs r := by
  have heLt : d.regs rE < offV + row.length := by
    simpa only [Cond.holds_lt, hI.regs_rEnd_eq] using hc
  set j := d.regs rE - offV
  have hjLt : j < row.length := by have := hI.off_le_rE; omega
  have heEq : offV + j = d.regs rE := by have := hI.off_le_rE; omega
  set u := row[j]
  have huLt : u < n := hRowLt u (List.getElem_mem hjLt)
  have hEdgeVal : d.mem (edgePtr + d.regs rE) = u := by
    rw [hI.mem_eq, ← heEq]; exact hRow j hjLt
  have hInDVal : d.mem (fr + u) = if u ∈ D then 1 else 0 := by
    rw [hI.mem_eq]; exact hInD u huLt
  have hfEdge : Fits w (edgePtr + d.regs rE) := hfitE.of_le (by omega)
  have hfFrU : Fits w (fr + u) := hfitInD.of_le (by omega)
  have hfESucc : Fits w (d.regs rE + 1) := hfitE.of_le (by omega)
  have htake : row.take (j + 1) = row.take j ++ [u] := List.take_succ_eq_append_getElem hjLt
  refine WP.exists_execWithin ?_
  unfold buildPtsInnerBody
  by_cases huD : u ∈ D
  · simp only [huD, ↓reduceIte] at hInDVal
    wram_exec [hI.regs_rEdgePtr_eq, hI.regs_rInD_eq, hI.regs_rZero_eq, hI.regs_rOne_eq, hfEdge,
      hEdgeVal, hfFrU, hInDVal, hf1, hfESucc]
    refine ⟨⟨hI.mem_eq, by wram_simp [hI.regs_rInD_eq], by wram_simp [hI.regs_rZero_eq],
      by wram_simp [hI.regs_rOne_eq], by wram_simp [hI.regs_rEdgePtr_eq],
      by wram_simp [hI.regs_rEnd_eq],
      by wram_simp; have := hI.off_le_rE; omega, by wram_simp; omega, ?_⟩,
      by wram_simp; omega, fun r h1 h2 h3 => by wram_simp [h1, h2, h3]⟩
    wram_simp
    have hsub : d.regs rE + 1 - offV = j + 1 := by have := hI.off_le_rE; omega
    rw [hsub, htake, List.any_append, List.any_cons, decide_eq_true huD, Bool.true_or, Bool.or_true]
    rfl
  · simp only [huD, ↓reduceIte] at hInDVal
    wram_exec [hI.regs_rEdgePtr_eq, hI.regs_rInD_eq, hI.regs_rZero_eq, hI.regs_rOne_eq, hfEdge,
      hEdgeVal, hfFrU, hInDVal, hf1, hfESucc]
    refine ⟨⟨hI.mem_eq, by wram_simp [hI.regs_rInD_eq], by wram_simp [hI.regs_rZero_eq],
      by wram_simp [hI.regs_rOne_eq], by wram_simp [hI.regs_rEdgePtr_eq],
      by wram_simp [hI.regs_rEnd_eq],
      by wram_simp; have := hI.off_le_rE; omega, by wram_simp; omega, ?_⟩,
      by wram_simp; omega, fun r h1 h2 h3 => by wram_simp [h1, h2, h3]⟩
    wram_simp
    have hsub : d.regs rE + 1 - offV = j + 1 := by have := hI.off_le_rE; omega
    rw [hsub, htake, List.any_append, List.any_cons, List.any_nil, decide_eq_false huD,
      Bool.or_false, Bool.or_false, hI.regs_rHit_eq]

/-- Outer loop invariant of `buildPtsCode` after scanning `i` vertices of `S.alive`. -/
private structure BuildPtsOuterInv (mem0 : ℕ → ℕ) (st fr dPtr : ℕ)
    (S : Algorithm.GLWState) (D : List ℕ) (d : Data 21) : Prop where
  regs_rSt_eq : d.regs rSt = st
  regs_rDPtr_eq : d.regs rDPtr = dPtr
  regs_rDLen_eq : d.regs rDLen = D.length
  regs_rPtsPtr_eq : d.regs rPtsPtr = fr + S.adj.length
  regs_rInD_eq : d.regs rInD = fr
  regs_rZero_eq : d.regs rZero = 0
  regs_rOne_eq : d.regs rOne = 1
  regs_rN_eq : d.regs rN = S.adj.length
  regs_rAlLen_eq : d.regs rAlLen = S.alive.length
  regs_rAlPtr_eq : d.regs rAlPtr = aliveBase st
  regs_rIsTPtr_eq : d.regs rIsTPtr = isTermBase st S.adj.length
  regs_rOffPtr_eq : d.regs rOffPtr = offBase st S.adj.length
  regs_rEdgePtr_eq : d.regs rEdgePtr = edgeBase st S.adj.length
  rI_le : d.regs rI ≤ S.alive.length
  regs_rPtsLen_eq : d.regs rPtsLen = (ptsPrefix S D (d.regs rI)).length
  holds_pts : Block.HoldsList (fr + S.adj.length) (ptsPrefix S D (d.regs rI)) d.mem
  frame_below : ∀ a < fr, d.mem a = mem0 a
  mem_inD : ∀ v < S.adj.length, d.mem (fr + v) = if v ∈ D then 1 else 0
  zero_above : ∀ a, fr + S.adj.length + (ptsPrefix S D (d.regs rI)).length ≤ a → d.mem a = 0

/-- Helper: `ptsPrefix S D i` has length at most `i`. -/
private theorem ptsPrefix_length_le (S : Algorithm.GLWState) (D : List ℕ) (i : ℕ) :
    (ptsPrefix S D i).length ≤ i :=
  ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans
    (by rw [List.length_take]; exact Nat.min_le_left _ _)

/-- Helper: executes the conditional push `buildPtsMaybePush` after scanning `row`. -/
private theorem exec_buildPtsMaybePush {w st fr dPtr i : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d s6 : Data 21}
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D d) (hi : i < S.alive.length)
    (hiEq : d.regs rI = i) (hvNotT : S.alive[i] ∉ S.terminals)
    (hs6I : BuildPtsInnerInv d.mem fr (edgeBase st S.adj.length) (csrOffset S.adj S.alive[i])
      (S.adj.getD S.alive[i] []) D s6)
    (hs6Hit : s6.regs rHit = if (S.adj.getD S.alive[i] []).any (· ∈ D) then 1 else 0)
    (hs6PtsPtr : s6.regs rPtsPtr = fr + S.adj.length)
    (hs6PtsLen : s6.regs rPtsLen = (ptsPrefix S D i).length)
    (hs6V : s6.regs rV = S.alive[i]) :
    ∃ y, ExecWithin w buildPtsMaybePush s6 y 4 ∧
      (∀ r : Fin 21, r ≠ rPtsLen → r ≠ rTmp → y.regs r = s6.regs r) ∧
      y.regs rPtsLen = (ptsPrefix S D (i + 1)).length ∧
      Block.HoldsList (fr + S.adj.length) (ptsPrefix S D (i + 1)) y.mem ∧
      (∀ a < fr, y.mem a = mem0 a) ∧
      (∀ u < S.adj.length, y.mem (fr + u) = if u ∈ D then 1 else 0) ∧
      (∀ a, fr + S.adj.length + (ptsPrefix S D (i + 1)).length ≤ a → y.mem a = 0) := by
  set v := S.alive[i]; set row := S.adj.getD v []
  have hStepPre : ptsPrefix S D (i + 1) =
      ptsPrefix S D i ++ (if row.any (· ∈ D) then [v] else []) := by
    unfold ptsPrefix
    rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_append]
    have hnot : decide (S.alive[i] ∉ S.terminals) = true := decide_eq_true hvNotT
    simp only [List.filter_cons, hnot, ↓reduceIte, List.filter_nil, v, row]
  have hlenI : (ptsPrefix S D i).length ≤ i := ptsPrefix_length_le S D i
  have hfPushAddr : Fits w (fr + S.adj.length + (ptsPrefix S D i).length) := hfit.of_le (by omega)
  have hfPushLen : Fits w ((ptsPrefix S D i).length + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold buildPtsMaybePush
  by_cases hhit : row.any (· ∈ D)
  · simp only [hhit, ↓reduceIte] at hs6Hit
    wram_exec [hs6I.regs_rZero_eq, hs6Hit, hs6PtsPtr, hs6PtsLen, hs6V, hs6I.regs_rOne_eq,
      hfPushAddr, hfPushLen]
    have hpre1 : ptsPrefix S D (i + 1) = ptsPrefix S D i ++ [v] := by
      rw [hStepPre]; simp only [hhit, ↓reduceIte]
    refine ⟨fun r h1 h2 => by wram_simp [h1, h2],
      by wram_simp [hpre1, List.length_append, List.length_singleton], ?_,
      fun a ha => by wram_simp [show a ≠ fr + S.adj.length + (ptsPrefix S D i).length by omega]
                     rw [hs6I.mem_eq]; exact hI.frame_below a ha,
      fun u hu => by wram_simp [show fr + u ≠ fr + S.adj.length + (ptsPrefix S D i).length by omega]
                     rw [hs6I.mem_eq]; exact hI.mem_inD u hu,
      fun a ha => by rw [hpre1, List.length_append, List.length_singleton] at ha
                     wram_simp [show a ≠ fr + S.adj.length + (ptsPrefix S D i).length by omega]
                     rw [hs6I.mem_eq]; exact hI.zero_above a (by rw [hiEq]; omega)⟩
    intro k; have hk : k.1 < (ptsPrefix S D (i + 1)).length := k.2
    simp only [Block.read, hpre1] at hk ⊢; rw [List.length_append, List.length_singleton] at hk
    by_cases hkl : k.1 < (ptsPrefix S D i).length
    · wram_simp [show fr + S.adj.length + k.1 ≠ fr + S.adj.length + (ptsPrefix S D i).length by
        omega]
      rw [hs6I.mem_eq, Fin.getElem_fin, List.getElem_append_left hkl]
      exact (hiEq ▸ hI.holds_pts).get k.1 hkl
    · have hkEq : k.1 = (ptsPrefix S D i).length := by omega
      wram_simp [hkEq]
      simp only [Fin.getElem_fin, hkEq, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_cons_zero]
  · have hhit' : (row.any fun x => decide (x ∈ D)) = false := Bool.eq_false_iff.mpr hhit
    simp only [hhit', Bool.false_eq_true, ↓reduceIte] at hs6Hit
    wram_exec [hs6I.regs_rZero_eq, hs6Hit]
    have hpre1 : ptsPrefix S D (i + 1) = ptsPrefix S D i := by
      rw [hStepPre]; simp only [hhit', Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine ⟨fun r h1 h2 => by wram_simp [h1, h2], by wram_simp [hpre1, hs6PtsLen],
      by rw [hpre1]; wram_simp [hs6I.mem_eq]; exact hiEq ▸ hI.holds_pts,
      fun a ha => by wram_simp [hs6I.mem_eq]; exact hI.frame_below a ha,
      fun u hu => by wram_simp [hs6I.mem_eq]; exact hI.mem_inD u hu,
      fun a ha => by rw [hpre1] at ha; wram_simp [hs6I.mem_eq]
                     exact hI.zero_above a (by rw [hiEq]; exact ha)⟩

/-- Helper: executes the 5-instruction CSR slice setup before the inner neighbour scan loop in
`buildPtsScanNonterm`. -/
private theorem exec_buildPtsInnerSetup {w st ℓ capE fr dPtr i : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D d)
    (hi : i < S.alive.length) (hvEq : d.regs rV = S.alive[i]) :
    let v := S.alive[i]; let row := S.adj.getD v []
    ∃ s5, ExecWithin (B := .standard) w
        (Code.seq (.op (.bin .add rTmp rOffPtr rV)) <| Code.seq (.op (.load rE rTmp)) <|
         Code.seq (.op (.bin .add rTmp rTmp rOne)) <| Code.seq (.op (.load rEnd rTmp)) <|
         .op (.const rHit 0)) d s5 5 ∧
      BuildPtsInnerInv d.mem fr (edgeBase st S.adj.length) (csrOffset S.adj v) row D s5 ∧
      s5.regs rE = csrOffset S.adj v ∧
      (∀ r : Fin 21, r ≠ rE → r ≠ rEnd → r ≠ rHit → r ≠ rTmp → s5.regs r = d.regs r) := by
  intro v row
  have hvLt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hi)
  have hrowEq : row = S.adj[v] := by
    dsimp only [row]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvLt, Option.getD_some]
  have hse := hS.state_end_le
  have hOffV : d.mem (offBase st S.adj.length + v) = csrOffset S.adj v := by
    rw [hI.frame_below _ (by dsimp only [offBase, stateEnd] at hse ⊢; omega)]
    exact hS.csr.off v (le_of_lt hvLt)
  have hOffV1 : d.mem (offBase st S.adj.length + v + 1) = csrOffset S.adj v + row.length := by
    rw [show offBase st S.adj.length + v + 1 = offBase st S.adj.length + (v + 1) by omega,
      hI.frame_below _ (by dsimp only [offBase, stateEnd] at hse ⊢; omega),
      hS.csr.off (v + 1) hvLt, csrOffset_succ hvLt, hrowEq]
  let s1 := d.set rTmp (offBase st S.adj.length + v)
  let s2 := s1.set rE (csrOffset S.adj v)
  let s3 := s2.set rTmp (offBase st S.adj.length + v + 1)
  let s4 := s3.set rEnd (csrOffset S.adj v + row.length)
  let s5 := s4.set rHit 0
  have hfOffV : Fits w (offBase st S.adj.length + v) :=
    hfit.of_le (by dsimp only [offBase, stateEnd] at hse ⊢; omega)
  have hfOffV1 : Fits w (offBase st S.adj.length + v + 1) :=
    hfit.of_le (by dsimp only [offBase, stateEnd] at hse ⊢; omega)
  have hs15 : ExecWithin (B := .standard) w
      (Code.seq (.op (.bin .add rTmp rOffPtr rV)) <| Code.seq (.op (.load rE rTmp)) <|
       Code.seq (.op (.bin .add rTmp rTmp rOne)) <| Code.seq (.op (.load rEnd rTmp)) <|
       .op (.const rHit 0)) d s5 5 := by
    have h : ∃ y, ExecWithin (B := .standard) w
        (Code.seq (.op (.bin .add rTmp rOffPtr rV)) <| Code.seq (.op (.load rE rTmp)) <|
         Code.seq (.op (.bin .add rTmp rTmp rOne)) <| Code.seq (.op (.load rEnd rTmp)) <|
         .op (.const rHit 0)) d y 5 ∧ y = s5 := by
      refine WP.exists_execWithin ?_
      wram_exec [hI.regs_rOffPtr_eq, hvEq, hI.regs_rOne_eq, hfOffV, hOffV, hfOffV1, hOffV1,
        hfit.of_le (Nat.zero_le _)]
      dsimp only [s5, s4, s3, s2, s1]; rw [show S.alive[i] = v from rfl, hOffV, hOffV1]
    obtain ⟨y, hy, rfl⟩ := h; exact hy
  exact ⟨s5, hs15,
    ⟨rfl, by wram_simp [s5, s4, s3, s2, s1, hI.regs_rInD_eq],
     by wram_simp [s5, s4, s3, s2, s1, hI.regs_rZero_eq],
     by wram_simp [s5, s4, s3, s2, s1, hI.regs_rOne_eq],
     by wram_simp [s5, s4, s3, s2, s1, hI.regs_rEdgePtr_eq], by wram_simp [s5, s4],
     by wram_simp [s5, s4, s3, s2]; exact le_rfl,
     by wram_simp [s5, s4, s3, s2]; exact Nat.le_add_right _ _,
     by wram_simp [s5, s4, s3, s2]; simp only [List.take_zero, List.any_nil, Bool.false_eq_true,
       ↓reduceIte]⟩,
    by wram_simp [s5, s4, s3, s2],
    fun r h1 h2 h3 h4 => by wram_simp [s5, s4, s3, s2, s1, h1, h2, h3, h4]⟩

/-- Helper: sets up `[e, end)` and executes the inner neighbour scan loop inside
`buildPtsScanNonterm`. -/
private theorem exec_buildPtsInnerScan {w st ℓ capE fr dPtr i : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D d)
    (hi : i < S.alive.length) (hvEq : d.regs rV = S.alive[i]) :
    let v := S.alive[i]; let row := S.adj.getD v []
    ∃ s6, ExecWithin (B := .standard) w
        (Code.seq (.op (.bin .add rTmp rOffPtr rV)) <|
         Code.seq (.op (.load rE rTmp)) <|
         Code.seq (.op (.bin .add rTmp rTmp rOne)) <|
         Code.seq (.op (.load rEnd rTmp)) <|
         Code.seq (.op (.const rHit 0)) <|
         .loop (.lt rE rEnd) buildPtsInnerBody) d s6 (10 * row.length + 7) ∧
      BuildPtsInnerInv d.mem fr (edgeBase st S.adj.length) (csrOffset S.adj v) row D s6 ∧
      s6.regs rHit = (if row.any (· ∈ D) then 1 else 0) ∧
      (∀ r : Fin 21, r ≠ rE → r ≠ rEnd → r ≠ rHit → r ≠ rTmp → s6.regs r = d.regs r) := by
  intro v row
  have hvLt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hi)
  have hrowEq : row = S.adj[v] := by
    dsimp only [row]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvLt, Option.getD_some]
  have hse := hS.state_end_le; have hcapE := hS.edges_le_cap
  have hOffEnd : csrOffset S.adj v + row.length ≤ Algorithm.numEdges S.adj := by
    rw [hrowEq, ← csrOffset_succ hvLt, ← csrOffset_length S.adj]
    exact csrOffset_mono hvLt le_rfl
  have hRowMem : ∀ j (hj : j < row.length),
      d.mem (edgeBase st S.adj.length + (csrOffset S.adj v + j)) = row[j] := fun j hj => by
    rw [hI.frame_below _ (by dsimp only [edgeBase, stateEnd] at hse ⊢; omega),
      show edgeBase st S.adj.length + (csrOffset S.adj v + j) =
        edgeBase st S.adj.length + csrOffset S.adj v + j by omega,
      hS.csr.edge v hvLt j (hrowEq ▸ hj)]
    simp only [hrowEq]
  obtain ⟨s5, hs15, hInitIn, hE5, hs5K⟩ := exec_buildPtsInnerSetup hwf hS hfit hI hi hvEq
  obtain ⟨s6, hs6Exec, ⟨hs6I, hs6K⟩, hs6Nc⟩ := ExecWithin.loop_invariant (T := 8)
    (fun s => BuildPtsInnerInv d.mem fr (edgeBase st S.adj.length) (csrOffset S.adj v) row D s ∧
      ∀ r : Fin 21, r ≠ rE → r ≠ rHit → r ≠ rTmp → s.regs r = s5.regs r)
    (fun s => (csrOffset S.adj v + row.length) - s.regs rE)
    (fun s ⟨hsI, hsK⟩ hsc => by
      obtain ⟨y, hyE, hyI, hdec, hyK⟩ := buildPtsInnerBody_step hRowMem
        (fun u hu => hwf.adj_lt (S.adj[v]) (List.getElem_mem hvLt) u (hrowEq ▸ hu))
        hI.mem_inD (hfit.of_le (by dsimp only [edgeBase, stateEnd] at hse ⊢; omega))
        (hfit.of_le (by omega)) (hfit.of_le (by dsimp only [stateEnd] at hse; omega)) hsI hsc
      exact ⟨y, hyE, ⟨hyI, fun r h1 h2 h3 => (hyK r h1 h2 h3).trans (hsK r h1 h2 h3)⟩, hdec⟩)
    ⟨hInitIn, fun _ _ _ _ => rfl⟩
  have hs6E : s6.regs rE = csrOffset S.adj v + row.length :=
    Nat.le_antisymm hs6I.rE_le
      (by simpa only [Cond.holds_lt, hs6I.regs_rEnd_eq, not_lt] using hs6Nc)
  have hs6Hit : s6.regs rHit = if row.any (· ∈ D) then 1 else 0 := by
    have h := hs6I.regs_rHit_eq
    rw [hs6E, show csrOffset S.adj v + row.length - csrOffset S.adj v = row.length by omega,
      List.take_length] at h; exact h
  refine ⟨s6, ?_, hs6I, hs6Hit, fun r h1 h2 h3 h4 => (hs6K r h1 h3 h4).trans (hs5K r h1 h2 h3 h4)⟩
  obtain ⟨_, _, he⟩ := hs15
  cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
  | seq h3 h4 => cases h4 with | seq h4 h5 =>
    exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
      (h5.within.seq hs6Exec))))).mono (by rw [hE5]; dsimp only [v]; omega)

/-- Helper: `buildPtsScanNonterm` scans out-neighbours of `v` and appends `v` iff any hits `D`. -/
private theorem exec_buildPtsScanNonterm {w st ℓ capE fr dPtr i : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D d)
    (hi : i < S.alive.length) (hiEq : d.regs rI = i)
    (hvEq : d.regs rV = S.alive[i]) (hvNotT : S.alive[i] ∉ S.terminals) :
    let v := S.alive[i]
    let row := S.adj.getD v []
    ∃ y, ExecWithin w buildPtsScanNonterm d y (10 * row.length + 11) ∧
      (∀ r : Fin 21, r ≠ rPtsLen → r ≠ rE → r ≠ rEnd → r ≠ rHit → r ≠ rTmp →
        y.regs r = d.regs r) ∧
      y.regs rPtsLen = (ptsPrefix S D (i + 1)).length ∧
      Block.HoldsList (fr + S.adj.length) (ptsPrefix S D (i + 1)) y.mem ∧
      (∀ a < fr, y.mem a = mem0 a) ∧
      (∀ u < S.adj.length, y.mem (fr + u) = if u ∈ D then 1 else 0) ∧
      (∀ a, fr + S.adj.length + (ptsPrefix S D (i + 1)).length ≤ a → y.mem a = 0) := by
  intro v row
  obtain ⟨s6, hs6Exec, hs6I, hs6Hit, hs6Keep⟩ := exec_buildPtsInnerScan hwf hS hfit hI hi hvEq
  obtain ⟨y, hyPush, hyKeep, hyPtsLen, hyHolds, hyPre, hyInD, hyZero⟩ :=
    exec_buildPtsMaybePush hfit hI hi hiEq hvNotT hs6I hs6Hit
      ((hs6Keep rPtsPtr (by decide) (by decide) (by decide) (by decide)).trans hI.regs_rPtsPtr_eq)
      (by rw [hs6Keep rPtsLen (by decide) (by decide) (by decide) (by decide), hI.regs_rPtsLen_eq,
        hiEq])
      ((hs6Keep rV (by decide) (by decide) (by decide) (by decide)).trans hvEq)
  have hfull : ExecWithin w buildPtsScanNonterm d y (10 * row.length + 11) := by
    unfold buildPtsScanNonterm
    obtain ⟨_, _, he⟩ := hs6Exec
    cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with
    | seq h3 h4 => cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq
        (h5.within.seq (h6.within.seq hyPush)))))).mono (by dsimp only [row, v]; omega)
  exact ⟨y, hfull, fun r h1 h2 h3 h4 h5 => (hyKeep r h1 h5).trans (hs6Keep r h2 h3 h4 h5),
    hyPtsLen, hyHolds, hyPre, hyInD, hyZero⟩

/-- Potential function for the outer loop of `buildPtsCode`. -/
private def buildPtsPhi (S : Algorithm.GLWState) (d : Data 21) : ℕ :=
  20 * (S.alive.length - d.regs rI) +
    10 * (Matching.psDegSum S.adj S.alive - Matching.psDegSum S.adj (S.alive.take (d.regs rI)))

/-- Helper: lifts `BuildPtsOuterInv` across a state change preserving the 13 static registers. -/
private theorem buildPtsOuterInv_of_regs {mem0 : ℕ → ℕ} {st fr dPtr : ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {s y : Data 21}
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D s)
    (hkeep : ∀ r : Fin 21, r ≠ rI → r ≠ rPtsLen → r ≠ rV → r ≠ rE → r ≠ rEnd → r ≠ rHit →
      r ≠ rTmp → y.regs r = s.regs r)
    (hiLe : y.regs rI ≤ S.alive.length)
    (hptsLen : y.regs rPtsLen = (ptsPrefix S D (y.regs rI)).length)
    (hholds : Block.HoldsList (fr + S.adj.length) (ptsPrefix S D (y.regs rI)) y.mem)
    (hpre : ∀ a < fr, y.mem a = mem0 a)
    (hinD : ∀ u < S.adj.length, y.mem (fr + u) = if u ∈ D then 1 else 0)
    (hzero : ∀ a, fr + S.adj.length + (ptsPrefix S D (y.regs rI)).length ≤ a → y.mem a = 0) :
    BuildPtsOuterInv mem0 st fr dPtr S D y :=
  have hk : ∀ r : Fin 21,
      (r ≠ rI ∧ r ≠ rPtsLen ∧ r ≠ rV ∧ r ≠ rE ∧ r ≠ rEnd ∧ r ≠ rHit ∧ r ≠ rTmp) →
      y.regs r = s.regs r := by
    intro r ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact hkeep r h1 h2 h3 h4 h5 h6 h7
  ⟨(hk rSt (by decide)).trans hI.regs_rSt_eq, (hk rDPtr (by decide)).trans hI.regs_rDPtr_eq,
   (hk rDLen (by decide)).trans hI.regs_rDLen_eq, (hk rPtsPtr (by decide)).trans hI.regs_rPtsPtr_eq,
   (hk rInD (by decide)).trans hI.regs_rInD_eq, (hk rZero (by decide)).trans hI.regs_rZero_eq,
   (hk rOne (by decide)).trans hI.regs_rOne_eq, (hk rN (by decide)).trans hI.regs_rN_eq,
   (hk rAlLen (by decide)).trans hI.regs_rAlLen_eq, (hk rAlPtr (by decide)).trans hI.regs_rAlPtr_eq,
   (hk rIsTPtr (by decide)).trans hI.regs_rIsTPtr_eq,
   (hk rOffPtr (by decide)).trans hI.regs_rOffPtr_eq,
   (hk rEdgePtr (by decide)).trans hI.regs_rEdgePtr_eq, hiLe, hptsLen, hholds, hpre, hinD, hzero⟩

/-- Helper: executes the 4-instruction vertex-and-terminal-flag load at the start of
`buildPtsOuterBody`. -/
private theorem exec_buildPtsOuterLoad {w st ℓ capE fr dPtr : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D d) (hi : d.regs rI < S.alive.length) :
    let v := S.alive[d.regs rI]
    ∃ s4, ExecWithin (B := .standard) w
        (Code.seq (.op (.bin .add rTmp rAlPtr rI)) <| Code.seq (.op (.load rV rTmp)) <|
         Code.seq (.op (.bin .add rTmp rIsTPtr rV)) <| .op (.load rTmp rTmp)) d s4 4 ∧
      BuildPtsOuterInv mem0 st fr dPtr S D s4 ∧
      s4.regs rI = d.regs rI ∧ s4.regs rV = v ∧
      s4.regs rTmp = (if v ∈ S.terminals then 1 else 0) := by
  set i := d.regs rI; set v := S.alive[i]
  have hvLt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hi)
  have hse := hS.state_end_le
  have hAlVal : d.mem (aliveBase st + i) = v := by
    rw [hI.frame_below _ (by
      have := hwf.alive_length_le; dsimp only [aliveBase, stateEnd] at hse ⊢; omega)]
    exact hS.alive.get i hi
  have hIsTVal : d.mem (isTermBase st S.adj.length + v) = if v ∈ S.terminals then 1 else 0 := by
    rw [hI.frame_below _ (by dsimp only [isTermBase, stateEnd] at hse ⊢; omega)]
    exact hS.is_term v hvLt
  have hfAl : Fits w (aliveBase st + i) :=
    hfit.of_le (by have := hwf.alive_length_le; dsimp only [aliveBase, stateEnd] at hse ⊢; omega)
  have hfIsT : Fits w (isTermBase st S.adj.length + v) :=
    hfit.of_le (by dsimp only [isTermBase, stateEnd] at hse ⊢; omega)
  let s1 := d.set rTmp (aliveBase st + i); let s2 := s1.set rV v
  let s3 := s2.set rTmp (isTermBase st S.adj.length + v)
  let s4 := s3.set rTmp (if v ∈ S.terminals then 1 else 0)
  have hs14 : ExecWithin (B := .standard) w
      (Code.seq (.op (.bin .add rTmp rAlPtr rI)) <| Code.seq (.op (.load rV rTmp)) <|
       Code.seq (.op (.bin .add rTmp rIsTPtr rV)) <| .op (.load rTmp rTmp)) d s4 4 := by
    have h : ∃ y, ExecWithin (B := .standard) w
        (Code.seq (.op (.bin .add rTmp rAlPtr rI)) <| Code.seq (.op (.load rV rTmp)) <|
         Code.seq (.op (.bin .add rTmp rIsTPtr rV)) <| .op (.load rTmp rTmp)) d y 4 ∧ y = s4 := by
      refine WP.exists_execWithin ?_
      wram_exec [hI.regs_rAlPtr_eq, hI.regs_rIsTPtr_eq, hfAl, hAlVal, hfIsT, hIsTVal]
      dsimp only [s4, s3, s2, s1]; rw [show d.regs rI = i from rfl, hAlVal, hIsTVal]
    obtain ⟨y, hy, rfl⟩ := h; exact hy
  have hs4I : BuildPtsOuterInv mem0 st fr dPtr S D s4 := buildPtsOuterInv_of_regs hI
    (fun r _ _ hV _ _ _ hT => by wram_simp [s4, s3, s2, s1, hV, hT])
    (by wram_simp [s4, s3, s2, s1]; exact hI.rI_le)
    (by wram_simp [s4, s3, s2, s1, hI.regs_rPtsLen_eq])
    (by wram_simp [s4, s3, s2, s1]; exact hI.holds_pts) hI.frame_below hI.mem_inD
    (fun a ha => by wram_simp [s4, s3, s2, s1] at ha; exact hI.zero_above a ha)
  exact ⟨s4, hs14, hs4I, by wram_simp [s4, s3, s2, s1, i], by wram_simp [s4, s3, s2],
    by wram_simp [s4]⟩

/-- Helper: tail of `buildPtsOuterBody` when the current vertex `v` is a terminal (skips scan). -/
private theorem buildPtsOuterBody_tail_term {w st fr dPtr i : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {s4 : Data 21}
    (hi : i < S.alive.length) (hfISucc : Fits w (i + 1))
    (hs4I : BuildPtsOuterInv mem0 st fr dPtr S D s4)
    (hs4Idx : s4.regs rI = i)
    (hs4Tmp : s4.regs rTmp = if S.alive[i] ∈ S.terminals then 1 else 0)
    (hvT : S.alive[i] ∈ S.terminals) :
    ∃ y, ExecWithin (B := .standard) w
        (Code.seq (Code.branch (.eq rTmp rZero) buildPtsScanNonterm (.op (.copy rPtsLen rPtsLen)))
          (.op (.bin .add rI rI rOne))) s4 y 4 ∧
      BuildPtsOuterInv mem0 st fr dPtr S D y ∧ y.regs rI = i + 1 := by
  have hpreEq : ptsPrefix S D (i + 1) = ptsPrefix S D i := by
    unfold ptsPrefix
    rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons,
      decide_eq_false (not_not.mpr hvT)]
    simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
  have hcond : ¬ (Cond.eq rTmp rZero).Holds s4 := by
    simp only [Cond.holds_eq, hs4Tmp, hvT, ↓reduceIte, hs4I.regs_rZero_eq]; decide
  let s5 := s4.set rPtsLen (s4.regs rPtsLen); let y := s5.set rI (s5.regs rI + s5.regs rOne)
  have htail : ExecWithin (B := .standard) w
      (Code.seq (Code.branch (.eq rTmp rZero) buildPtsScanNonterm (.op (.copy rPtsLen rPtsLen)))
        (.op (.bin .add rI rI rOne))) s4 y 4 :=
    (ExecWithin.branch_neg hcond ExecWithin.copy).seq (ExecWithin.bin (f := .add) (by
      dsimp only [BinOp.eval]; wram_simp [s5, hs4Idx, hs4I.regs_rOne_eq]; exact hfISucc))
  have hyI : y.regs rI = i + 1 := by wram_simp [y, s5, hs4Idx, hs4I.regs_rOne_eq]
  exact ⟨y, htail, buildPtsOuterInv_of_regs hs4I
    (fun r h0 h1 _ _ _ _ _ => by wram_simp [y, s5, h0, h1]) (by omega)
    (by rw [hyI, hpreEq]; wram_simp [y, s5, hs4I.regs_rPtsLen_eq, hs4Idx])
    (by rw [hyI, hpreEq]; exact hs4Idx ▸ hs4I.holds_pts) hs4I.frame_below hs4I.mem_inD
    (fun a ha => by rw [hyI, hpreEq] at ha; exact hs4I.zero_above a (by rw [hs4Idx]; exact ha)),
    hyI⟩

/-- Helper: tail of `buildPtsOuterBody` when the current vertex `v` is a non-terminal (scans). -/
private theorem buildPtsOuterBody_tail_nonterm {w st ℓ capE fr dPtr i : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {s4 : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hi : i < S.alive.length) (hfISucc : Fits w (i + 1))
    (hs4I : BuildPtsOuterInv mem0 st fr dPtr S D s4)
    (hs4Idx : s4.regs rI = i) (hs4V : s4.regs rV = S.alive[i])
    (hs4Tmp : s4.regs rTmp = if S.alive[i] ∈ S.terminals then 1 else 0)
    (hvT : S.alive[i] ∉ S.terminals) :
    ∃ y, ExecWithin (B := .standard) w
        (Code.seq (Code.branch (.eq rTmp rZero) buildPtsScanNonterm (.op (.copy rPtsLen rPtsLen)))
          (.op (.bin .add rI rI rOne))) s4 y (10 * (S.adj.getD S.alive[i] []).length + 13) ∧
      BuildPtsOuterInv mem0 st fr dPtr S D y ∧ y.regs rI = i + 1 := by
  have hcond : (Cond.eq rTmp rZero).Holds s4 := by
    simp only [Cond.holds_eq, hs4Tmp, hvT, ↓reduceIte, hs4I.regs_rZero_eq]
  obtain ⟨s5, hs5Exec, hs5Keep, hs5PtsLen, hs5Holds, hs5Pre, hs5InD, hs5Zero⟩ :=
    exec_buildPtsScanNonterm hwf hS hfit hs4I hi hs4Idx hs4V hvT
  let y := s5.set rI (s5.regs rI + s5.regs rOne)
  have hs5Idx : s5.regs rI = i :=
    (hs5Keep rI (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4Idx
  have hs5One : s5.regs rOne = 1 :=
    (hs5Keep rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hs4I.regs_rOne_eq
  have htail : ExecWithin (B := .standard) w
      (Code.seq (Code.branch (.eq rTmp rZero) buildPtsScanNonterm (.op (.copy rPtsLen rPtsLen)))
        (.op (.bin .add rI rI rOne))) s4 y (10 * (S.adj.getD S.alive[i] []).length + 13) :=
    (ExecWithin.branch_pos hcond hs5Exec).seq (ExecWithin.bin (f := .add) (by
      dsimp only [BinOp.eval]; rw [hs5Idx, hs5One]; exact hfISucc))
  have hyI : y.regs rI = i + 1 := by wram_simp [y, hs5Idx, hs5One]
  exact ⟨y, htail, buildPtsOuterInv_of_regs hs4I
    (fun r h0 h1 _ h2 h3 h4 h5 => by
      dsimp only [y]; rw [Data.set_regs, Function.update_of_ne h0]
      exact hs5Keep r h1 h2 h3 h4 h5)
    (by omega) (by rw [hyI]; wram_simp [y, hs5PtsLen]) (by rw [hyI]; exact hs5Holds)
    hs5Pre hs5InD (fun a ha => by rw [hyI] at ha; exact hs5Zero a ha), hyI⟩

/-- One step of `buildPtsOuterBody`, paying for itself from `buildPtsPhi`. -/
private theorem buildPtsOuterBody_step {w st ℓ capE fr dPtr : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {d : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hI : BuildPtsOuterInv mem0 st fr dPtr S D d)
    (hc : (Cond.lt rI rAlLen).Holds d) :
    ∃ y T, ExecWithin w buildPtsOuterBody d y T ∧
      BuildPtsOuterInv mem0 st fr dPtr S D y ∧
      T + 2 + buildPtsPhi S y ≤ buildPtsPhi S d := by
  set i := d.regs rI
  have hi : i < S.alive.length := by simpa only [Cond.holds_lt, hI.regs_rAlLen_eq] using hc
  set v := S.alive[i]
  have hfISucc : Fits w (i + 1) := hfit.of_le (by omega)
  have hdegSucc : Matching.psDegSum S.adj (S.alive.take (i + 1)) =
      Matching.psDegSum S.adj (S.alive.take i) + (S.adj.getD v []).length := by
    unfold Matching.psDegSum
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hdegLe : Matching.psDegSum S.adj (S.alive.take (i + 1)) ≤
      Matching.psDegSum S.adj S.alive := by
    unfold Matching.psDegSum; exact SafeEdge.sum_map_take_le S.alive _ (i + 1)
  obtain ⟨s4, hs14, hs4I, hs4Idx0, hs4V, hs4Tmp0⟩ := exec_buildPtsOuterLoad hwf hS hfit hI hi
  have hwrap : ∀ y T', ExecWithin (B := .standard) w
      (Code.seq (Code.branch (.eq rTmp rZero) buildPtsScanNonterm (.op (.copy rPtsLen rPtsLen)))
        (.op (.bin .add rI rI rOne))) s4 y T' →
      ExecWithin w buildPtsOuterBody d y (T' + 4) := fun y T' htail => by
    unfold buildPtsOuterBody; obtain ⟨_, _, he⟩ := hs14
    cases he with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq htail)))).mono (by omega)
  by_cases hvT : v ∈ S.terminals
  · obtain ⟨y, htail, hyI, hyIdx⟩ :=
      buildPtsOuterBody_tail_term hi hfISucc hs4I hs4Idx0 hs4Tmp0 hvT
    exact ⟨y, 8, hwrap y 4 htail, hyI,
      by dsimp only [buildPtsPhi]; rw [hyIdx, show d.regs rI = i from rfl, hdegSucc]; omega⟩
  · obtain ⟨y, htail, hyI, hyIdx⟩ :=
      buildPtsOuterBody_tail_nonterm hwf hS hfit hi hfISucc hs4I hs4Idx0 hs4V hs4Tmp0 hvT
    exact ⟨y, 10 * (S.adj.getD v []).length + 17, hwrap y _ htail, hyI,
      by dsimp only [buildPtsPhi]; rw [hyIdx, show d.regs rI = i from rfl, hdegSucc]; omega⟩

/-- Helper: register disjointness for `fSetFlags` in `buildPtsCode`. -/
private theorem fSetFlags_ne {r : Fin 21} (h : r = rSt ∨ r = rZero) (j : Fin 7) :
    fSetFlags j ≠ r := by
  intro heq; subst heq
  rcases h with h | h <;> fin_cases j <;> simp only [fSetFlags] at h <;> cases h

/-- Helper: `WP` rule for the 19-instruction header-loading prefix of `buildPtsCode` after
`setFlagsCode`, establishing `BuildPtsOuterInv` with `rI = 0` before any continuation `tail`. -/
private theorem wp_buildPtsHeaderLoad {w st ℓ capE fr dPtr : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {s4 : Data 21}
    {tail : Code .standard 21} {P : Data 21 → ℕ → Prop}
    (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hs4St : s4.regs rSt = st) (hs4InD : s4.regs rInD = fr)
    (hs4ZeroR : s4.regs rZero = 0) (hs4One : s4.regs rOne = 1)
    (hs4DPtr : s4.regs rDPtr = dPtr) (hs4DLen : s4.regs rDLen = D.length)
    (hs4Pre : ∀ a < fr, s4.mem a = mem0 a)
    (hs4InDMem : ∀ v < S.adj.length, s4.mem (fr + v) = if v ∈ D then 1 else 0)
    (hs4Zero : ∀ a, fr + S.adj.length ≤ a → s4.mem a = 0)
    (hk : ∀ s5, BuildPtsOuterInv mem0 st fr dPtr S D s5 → s5.regs rI = 0 →
      WP w tail s5 (fun z t => P z (t + 19))) :
    WP (B := .standard) w
      (Code.seq (.op (.load rN rSt)) <| Code.seq (.op (.bin .add rPtsPtr rInD rN)) <|
       Code.seq (.op (.const rPtsLen 0)) <|
       Code.seq (.op (.const rTmp 2)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
       Code.seq (.op (.load rAlLen rTmp)) <|
       Code.seq (.op (.const rTmp 3)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
       Code.seq (.op (.load rAlPtr rTmp)) <|
       Code.seq (.op (.const rTmp 7)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
       Code.seq (.op (.load rIsTPtr rTmp)) <|
       Code.seq (.op (.const rTmp 11)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
       Code.seq (.op (.load rOffPtr rTmp)) <|
       Code.seq (.op (.const rTmp 12)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
       Code.seq (.op (.load rEdgePtr rTmp)) <| Code.seq (.op (.const rI 0)) <| tail) s4 P := by
  have hse := hS.state_end_le
  have hfC : ∀ c ≤ 12, Fits w c := fun c hc => hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hfSt : ∀ c ≤ 12, Fits w (st + c) := fun c hc =>
    hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  have hHdr4 : ∀ o < 16, s4.mem (st + o) = mem0 (st + o) := fun o ho =>
    hs4Pre (st + o) (by dsimp only [stateEnd] at hse; omega)
  have hN4 : s4.mem st = S.adj.length :=
    (hs4Pre st (by dsimp only [stateEnd] at hse; omega)).trans
      (by simpa only [hdrN, Nat.add_zero] using hS.header.n_eq)
  wram_exec [hs4St, hs4InD, hs4ZeroR, hs4One, hs4DPtr, hs4DLen, hN4,
    hfit.of_le (show fr + S.adj.length ≤ _ by omega), hfit.of_le (Nat.zero_le _),
    hfC 2 (by decide), hfSt 2 (by decide), (hHdr4 2 (by decide)).trans hS.header.alive_len_eq,
    hfC 3 (by decide), hfSt 3 (by decide), (hHdr4 3 (by decide)).trans hS.header.alive_ptr_eq,
    hfC 7 (by decide), hfSt 7 (by decide), (hHdr4 7 (by decide)).trans hS.header.is_term_ptr_eq,
    hfC 11 (by decide), hfSt 11 (by decide), (hHdr4 11 (by decide)).trans hS.header.off_ptr_eq,
    hfC 12 (by decide), hfSt 12 (by decide), (hHdr4 12 (by decide)).trans hS.header.edge_ptr_eq]
  refine WP.name fun s5 hs5 => ?_
  have hs5Idx : s5.regs rI = 0 := by rw [hs5]; wram_simp
  have hs5I : BuildPtsOuterInv mem0 st fr dPtr S D s5 :=
    ⟨by rw [hs5]; wram_simp [hs4St], by rw [hs5]; wram_simp [hs4DPtr],
     by rw [hs5]; wram_simp [hs4DLen], by rw [hs5]; wram_simp,
     by rw [hs5]; wram_simp [hs4InD], by rw [hs5]; wram_simp [hs4ZeroR],
     by rw [hs5]; wram_simp [hs4One], by rw [hs5]; wram_simp, by rw [hs5]; wram_simp,
     by rw [hs5]; wram_simp, by rw [hs5]; wram_simp, by rw [hs5]; wram_simp,
     by rw [hs5]; wram_simp, by rw [hs5Idx]; exact Nat.zero_le _,
     by rw [hs5Idx, hs5]; wram_simp; rfl,
     fun k => False.elim (by
       have hk : k.1 < (ptsPrefix S D (s5.regs rI)).length := k.2
       have hk0 : (ptsPrefix S D (s5.regs rI)).length = 0 := by rw [hs5Idx]; rfl
       omega),
     by rw [hs5]; exact hs4Pre, by rw [hs5]; exact hs4InDMem,
     fun a ha => by rw [hs5]; exact hs4Zero a (by omega)⟩
  exact (hk s5 hs5I hs5Idx).mono fun z t h => by simpa only [Nat.add_assoc] using h

/-- Helper: executes the header-load, outer loop, and frontier update of `buildPtsCode` after
`setFlagsCode` has written the `inD` flags at `[fr, fr + n)`. -/
private theorem exec_buildPtsAfterFlags {w st ℓ capE fr dPtr : ℕ} {mem0 : ℕ → ℕ}
    {S : Algorithm.GLWState} {D : List ℕ} {s4 : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hs4St : s4.regs rSt = st) (hs4InD : s4.regs rInD = fr)
    (hs4ZeroR : s4.regs rZero = 0) (hs4One : s4.regs rOne = 1)
    (hs4DPtr : s4.regs rDPtr = dPtr) (hs4DLen : s4.regs rDLen = D.length)
    (hs4Pre : ∀ a < fr, s4.mem a = mem0 a)
    (hs4InDMem : ∀ v < S.adj.length, s4.mem (fr + v) = if v ∈ D then 1 else 0)
    (hs4Zero : ∀ a, fr + S.adj.length ≤ a → s4.mem a = 0) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    ∃ y, ExecWithin (B := .standard) w
        (Code.seq (.op (.load rN rSt)) <| Code.seq (.op (.bin .add rPtsPtr rInD rN)) <|
         Code.seq (.op (.const rPtsLen 0)) <|
         Code.seq (.op (.const rTmp 2)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
         Code.seq (.op (.load rAlLen rTmp)) <|
         Code.seq (.op (.const rTmp 3)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
         Code.seq (.op (.load rAlPtr rTmp)) <|
         Code.seq (.op (.const rTmp 7)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
         Code.seq (.op (.load rIsTPtr rTmp)) <|
         Code.seq (.op (.const rTmp 11)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
         Code.seq (.op (.load rOffPtr rTmp)) <|
         Code.seq (.op (.const rTmp 12)) <| Code.seq (.op (.bin .add rTmp rSt rTmp)) <|
         Code.seq (.op (.load rEdgePtr rTmp)) <| Code.seq (.op (.const rI 0)) <|
         Code.seq (.loop (.lt rI rAlLen) buildPtsOuterBody) <|
         .op (.bin .add rFr rPtsPtr rPtsLen)) s4 y
        (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 22) ∧
      Block.HoldsList (fr + S.adj.length) pts y.mem ∧
      (∀ a < fr, y.mem a = mem0 a) ∧
      (∀ a, fr + S.adj.length + pts.length ≤ a → y.mem a = 0) ∧
      y.regs rSt = st ∧ y.regs rDPtr = dPtr ∧ y.regs rDLen = D.length ∧
      y.regs rPtsPtr = fr + S.adj.length ∧ y.regs rPtsLen = pts.length ∧
      y.regs rFr = fr + S.adj.length + pts.length := by
  intro pts
  have hdegAll : Matching.psDegSum S.adj S.alive ≤ Algorithm.numEdges S.adj :=
    Matching.psDegSum_le_edgeCount hwf.alive_nodup hwf.alive_lt
  refine WP.exists_execWithin ?_
  refine wp_buildPtsHeaderLoad hS hfit hs4St hs4InD hs4ZeroR hs4One hs4DPtr hs4DLen hs4Pre hs4InDMem
    hs4Zero fun s5 hs5I hs5Idx => ?_
  obtain ⟨s6, hs6Exec, hs6I, hs6Nc⟩ := ExecWithin.loop_potential
    (BuildPtsOuterInv mem0 st fr dPtr S D) (buildPtsPhi S)
    (fun d hI hc => buildPtsOuterBody_step hwf hS hfit hI hc) hs5I
  have hs6Idx : s6.regs rI = S.alive.length :=
    Nat.le_antisymm hs6I.rI_le
      (by simpa only [Cond.holds_lt, hs6I.regs_rAlLen_eq, not_lt] using hs6Nc)
  have hptsEq : ptsPrefix S D (s6.regs rI) = pts := by
    rw [hs6Idx]; dsimp only [pts]; unfold ptsPrefix Algorithm.GLWState.nonterminals
    rw [List.take_length]
  have hptsLe : pts.length ≤ S.alive.length :=
    hptsEq ▸ (hs6Idx ▸ ptsPrefix_length_le S D (s6.regs rI))
  let y := s6.set rFr (s6.regs rPtsPtr + s6.regs rPtsLen)
  have hyStep : ExecWithin (B := .standard) w (.op (.bin .add rFr rPtsPtr rPtsLen)) s6 y 1 :=
    ExecWithin.bin (f := .add) (by
      dsimp only [BinOp.eval]; rw [hs6I.regs_rPtsPtr_eq, hs6I.regs_rPtsLen_eq, hptsEq]
      exact hfit.of_le (by omega))
  have hPhi5 : buildPtsPhi S s5 ≤ 20 * S.alive.length + 10 * Algorithm.numEdges S.adj := by
    dsimp only [buildPtsPhi]; rw [hs5Idx, List.take_zero]; omega
  exact WP.of_execWithin (hs6Exec.seq hyStep) ⟨by omega, hptsEq ▸ hs6I.holds_pts,
    hs6I.frame_below, fun a ha => hs6I.zero_above a (by rw [hptsEq]; exact ha),
    by wram_simp [y, hs6I.regs_rSt_eq], by wram_simp [y, hs6I.regs_rDPtr_eq],
    by wram_simp [y, hs6I.regs_rDLen_eq], by wram_simp [y, hs6I.regs_rPtsPtr_eq],
    by wram_simp [y, hs6I.regs_rPtsLen_eq, hptsEq],
    by wram_simp [y, hs6I.regs_rPtsPtr_eq, hs6I.regs_rPtsLen_eq, hptsEq]⟩

/-- Postcondition of `buildPtsCode`: `pts` is stored at `fr + n`, memory `< fr` is unchanged,
memory `≥ fr + n + pts.length` is zero, and output/preserved registers have the expected values. -/
structure BuildPtsPost (st fr dPtr : ℕ) (S : Algorithm.GLWState) (D : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data 21) : Prop where
  /-- The filtered pre-terminals list `pts` is stored at `fr + S.adj.length`. -/
  holds_pts : Block.HoldsList (fr + S.adj.length)
    (S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)) y.mem
  /-- Memory strictly below `fr` is unchanged. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above `fr + S.adj.length + pts.length` is zero. -/
  zero_above : ∀ a,
    fr + S.adj.length + (S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)).length ≤ a →
      y.mem a = 0
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Deficient-set pointer register `rDPtr` is preserved. -/
  regs_rDPtr_eq : y.regs rDPtr = dPtr
  /-- Deficient-set length register `rDLen` is preserved. -/
  regs_rDLen_eq : y.regs rDLen = D.length
  /-- Output pre-terminals pointer register `rPtsPtr` equals `fr + S.adj.length`. -/
  regs_rPtsPtr_eq : y.regs rPtsPtr = fr + S.adj.length
  /-- Output pre-terminals length register `rPtsLen` equals `pts.length`. -/
  regs_rPtsLen_eq : y.regs rPtsLen =
    (S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)).length
  /-- Frontier register `rFr` advances to `fr + S.adj.length + pts.length`. -/
  regs_rFr_eq : y.regs rFr =
    fr + S.adj.length + (S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)).length

/-- Specification of `buildPtsCode`: builds
`pts = S.nonterminals.filter (fun p => (S.adj.getD p []).any (· ∈ D))` at `fr + n`, advancing
`rFr` to `fr + n + pts.length`, in `20 * |alive| + 10 * |E| + 7 * |D| + 30` instructions. -/
theorem buildPtsCode_spec {w st ℓ capE fr dPtr : ℕ} {S : Algorithm.GLWState} {D : List ℕ}
    {x : Data 21}
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr S)
    (hD : Block.HoldsList dPtr D x.mem) (hD_lt : ∀ t ∈ D, t < S.adj.length)
    (hdEnd : dPtr + D.length ≤ fr)
    (hfit : Fits w (fr + S.adj.length + S.alive.length))
    (hrSt : x.regs rSt = st) (hrFr : x.regs rFr = fr)
    (hrDPtr : x.regs rDPtr = dPtr) (hrDLen : x.regs rDLen = D.length) :
    ∃ y, ExecWithin w buildPtsCode x y
        (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 30) ∧
      BuildPtsPost st fr dPtr S D x.mem y := by
  have hse := hS.state_end_le
  have hf0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  have hf1 : Fits w 1 := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  let s1 := x.set rZero 0; let s2 := s1.set rOne 1; let s3 := s2.set rInD fr
  have hs13 : ExecWithin (B := .standard) w
      (Code.seq (.op (.const rZero 0)) <| Code.seq (.op (.const rOne 1)) <| .op (.copy rInD rFr))
      x s3 3 := by
    have h : ∃ y, ExecWithin (B := .standard) w
        (Code.seq (.op (.const rZero 0)) <| Code.seq (.op (.const rOne 1)) <| .op (.copy rInD rFr))
        x y 3 ∧ y = s3 := by
      refine WP.exists_execWithin ?_; wram_exec [hf0, hf1, hrFr]; rfl
    obtain ⟨y, hy, rfl⟩ := h; exact hy
  have hSF := Ops.setFlagsCode_spec (val := 1) (s := s3.comap fSetFlags) hD hD_lt (Or.inl hdEnd)
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) hf1
    (by dsimp only [Data.comap, Function.comp_apply, fSetFlags]; wram_simp [s3])
    (by dsimp only [Data.comap, Function.comp_apply, fSetFlags]; wram_simp [s3, s2, s1, hrDPtr])
    (by dsimp only [Data.comap, Function.comp_apply, fSetFlags]; wram_simp [s3, s2, s1, hrDLen])
    (by dsimp only [Data.comap, Function.comp_apply, fSetFlags]; wram_simp [s3, s2])
  obtain ⟨s4, hs4Exec, ⟨hFlag4, hOut4, hs4InD, hs4DPtr, hs4DLen, hs4One⟩, hs4Frame⟩ :=
    ExecWithin.rename_post fSetFlags_inj hSF
  have hs4InDMem : ∀ v < S.adj.length, s4.mem (fr + v) = if v ∈ D then 1 else 0 := fun v hv => by
    have h := hFlag4 v hv; simp only [Data.comap_mem, s3, s2, s1, Data.set_mem] at h
    rw [h, hS.zero_above (fr + v) (by omega)]
  obtain ⟨y, hyAfter, hyPts, hyPre, hyZero, hySt, hyDPtr, hyDLen, hyPtsP, hyPtsL, hyFr⟩ :=
    exec_buildPtsAfterFlags hwf hS hfit
      ((hs4Frame rSt (fSetFlags_ne (Or.inl rfl))).trans (by wram_simp [s3, s2, s1, hrSt]))
      hs4InD
      ((hs4Frame rZero (fSetFlags_ne (Or.inr rfl))).trans (by wram_simp [s3, s2, s1]))
      hs4One hs4DPtr hs4DLen (fun a ha => hOut4 a (Or.inl ha)) hs4InDMem
      (fun a ha => (hOut4 a (Or.inr ha)).trans (hS.zero_above a (by omega)))
  have hfull : ExecWithin w buildPtsCode x y
      (20 * S.alive.length + 10 * Algorithm.numEdges S.adj + 7 * D.length + 30) := by
    unfold buildPtsCode; obtain ⟨_, _, he1⟩ := hs13
    cases he1 with | seq ha hbc => cases hbc with | seq hb hc =>
      exact (ha.within.seq (hb.within.seq (hc.within.seq (hs4Exec.seq hyAfter)))).mono (by omega)
  exact ⟨y, hfull, ⟨hyPts, hyPre, hyZero, hySt, hyDPtr, hyDLen, hyPtsP, hyPtsL, hyFr⟩⟩

end BuildPtsSpec

/-! ## Helper 2: `unpackMatchCode_spec` -/

section UnpackMatchSpec
open UnpackMatchReg

/-- Loop invariant of `unpackMatchCode`. -/
private structure UnpackMatchInv (mem0 : ℕ → ℕ) (mPtr fr : ℕ) (M : List (ℕ × ℕ))
    (d : Data 10) : Prop where
  regs_rMPtr_eq : d.regs rMPtr = mPtr
  regs_rMLen_eq : d.regs rMLen = M.length
  regs_rMFst_eq : d.regs rMFst = fr
  regs_rMSnd_eq : d.regs rMSnd = fr + M.length
  regs_rOne_eq : d.regs rOne = 1
  rI_le : d.regs rI ≤ M.length
  regs_rSrc_eq : d.regs rSrc = mPtr + 2 * d.regs rI
  mem_fst : ∀ k, k < d.regs rI → (hkM : k < M.length) → d.mem (fr + k) = M[k].1
  mem_snd : ∀ k, k < d.regs rI → (hkM : k < M.length) → d.mem (fr + M.length + k) = M[k].2
  frame_below : ∀ a < fr, d.mem a = mem0 a
  zero_above : ∀ a, fr + 2 * M.length ≤ a → d.mem a = 0

/-- One step of `unpackMatchBody`. -/
private theorem unpackMatchBody_step {w mPtr fr : ℕ} {mem0 : ℕ → ℕ} {M : List (ℕ × ℕ)}
    {d : Data 10}
    (hM : Matching.HoldsMatching mem0 mPtr M) (hmEnd : mPtr + 2 * M.length ≤ fr)
    (hfit : Fits w (fr + 2 * M.length))
    (hI : UnpackMatchInv mem0 mPtr fr M d) (hc : (Cond.lt rI rMLen).Holds d) :
    ∃ y, ExecWithin w unpackMatchBody d y 9 ∧
      UnpackMatchInv mem0 mPtr fr M y ∧ M.length - y.regs rI < M.length - d.regs rI := by
  set i := d.regs rI
  have hi : i < M.length := by simpa only [Cond.holds_lt, hI.regs_rMLen_eq] using hc
  have hf1 : Fits w (fr + i) := hfit.of_le (by omega)
  have hf2 : Fits w (mPtr + 2 * i + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (fr + M.length + i) := hfit.of_le (by omega)
  have hf4 : Fits w (mPtr + 2 * i + 1 + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (i + 1) := hfit.of_le (by omega)
  have hm1 : d.mem (mPtr + 2 * i) = M[i].1 := by
    rw [hI.frame_below _ (by omega)]; exact hM.get_fst i hi
  have hm2 : d.mem (mPtr + 2 * i + 1) = M[i].2 := by
    rw [hI.frame_below _ (by omega)]; exact hM.get_snd i hi
  refine WP.exists_execWithin ?_
  unfold unpackMatchBody
  wram_exec [hI.regs_rSrc_eq, hI.regs_rMFst_eq, hI.regs_rMSnd_eq, hI.regs_rOne_eq, hm1, hf1, hf2,
    hf3, hf4, hf5, show mPtr + 2 * i + 1 ≠ fr + i by omega, hm2]
  refine ⟨⟨by wram_simp [hI.regs_rMPtr_eq], by wram_simp [hI.regs_rMLen_eq],
    by wram_simp [hI.regs_rMFst_eq], by wram_simp [hI.regs_rMSnd_eq],
    by wram_simp [hI.regs_rOne_eq], by wram_simp; omega, by wram_simp; omega,
    ?_, ?_, ?_, ?_⟩, by wram_simp; omega⟩
  · intro k hk hkM; wram_simp at hk
    by_cases hki : k < i
    · wram_simp [show fr + k ≠ fr + M.length + i by omega, show fr + k ≠ fr + i by omega]
      exact hI.mem_fst k hki hkM
    · have hkEq : k = i := by omega
      subst hkEq; wram_simp [show fr + i ≠ fr + M.length + i by omega]; exact hm1
  · intro k hk hkM; wram_simp at hk
    by_cases hki : k < i
    · wram_simp [show fr + M.length + k ≠ fr + M.length + i by omega,
        show fr + M.length + k ≠ fr + i by omega]
      exact hI.mem_snd k hki hkM
    · have hkEq : k = i := by omega
      subst hkEq; wram_simp; exact hm2
  · intro a ha
    wram_simp [show a ≠ fr + M.length + i by omega, show a ≠ fr + i by omega]
    exact hI.frame_below a ha
  · intro a ha
    wram_simp [show a ≠ fr + M.length + i by omega, show a ≠ fr + i by omega]
    exact hI.zero_above a ha

/-- Postcondition of `unpackMatchCode`: first and second components of `M` are unpacked at `fr`
and `fr + M.length`, memory outside `[fr, fr + 2 * M.length)` is framed/zero, and output registers
are set. -/
structure UnpackMatchPost (fr : ℕ) (M : List (ℕ × ℕ)) (mem₀ : ℕ → ℕ) (y : Data 10) : Prop where
  /-- First components `M.map Prod.fst` are stored at `fr`. -/
  holds_fst : Block.HoldsList fr (M.map Prod.fst) y.mem
  /-- Second components `M.map Prod.snd` are stored at `fr + M.length`. -/
  holds_snd : Block.HoldsList (fr + M.length) (M.map Prod.snd) y.mem
  /-- Memory strictly below `fr` is unchanged. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above `fr + 2 * M.length` is zero. -/
  zero_above : ∀ a, fr + 2 * M.length ≤ a → y.mem a = 0
  /-- First-components pointer register `rMFst` equals `fr`. -/
  regs_rMFst_eq : y.regs rMFst = fr
  /-- Second-components pointer register `rMSnd` equals `fr + M.length`. -/
  regs_rMSnd_eq : y.regs rMSnd = fr + M.length
  /-- Frontier register `rFr` advances to `fr + 2 * M.length`. -/
  regs_rFr_eq : y.regs rFr = fr + 2 * M.length

/-- Specification of `unpackMatchCode`: splits an interleaved `HoldsMatching` at `mPtr` into
`M.map Prod.fst` at `fr` and `M.map Prod.snd` at `fr + M.length`, advancing `rFr` to
`fr + 2 * M.length`, in `11 * M.length + 8` instructions. -/
theorem unpackMatchCode_spec {w mPtr fr : ℕ} {M : List (ℕ × ℕ)} {x : Data 10}
    (hM : Matching.HoldsMatching x.mem mPtr M) (hmEnd : mPtr + 2 * M.length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0) (hfit : Fits w (fr + 2 * M.length)) (hf1 : Fits w 1)
    (hrMPtr : x.regs rMPtr = mPtr) (hrMLen : x.regs rMLen = M.length) (hrFr : x.regs rFr = fr) :
    ∃ y, ExecWithin w unpackMatchCode x y (11 * M.length + 8) ∧
      UnpackMatchPost fr M x.mem y := by
  have hf0 : Fits w 0 := hf1.of_le (Nat.zero_le _)
  have hfSnd : Fits w (fr + M.length) := hfit.of_le (by omega)
  obtain ⟨z, hzExec, hIz, hzIdx⟩ : ∃ z, ExecWithin (B := .standard) w
      (Code.seq (.op (.const rOne 1)) <|
       Code.seq (.op (.copy rMFst rFr)) <|
       Code.seq (.op (.bin .add rMSnd rFr rMLen)) <|
       Code.seq (.op (.copy rSrc rMPtr)) <|
       .op (.const rI 0)) x z 5 ∧
      UnpackMatchInv x.mem mPtr fr M z ∧ z.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf1, hrFr, hrMLen, hfSnd, hrMPtr, hf0]
    refine ⟨⟨by wram_simp [hrMPtr], by wram_simp [hrMLen], by wram_simp [hrFr],
      by wram_simp [hrFr, hrMLen], by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp [hrMPtr], fun k hk _ => by wram_simp at hk, fun k hk _ => by wram_simp at hk,
      fun _ _ => rfl, fun a ha => hzero a (by omega)⟩, by wram_simp⟩
  obtain ⟨s, hsExec, hsI, hsNc⟩ := ExecWithin.loop_invariant (T := 9)
    (UnpackMatchInv x.mem mPtr fr M) (fun d => M.length - d.regs rI)
    (fun d hI hc => unpackMatchBody_step hM hmEnd hfit hI hc) hIz
  have hsIdx : s.regs rI = M.length := by
    have hge : M.length ≤ s.regs rI := by
      simpa only [Cond.holds_lt, hsI.regs_rMLen_eq, not_lt] using hsNc
    exact Nat.le_antisymm hsI.rI_le hge
  let y := s.set rFr (s.regs rMSnd + s.regs rMLen)
  have hyStep : ExecWithin (B := .standard) w (.op (.bin .add rFr rMSnd rMLen)) s y 1 :=
    ExecWithin.bin (f := .add) (by
      dsimp only [BinOp.eval]; rw [hsI.regs_rMSnd_eq, hsI.regs_rMLen_eq]
      exact hfit.of_le (by omega))
  have hfull : ExecWithin w unpackMatchCode x y (11 * M.length + 8) := by
    unfold unpackMatchCode
    obtain ⟨_, _, he⟩ := hzExec
    cases he with | seq h1 r => cases r with | seq h2 r => cases r with | seq h3 r =>
    cases r with | seq h4 h5 =>
      exact (h1.within.seq (h2.within.seq (h3.within.seq (h4.within.seq (h5.within.seq
        (hsExec.seq hyStep)))))).mono (by rw [hzIdx]; omega)
  refine ⟨y, hfull,
    ⟨fun k => by
      have hkM : k.1 < M.length := by
        have h : k.1 < (M.map Prod.fst).length := k.2; simpa only [List.length_map] using h
      simp only [Block.read, Fin.getElem_fin, List.getElem_map]
      exact hsI.mem_fst k.1 (by omega) hkM,
    fun k => by
      have hkM : k.1 < M.length := by
        have h : k.1 < (M.map Prod.snd).length := k.2; simpa only [List.length_map] using h
      simp only [Block.read, Fin.getElem_fin, List.getElem_map]
      exact hsI.mem_snd k.1 (by omega) hkM,
    hsI.frame_below, hsI.zero_above, by wram_simp [y, hsI.regs_rMFst_eq],
    by wram_simp [y, hsI.regs_rMSnd_eq],
    by wram_simp [y, hsI.regs_rMSnd_eq, hsI.regs_rMLen_eq]; omega⟩⟩

end UnpackMatchSpec

/-! ## Helper 3: `exec_roundUnpackAndUpdate` -/

section RoundUnpackAndUpdate
open StepReg

/-- Helper: distinctness of `stepRegs` registers from distinct indices. -/
private theorem stepReg_ne_prep {F : FlowOracle} {C : StepCallees}
    {r1 r2 : Fin (stepRegs F C)} (h : r1.1 ≠ r2.1) : r1 ≠ r2 :=
  fun heq => h (congrArg Fin.val heq)

/-- Helper: copies 5 caller registers (`< 18`) into 5 pairwise distinct `smallBank` (`23`) slots
before continuation `rest`, preserving memory, caller registers `< 18`, and all other `smallBank`
slots. -/
private theorem exec_copy5ToSB23_seq (F : FlowOracle) (C : StepCallees)
    {w : ℕ} {x : Data (stepRegs F C)} (rest : Code .standard (stepRegs F C))
    (d1 d2 d3 d4 d5 : Fin 23) (s1 s2 s3 s4 s5 : Fin (stepRegs F C))
    (hnd : [d1, d2, d3, d4, d5].Nodup)
    (hs2 : s2.1 < 18) (hs3 : s3.1 < 18) (hs4 : s4.1 < 18) (hs5 : s5.1 < 18) :
    let sb := smallBank F C (by decide : 23 ≤ 23)
    ∃ z : Data (stepRegs F C),
      (∀ y T, ExecWithin w rest z y T →
        ExecWithin w
          (Code.seq (.op (.copy (sb d1) s1)) <| Code.seq (.op (.copy (sb d2) s2)) <|
           Code.seq (.op (.copy (sb d3) s3)) <| Code.seq (.op (.copy (sb d4) s4)) <|
           Code.seq (.op (.copy (sb d5) s5)) <| rest) x y (T + 5)) ∧
      z.mem = x.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 18 → z.regs r = x.regs r) ∧
      (∀ i : Fin 23, i ≠ d1 → i ≠ d2 → i ≠ d3 → i ≠ d4 → i ≠ d5 → z.regs (sb i) = x.regs (sb i)) ∧
      z.regs (sb d1) = x.regs s1 ∧ z.regs (sb d2) = x.regs s2 ∧ z.regs (sb d3) = x.regs s3 ∧
      z.regs (sb d4) = x.regs s4 ∧ z.regs (sb d5) = x.regs s5 := by
  intro sb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩ := hnd
  let c1 := x.set (sb d1) (x.regs s1); let c2 := c1.set (sb d2) (c1.regs s2)
  let c3 := c2.set (sb d3) (c2.regs s3); let c4 := c3.set (sb d4) (c3.regs s4)
  let c5 := c4.set (sb d5) (c4.regs s5)
  have hcal : ∀ (d : Data (stepRegs F C)) (i : Fin 23) (v : ℕ) (r : Fin (stepRegs F C)),
      r.1 < 18 → (d.set (sb i) v).regs r = d.regs r :=
    fun d i v r hr => set_regs_ne (by simp only [sb, smallBank]; omega) d v
  have hsbNe : ∀ (d : Data (stepRegs F C)) (i j : Fin 23) (v : ℕ),
      j ≠ i → (d.set (sb i) v).regs (sb j) = d.regs (sb j) :=
    fun d i j v hne => set_regs_ne (fun h => hne (smallBank_inj F C _ (Fin.ext h)).symm) d v
  exact ⟨c5, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq (ExecWithin.copy.seq hR))))).mono (by omega), rfl,
    fun r hr => by dsimp only [c5, c4, c3, c2, c1]; repeat rw [hcal _ _ _ _ hr],
    fun i hi1 hi2 hi3 hi4 hi5 => by
      dsimp only [c5, c4, c3, c2, c1]
      rw [hsbNe _ _ _ _ hi5, hsbNe _ _ _ _ hi4, hsbNe _ _ _ _ hi3,
        hsbNe _ _ _ _ hi2, hsbNe _ _ _ _ hi1],
    by dsimp only [c5, c4, c3, c2, c1]
       rw [hsbNe _ _ _ _ h15, hsbNe _ _ _ _ h14, hsbNe _ _ _ _ h13,
         hsbNe _ _ _ _ h12, set_regs_self],
    by dsimp only [c5, c4, c3, c2, c1]
       rw [hsbNe _ _ _ _ h25, hsbNe _ _ _ _ h24, hsbNe _ _ _ _ h23,
         set_regs_self, hcal _ _ _ _ hs2],
    by dsimp only [c5, c4, c3, c2, c1]
       rw [hsbNe _ _ _ _ h35, hsbNe _ _ _ _ h34, set_regs_self, hcal _ _ _ _ hs3,
         hcal _ _ _ _ hs3],
    by dsimp only [c5, c4, c3, c2, c1]
       rw [hsbNe _ _ _ _ h45, set_regs_self, hcal _ _ _ _ hs4, hcal _ _ _ _ hs4,
         hcal _ _ _ _ hs4],
    by dsimp only [c5, c4, c3, c2, c1]
       rw [set_regs_self, hcal _ _ _ _ hs5, hcal _ _ _ _ hs5, hcal _ _ _ _ hs5, hcal _ _ _ _ hs5]⟩

/-- Helper: stages the 10 arguments of `Ops.roundAndRemoveUpdateCode` into `smallBank` (`23`)
before continuation `rest`. -/
private theorem exec_stageRRArgs_seq (F : FlowOracle) (C : StepCallees)
    {w st fr5 dLen tD ptsLen fr4 mLen : ℕ} {b3 : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hb3St : b3.regs (rSt F C) = st) (hb3Fr : b3.regs (rFr F C) = fr5)
    (hb3DLen : b3.regs (rDLen F C) = dLen) (hb3TD : b3.regs (rTD F C) = tD)
    (hb3PtsLen : b3.regs (rPtsLen F C) = ptsLen) (hb3MFst : b3.regs (rMFst F C) = fr4)
    (hb3MSnd : b3.regs (rMSnd F C) = fr4 + mLen) (hb3MLen : b3.regs (rMLen F C) = mLen) :
    let sbRR := smallBank F C (by decide : 23 ≤ 23)
    ∃ c10, (∀ y T, ExecWithin w rest c10 y T →
      ExecWithin w
        (Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rSt) (rSt F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rFr) (rFr F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rDPtr) (rDPtr F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rDLen) (rDLen F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rTD) (rTD F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsPtr) (rPtsPtr F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsLen) (rPtsLen F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMFst) (rMFst F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMSnd) (rMSnd F C))) <|
         Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMLen) (rMLen F C))) <| rest)
        b3 y (T + 10)) ∧
      c10.mem = b3.mem ∧ (∀ r : Fin (stepRegs F C), r.1 < 18 → c10.regs r = b3.regs r) ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rSt) = st ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rFr) = fr5 ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rDPtr) = b3.regs (rDPtr F C) ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rDLen) = dLen ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rTD) = tD ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rPtsPtr) = b3.regs (rPtsPtr F C) ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rPtsLen) = ptsLen ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rMFst) = fr4 ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rMSnd) = fr4 + mLen ∧
      c10.regs (sbRR Ops.RoundAndRemoveReg.rMLen) = mLen := by
  intro sbRR
  let tail : Code .standard (stepRegs F C) :=
    Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsPtr) (rPtsPtr F C))) <|
    Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rPtsLen) (rPtsLen F C))) <|
    Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMFst) (rMFst F C))) <|
    Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMSnd) (rMSnd F C))) <|
    Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rMLen) (rMLen F C))) <| rest
  obtain ⟨c5, hc5Wrap, hc5Mem, hc5Cal, _, hSt, hFr, hDPtr, hDLen, hTD⟩ := exec_copy5ToSB23_seq F C
    tail Ops.RoundAndRemoveReg.rSt Ops.RoundAndRemoveReg.rFr Ops.RoundAndRemoveReg.rDPtr
    Ops.RoundAndRemoveReg.rDLen Ops.RoundAndRemoveReg.rTD
    (rSt F C) (rFr F C) (rDPtr F C) (rDLen F C) (rTD F C) (by decide)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨c10, hc10Wrap, hc10Mem, hc10Cal, hc10Sb, hPtsP, hPtsL, hMFst, hMSnd, hMLen⟩ :=
    exec_copy5ToSB23_seq F C (x := c5) rest Ops.RoundAndRemoveReg.rPtsPtr
      Ops.RoundAndRemoveReg.rPtsLen Ops.RoundAndRemoveReg.rMFst Ops.RoundAndRemoveReg.rMSnd
      Ops.RoundAndRemoveReg.rMLen (rPtsPtr F C) (rPtsLen F C) (rMFst F C) (rMSnd F C) (rMLen F C)
      (by decide) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  exact ⟨c10, fun y T hR => (hc5Wrap y (T + 5) (hc10Wrap y T hR)).mono (by omega),
    hc10Mem.trans hc5Mem, fun r hr => (hc10Cal r hr).trans (hc5Cal r hr),
    (hc10Sb _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hSt.trans hb3St),
    (hc10Sb _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hFr.trans hb3Fr),
    (hc10Sb _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hDPtr,
    (hc10Sb _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hDLen.trans hb3DLen),
    (hc10Sb _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hTD.trans hb3TD),
    hPtsP.trans (hc5Cal _ (by dsimp only; omega)),
    hPtsL.trans ((hc5Cal _ (by dsimp only; omega)).trans hb3PtsLen),
    hMFst.trans ((hc5Cal _ (by dsimp only; omega)).trans hb3MFst),
    hMSnd.trans ((hc5Cal _ (by dsimp only; omega)).trans hb3MSnd),
    hMLen.trans ((hc5Cal _ (by dsimp only; omega)).trans hb3MLen)⟩

/-- Helper: stage the 10 arguments into `smallBank` (`23`), run `Ops.roundAndRemoveUpdateCode`,
and copy `rFr` back to the caller. -/
private theorem exec_roundRRUpdate (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 fr4 fr5 : ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)}
    {b3 : Data (stepRegs F C)}
    (hwf : StateWellFormed S) (hSu : HoldsState b3.mem st ℓ capE fr5 S)
    (hDu : Block.HoldsList (b3.regs (rDPtr F C)) D b3.mem) (hD_lt : ∀ t ∈ D, t < S.adj.length)
    (hdGe : fr1 ≤ b3.regs (rDPtr F C)) (hdEnd : b3.regs (rDPtr F C) + D.length ≤ fr5)
    (hse1 : stateEnd st S.adj.length capE ≤ fr1)
    (hPtsu : Block.HoldsList (b3.regs (rPtsPtr F C)) pts b3.mem)
    (hPts_lt : ∀ p ∈ pts, p < S.adj.length)
    (hptsGe : fr1 ≤ b3.regs (rPtsPtr F C)) (hptsEnd : b3.regs (rPtsPtr F C) + pts.length ≤ fr5)
    (huFst : Block.HoldsList fr4 (M.map Prod.fst) b3.mem)
    (huSnd : Block.HoldsList (fr4 + M.length) (M.map Prod.snd) b3.mem)
    (hM_lt : ∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length)
    (hfr14 : fr1 ≤ fr4) (hfr5Eq : fr5 = fr4 + 2 * M.length)
    (htD_lt : D.headD 0 < S.adj.length)
    (hb3St : b3.regs (rSt F C) = st) (hb3Fr : b3.regs (rFr F C) = fr5)
    (hb3DLen : b3.regs (rDLen F C) = D.length) (hb3TD : b3.regs (rTD F C) = D.headD 0)
    (hb3PtsLen : b3.regs (rPtsLen F C) = pts.length)
    (hb3MFst : b3.regs (rMFst F C) = fr4) (hb3MSnd : b3.regs (rMSnd F C) = fr4 + M.length)
    (hb3MLen : b3.regs (rMLen F C) = M.length)
    (hfit : Fits w (fr5 + S.adj.length)) :
    let sbRR := smallBank F C (by decide : 23 ≤ 23)
    ∃ y, ExecWithin w
        (Code.seq (.op (.copy (sbRR Ops.RoundAndRemoveReg.rSt) (rSt F C))) <|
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
         .op (.copy (rFr F C) (sbRR Ops.RoundAndRemoveReg.rFr)))
        b3 y (42 * S.adj.length + 12 * Algorithm.numEdges S.adj +
          14 * D.length + 14 * pts.length + 11 * M.length + 92) ∧
      HoldsState y.mem st ℓ capE fr5 (Ops.roundAndRemoveState S D (D.headD 0) pts M) ∧
      y.regs (rSt F C) = st ∧ y.regs (rFr F C) = fr5 := by
  intro sbRR
  let tail : Code .standard (stepRegs F C) :=
    Code.seq (Ops.roundAndRemoveUpdateCode.rename sbRR)
      (.op (.copy (rFr F C) (sbRR Ops.RoundAndRemoveReg.rFr)))
  obtain ⟨c10, hc10Wrap, hc10Mem, hc10Cal, hSt, hFr, hDPtr, hDLen, hTD, hPtsP, hPtsL,
      hMFst, hMSnd, hMLen⟩ :=
    exec_stageRRArgs_seq F C tail hb3St hb3Fr hb3DLen hb3TD hb3PtsLen hb3MFst hb3MSnd hb3MLen
  have hRR := Ops.roundAndRemoveUpdateCode_spec (s := c10.comap sbRR) hwf (hc10Mem ▸ hSu)
    (hc10Mem ▸ hDu) hD_lt (Or.inr ⟨by omega, hdEnd⟩) htD_lt (hc10Mem ▸ hPtsu) hPts_lt
    (Or.inr ⟨by omega, hptsEnd⟩) (hc10Mem ▸ huFst) (hc10Mem ▸ huSnd) hM_lt
    (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩) hfit
    hSt hFr hDPtr hDLen hTD hPtsP hPtsL hMFst hMSnd hMLen
  obtain ⟨d, hdExec, ⟨hdS, _, _, hdFr⟩, hdFrame⟩ :=
    ExecWithin.rename_post (smallBank_inj F C (by decide : 23 ≤ 23)) hRR
  let y := d.set (rFr F C) (d.regs (sbRR Ops.RoundAndRemoveReg.rFr))
  have hdSt : d.regs (rSt F C) = st := by
    rw [hdFrame (rSt F C) fun j => smallBank_ne_caller F C _ j (by dsimp only; omega),
      hc10Cal _ (by dsimp only; omega), hb3St]
  exact ⟨y, (hc10Wrap y _ (hdExec.seq ExecWithin.copy)).mono (by omega), hdS,
    by dsimp only [y]; rw [set_regs_ne (by dsimp only; omega), hdSt],
    by dsimp only [y]; rw [set_regs_self]; exact hdFr⟩

/-- Helper: executes `unpackMatchCode` in `smallBank` (`10`) and extracts `(rMFst, rMSnd, rFr)`
into caller registers before continuation `rest`. -/
private theorem exec_roundUnpackOnly_seq (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr4 : ℕ} {S : Algorithm.GLWState} {M : List (ℕ × ℕ)} {x : Data (stepRegs F C)}
    (rest : Code .standard (stepRegs F C))
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr4 S)
    (hM : Matching.HoldsMatching x.mem (x.regs (rMPtr F C)) M)
    (hmEnd : x.regs (rMPtr F C) + 2 * M.length ≤ fr4)
    (hrFr : x.regs (rFr F C) = fr4) (hrMLen : x.regs (rMLen F C) = M.length)
    (hfit : Fits w (fr4 + 2 * M.length)) :
    let sbUnp := smallBank F C (by decide : 10 ≤ 23)
    let fr5 := fr4 + 2 * M.length
    ∃ b3, (∀ y T, ExecWithin w rest b3 y T →
      ExecWithin w
        (Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMPtr) (rMPtr F C))) <|
         Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMLen) (rMLen F C))) <|
         Code.seq (.op (.copy (sbUnp UnpackMatchReg.rFr) (rFr F C))) <|
         Code.seq (unpackMatchCode.rename sbUnp) <|
         Code.seq (.op (.copy (rMFst F C) (sbUnp UnpackMatchReg.rMFst))) <|
         Code.seq (.op (.copy (rMSnd F C) (sbUnp UnpackMatchReg.rMSnd))) <|
         Code.seq (.op (.copy (rFr F C) (sbUnp UnpackMatchReg.rFr))) <| rest)
        x y (11 * M.length + 14 + T)) ∧
      HoldsState b3.mem st ℓ capE fr5 S ∧
      Block.HoldsList fr4 (M.map Prod.fst) b3.mem ∧
      Block.HoldsList (fr4 + M.length) (M.map Prod.snd) b3.mem ∧
      (∀ a < fr4, b3.mem a = x.mem a) ∧
      (∀ r : Fin (stepRegs F C), r.1 < 18 → r ≠ rMFst F C → r ≠ rMSnd F C → r ≠ rFr F C →
        b3.regs r = x.regs r) ∧
      b3.regs (rMFst F C) = fr4 ∧ b3.regs (rMSnd F C) = fr4 + M.length ∧
      b3.regs (rFr F C) = fr5 := by
  intro sbUnp fr5
  have hse := hS.state_end_le
  have hf1 : Fits w 1 := hfit.of_le (by dsimp only [stateEnd] at hse; omega)
  let a1 := x.set (sbUnp UnpackMatchReg.rMPtr) (x.regs (rMPtr F C))
  let a2 := a1.set (sbUnp UnpackMatchReg.rMLen) (a1.regs (rMLen F C))
  let a3 := a2.set (sbUnp UnpackMatchReg.rFr) (a2.regs (rFr F C))
  have ha3Cal : ∀ r : Fin (stepRegs F C), r.1 < 18 → a3.regs r = x.regs r := fun r hr => by
    dsimp only [a3, a2, a1]; repeat rw [set_regs_ne (by simp only [sbUnp, smallBank]; omega)]
  obtain ⟨u₀, hu₀Exec, ⟨hu₀Fst, hu₀Snd, hu₀Pre, hu₀Zero, hu₀rF, hu₀rS, hu₀rFr⟩⟩ :=
    unpackMatchCode_spec (x := a3.comap sbUnp) hM hmEnd hS.zero_above hfit hf1
      (by dsimp only [Data.comap, Function.comp_apply, a3, a2, a1]
          rw [set_regs_ne (by simp only [sbUnp, smallBank]; omega),
            set_regs_ne (by simp only [sbUnp, smallBank]; omega), set_regs_self])
      (by dsimp only [Data.comap, Function.comp_apply, a3, a2, a1]
          rw [set_regs_ne (by simp only [sbUnp, smallBank]; omega), set_regs_self,
            set_regs_ne (by simp only [sbUnp, smallBank]; omega), hrMLen])
      (by dsimp only [Data.comap, Function.comp_apply, a3, a2, a1]
          rw [set_regs_self, set_regs_ne (by simp only [sbUnp, smallBank]; omega),
            set_regs_ne (by simp only [sbUnp, smallBank]; omega), hrFr])
  obtain ⟨u, huExec, ⟨huFst, huSnd, huPre, huZero, hurF, hurS, hurFr⟩, huFrame⟩ :=
    ExecWithin.rename_post
      (Q := fun s => Block.HoldsList fr4 (M.map Prod.fst) s.mem ∧
        Block.HoldsList (fr4 + M.length) (M.map Prod.snd) s.mem ∧
        (∀ a < fr4, s.mem a = x.mem a) ∧ (∀ a, fr4 + 2 * M.length ≤ a → s.mem a = 0) ∧
        s.regs UnpackMatchReg.rMFst = fr4 ∧ s.regs UnpackMatchReg.rMSnd = fr4 + M.length ∧
        s.regs UnpackMatchReg.rFr = fr4 + 2 * M.length)
      (smallBank_inj F C (by decide : 10 ≤ 23))
      ⟨u₀, hu₀Exec, hu₀Fst, hu₀Snd, hu₀Pre, hu₀Zero, hu₀rF, hu₀rS, hu₀rFr⟩
  have huCal : ∀ r : Fin (stepRegs F C), r.1 < 18 → u.regs r = x.regs r := fun r hr =>
    (huFrame r fun j => smallBank_ne_caller F C _ j hr).trans (ha3Cal r hr)
  let b1 := u.set (rMFst F C) (u.regs (sbUnp UnpackMatchReg.rMFst))
  let b2 := b1.set (rMSnd F C) (b1.regs (sbUnp UnpackMatchReg.rMSnd))
  let b3 := b2.set (rFr F C) (b2.regs (sbUnp UnpackMatchReg.rFr))
  exact ⟨b3, fun y T hR => (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (huExec.seq (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq hR))))))).mono
      (by omega),
    hS.frame_above_fr hwf (by dsimp only [fr5]; omega) huPre huZero, huFst, huSnd, huPre,
    fun r hr h1 h2 h3 => by
      dsimp only [b3, b2, b1]
      rw [set_regs_ne (fun h => h3 (Fin.ext h.symm)), set_regs_ne (fun h => h2 (Fin.ext h.symm)),
        set_regs_ne (fun h => h1 (Fin.ext h.symm)), huCal r hr],
    by dsimp only [b3, b2, b1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_ne (by dsimp only; omega), set_regs_self]
       exact hurF,
    by dsimp only [b3, b2, b1]
       rw [set_regs_ne (by dsimp only; omega), set_regs_self,
         set_regs_ne (by simp only [sbUnp, smallBank]; omega)]; exact hurS,
    by dsimp only [b3, b2, b1]
       rw [set_regs_self, set_regs_ne (by simp only [sbUnp, smallBank]; omega),
         set_regs_ne (by simp only [sbUnp, smallBank]; omega)]; exact hurFr⟩

/-- Executes the tail of `roundRemoveCode` (`unpackMatchCode` followed by
`Ops.roundAndRemoveUpdateCode`) once `(rMPtr, rMLen, rFr)` hold matching `M` below `fr4`. -/
theorem exec_roundUnpackAndUpdate (F : FlowOracle) (C : StepCallees)
    {w st ℓ capE fr1 fr4 : ℕ} {S : Algorithm.GLWState} {D pts : List ℕ} {M : List (ℕ × ℕ)}
    {x : Data (stepRegs F C)}
    (hwf : StateWellFormed S) (hS : HoldsState x.mem st ℓ capE fr4 S)
    (hD : Block.HoldsList (x.regs (rDPtr F C)) D x.mem) (hD_lt : ∀ t ∈ D, t < S.adj.length)
    (hdGe : fr1 ≤ x.regs (rDPtr F C)) (hdEnd : x.regs (rDPtr F C) + D.length ≤ fr4)
    (hse1 : stateEnd st S.adj.length capE ≤ fr1) (hfr14 : fr1 ≤ fr4)
    (hPts : Block.HoldsList (x.regs (rPtsPtr F C)) pts x.mem)
    (hPts_lt : ∀ p ∈ pts, p < S.adj.length)
    (hptsGe : fr1 ≤ x.regs (rPtsPtr F C)) (hptsEnd : x.regs (rPtsPtr F C) + pts.length ≤ fr4)
    (hM : Matching.HoldsMatching x.mem (x.regs (rMPtr F C)) M)
    (hM_lt : ∀ pt ∈ M, pt.1 < S.adj.length ∧ pt.2 < S.adj.length)
    (hmEnd : x.regs (rMPtr F C) + 2 * M.length ≤ fr4)
    (htD_lt : D.headD 0 < S.adj.length)
    (hrSt : x.regs (rSt F C) = st) (hrFr : x.regs (rFr F C) = fr4)
    (hrDLen : x.regs (rDLen F C) = D.length) (hrTD : x.regs (rTD F C) = D.headD 0)
    (hrPtsLen : x.regs (rPtsLen F C) = pts.length) (hrMLen : x.regs (rMLen F C) = M.length)
    (hfit : Fits w (fr4 + 2 * M.length + S.adj.length)) :
    let sbUnp := smallBank F C (by decide : 10 ≤ 23)
    let sbRR := smallBank F C (by decide : 23 ≤ 23)
    ∃ y, ExecWithin w
        (Code.seq (.op (.copy (sbUnp UnpackMatchReg.rMPtr) (rMPtr F C))) <|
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
         .op (.copy (rFr F C) (sbRR Ops.RoundAndRemoveReg.rFr)))
        x y (42 * S.adj.length + 12 * Algorithm.numEdges S.adj +
          14 * D.length + 14 * pts.length + 22 * M.length + 106) ∧
      HoldsState y.mem st ℓ capE (fr4 + 2 * M.length)
        (Ops.roundAndRemoveState S D (D.headD 0) pts M) ∧
      y.regs (rSt F C) = st ∧ y.regs (rFr F C) = fr4 + 2 * M.length := by
  intro sbUnp sbRR
  let rrCode : Code .standard (stepRegs F C) :=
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
  obtain ⟨b3, hb3Wrap, hSu, huFst, huSnd, huPre, hb3Keep, hb3MFst, hb3MSnd, hb3Fr⟩ :=
    exec_roundUnpackOnly_seq F C rrCode hwf hS hM hmEnd hrFr hrMLen (hfit.of_le (by omega))
  have hb3Eq : ∀ r : Fin (stepRegs F C), r.1 < 18 → r ≠ rMFst F C → r ≠ rMSnd F C →
      r ≠ rFr F C → b3.regs r = x.regs r := hb3Keep
  have hb3DPtr : b3.regs (rDPtr F C) = x.regs (rDPtr F C) := hb3Eq _ (by dsimp only; omega)
    (stepReg_ne_prep (by dsimp only; omega)) (stepReg_ne_prep (by dsimp only; omega))
    (stepReg_ne_prep (by dsimp only; omega))
  have hb3PtsPtr : b3.regs (rPtsPtr F C) = x.regs (rPtsPtr F C) := hb3Eq _ (by dsimp only; omega)
    (stepReg_ne_prep (by dsimp only; omega)) (stepReg_ne_prep (by dsimp only; omega))
    (stepReg_ne_prep (by dsimp only; omega))
  obtain ⟨y, hyRR, hdS, hySt, hyFr⟩ := exec_roundRRUpdate F C (b3 := b3) hwf hSu
    (hb3DPtr.symm ▸ hD.frame fun a _ ha => huPre a (by omega)) hD_lt
    (hb3DPtr.symm ▸ hdGe) (hb3DPtr.symm ▸ (by omega)) hse1
    (hb3PtsPtr.symm ▸ hPts.frame fun a _ ha => huPre a (by omega)) hPts_lt
    (hb3PtsPtr.symm ▸ hptsGe) (hb3PtsPtr.symm ▸ (by omega)) huFst huSnd hM_lt hfr14 rfl htD_lt
    ((hb3Eq _ (by dsimp only; omega) (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))).trans hrSt) hb3Fr
    ((hb3Eq _ (by dsimp only; omega) (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))).trans hrDLen)
    ((hb3Eq _ (by dsimp only; omega) (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))).trans hrTD)
    ((hb3Eq _ (by dsimp only; omega) (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))).trans hrPtsLen)
    hb3MFst hb3MSnd
    ((hb3Eq _ (by dsimp only; omega) (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))
      (stepReg_ne_prep (by dsimp only; omega))).trans hrMLen) hfit
  exact ⟨y, (hb3Wrap y _ hyRR).mono (by omega), hdS, hySt, hyFr⟩

end RoundUnpackAndUpdate

end Papers.arxiv_2608_30945.RAM.Step

end
