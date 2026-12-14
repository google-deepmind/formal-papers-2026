/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Call.Flow
public import Papers.arxiv_2608_30945.RAM.Matching.NetworkArcs
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Writing `matchingFlowInstance` to memory on the word RAM

Implements the word-RAM network writer for `matchingFlowInstance adj ps ts`
(`RAM/Bridge/Instances.lean`) in `O(n + psDegSum adj ps + |ps| + |ts|)` instructions:

* `writeMatchingNetworkCSRCode : Code .standard 20`: from a CSR graph `Weighted.HoldsCSR`,
  word arrays `ps`, `ts`, and frontier `fr`, writes `len :: (matchingFlowInstance adj ps ts).encode`
  at window base `b = fr + 2 * n + 2` (with `inTs` flags preserved at `[fr, fr + n)` and all cells
  `≥ b + 1 + len` still `0`, establishing `FlowWindow`).
* `writeMatchingNetworkCode : Code .standard 21`: wrapper reading `n`, `offPtr`, `edgePtr` from a
  graph held as `HoldsGraph` (`RAM/Essential/Layout.lean`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow MatchNetReg

/-- Complete CSR network writer: from `MatchNetInput`, writes `len :: I.encode` at
`b = fr + 2 * n + 2`, preserving `inTs` at `[fr, fr + n)` and zeros at `≥ b + 1 + len`. -/
@[expose] def writeMatchingNetworkCSRCode : Code .standard 20 :=
  .seq computeMatchingBitsCode
    (.seq writeMatchHeaderCode
      (.seq writeSrcArcsCode
        (.seq writeMidArcsCode
          (.seq writeSinkArcsCode writeReturnArcCode))))

/-- `writeMatchingNetworkCSRCode` is `rand`-free. -/
theorem isRandFree_writeMatchingNetworkCSRCode : writeMatchingNetworkCSRCode.IsRandFree := by
  decide +kernel

/-! ## Wrapper for `HoldsGraph` (`Fin 21`) -/

/-- Register holding the `HoldsGraph` base address `g` in `writeMatchingNetworkCode`. -/
abbrev rGraphG : Fin 21 := ⟨20, by decide⟩

/-- Setup code unpacking `n`, `offPtr`, `edgePtr` from `HoldsGraph` at `rGraphG`. -/
@[expose] def unpackGraphCode : Code .standard 21 :=
  ram[
    rN.castSucc ← *rGraphG;
    rOne.castSucc ← #1;
    rA.castSucc ← rGraphG + rOne.castSucc;
    rB.castSucc ← *rA.castSucc;
    rC.castSucc ← #3;
    rOff.castSucc ← rGraphG + rC.castSucc;
    rOff.castSucc ← rOff.castSucc + rB.castSucc;
    rOff.castSucc ← rOff.castSucc + rN.castSucc;
    rEdge.castSucc ← rOff.castSucc + rN.castSucc;
    rEdge.castSucc ← rEdge.castSucc + rOne.castSucc
  ]

/-- Complete network writer taking a graph held as `HoldsGraph` at `rGraphG`, `ps` at
`(rPsPtr, rPsLen)`, `ts` at `(rTsPtr, rTsLen)`, and frontier `fr` at `rFr`. -/
@[expose] def writeMatchingNetworkCode : Code .standard 21 :=
  .seq unpackGraphCode (writeMatchingNetworkCSRCode.rename Fin.castSucc)

/-- `writeMatchingNetworkCode` is `rand`-free. -/
theorem isRandFree_writeMatchingNetworkCode : writeMatchingNetworkCode.IsRandFree := by
  decide +kernel

/-! ## Output specification predicate -/

/-- Postcondition of `writeMatchingNetworkCSRCode`: `b = fr + 2 * n + 2` holds
`len :: (matchingFlowInstance adj ps ts).encode` with zeros above `b + 1 + len`, `inTs` holds at
`[fr, fr + n)`, and all memory `< fr` is unchanged. -/
structure MatchNetPost (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr : ℕ) (mem₀ : ℕ → ℕ) (y : Data 20) : Prop where
  /-- Preserved input registers. -/
  regs_in : y.regs rN = adj.length ∧ y.regs rOff = offPtr ∧ y.regs rEdge = edgePtr ∧
    y.regs rPsPtr = psPtr ∧ y.regs rPsLen = ps.length ∧
    y.regs rTsPtr = tsPtr ∧ y.regs rTsLen = ts.length ∧ y.regs rFr = fr
  /-- Window base `b = fr + 2 * n + 2`. -/
  rBase_eq : y.regs rBase = fr + 2 * adj.length + 2
  /-- `inTs` membership flags at `[fr, fr + n)`. -/
  in_ts : ∀ u < adj.length, y.mem (fr + u) = if u ∈ ts then 1 else 0
  /-- Length word at `b` equals `I.encode.length`. -/
  len_eq : y.mem (fr + 2 * adj.length + 2) = (matchingFlowInstance adj ps ts).encode.length
  /-- Encoded instance words stored at `[b + 1, b + 1 + len)`. -/
  words : Block.HoldsList (fr + 2 * adj.length + 3) (matchingFlowInstance adj ps ts).encode y.mem
  /-- Every cell at or above `b + 1 + len` holds `0`. -/
  zero_tail : ∀ a, fr + 2 * adj.length + 3 + (matchingFlowInstance adj ps ts).encode.length ≤ a →
    y.mem a = 0
  /-- Every cell strictly below `fr` is unchanged. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a

/-- `MatchNetPost` directly provides `FlowWindow` at `b = fr + 2 * n + 2` for any window width
`wP` satisfying `I.encode.length + 1 ≤ 2 ^ wP`. -/
theorem MatchNetPost.flowWindow {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr wP : ℕ} {mem₀ : ℕ → ℕ} {y : Data 20}
    (hp : MatchNetPost adj ps ts offPtr edgePtr psPtr tsPtr fr mem₀ y) :
    FlowWindow y.mem (fr + 2 * adj.length + 2) wP (matchingFlowInstance adj ps ts).encode where
  len_eq := hp.len_eq
  word_eq i hi := by
    have h := hp.words.get i hi
    rwa [show fr + 2 * adj.length + 2 + 1 + i = fr + 2 * adj.length + 3 + i by omega]
  zero_tail a ha _ := hp.zero_tail a (by omega)


/-! ## Middle-arc writer specification -/

/-- Encoded middle-layer arcs emitted from the first `j` outgoing neighbours of pre-terminal `p`. -/
private def midRowPrefEnc (adj : List (List ℕ)) (ts : List ℕ) (p : ℕ) (hp : p < adj.length)
    (k : ℕ) : List ℕ :=
  ((adj[p].take k).filter (· ∈ ts)).flatMap fun t => [p, t, 0, 0, 0, 1, 1, 0, 0]

/-- Loop invariant for `writeMidInnerLoop`. -/
private structure MidInnerInv (adj : List (List ℕ)) (ps ts : List ℕ)
    (offPtr edgePtr psPtr tsPtr fr p idx₀ : ℕ) (pref : List ℕ) (mem₀ : ℕ → ℕ)
    (hp : p < adj.length) (d : Data 20) : Prop where
  base : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d
  rA_eq : d.regs rA = p
  rLimb_eq : d.regs rLimb = Weighted.csrOffset adj (p + 1)
  rIdx_eq : d.regs rIdx = idx₀
  e_ge : Weighted.csrOffset adj p ≤ d.regs rInner
  e_le : d.regs rInner ≤ Weighted.csrOffset adj (p + 1)
  dst_eq : d.regs rDst = (fr + 2 * adj.length + 2) +
    (pref ++ midRowPrefEnc adj ts p hp (d.regs rInner - Weighted.csrOffset adj p)).length
  held : Block.HoldsList (fr + 2 * adj.length + 2)
    (pref ++ midRowPrefEnc adj ts p hp (d.regs rInner - Weighted.csrOffset adj p)) d.mem
  zero_above : ∀ a, fr + 2 * adj.length + 2 +
    (pref ++ midRowPrefEnc adj ts p hp (d.regs rInner - Weighted.csrOffset adj p)).length ≤ a →
    d.mem a = 0
  frame_below : ∀ a < fr + 2 * adj.length + 2, d.mem a = mem₀ a

/-- Helper: executes the conditional unit-arc write inside `writeMidInnerLoop`. -/
private theorem writeMidInner_branch {w : ℕ} {adj : List (List ℕ)} {ts : List ℕ}
    {fr p j t : ℕ} {pref : List ℕ} {mem₀ : ℕ → ℕ}
    {hp : p < adj.length} {d d₁ : Data 20} (hj : j < adj[p].length) (ht : t = adj[p][j])
    (h1A : d₁.regs rA = p) (h1B : d₁.regs rB = t)
    (h1D : d₁.regs rD = if t ∈ ts then 1 else 0) (h1One : d₁.regs rOne = 1)
    (h1Stop : d₁.regs rStop = 9)
    (h1Dst : d₁.regs rDst =
      (fr + 2 * adj.length + 2) + (pref ++ midRowPrefEnc adj ts p hp j).length)
    (h1Held : Block.HoldsList (fr + 2 * adj.length + 2)
      (pref ++ midRowPrefEnc adj ts p hp j) d₁.mem)
    (h1Zero : ∀ a, fr + 2 * adj.length + 2 + (pref ++ midRowPrefEnc adj ts p hp j).length ≤ a →
      d₁.mem a = 0)
    (h1Frame : ∀ a < fr + 2 * adj.length + 2, d₁.mem a = mem₀ a)
    (h1F : ∀ r, r ≠ rB → r ≠ rC → r ≠ rD → d₁.regs r = d.regs r)
    (hfit : fr + 2 * adj.length + 2 + pref.length +
      9 * ((adj[p].take (j + 1)).filter (· ∈ ts)).length < 2 ^ w) :
    ∃ d₂, ExecWithin w (.branch (.eq rD rOne) writeUnitArcCode (.op (.copy rD rD))) d₁ d₂ 11 ∧
      d₂.regs rDst =
        (fr + 2 * adj.length + 2) + (pref ++ midRowPrefEnc adj ts p hp (j + 1)).length ∧
      Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ midRowPrefEnc adj ts p hp (j + 1)) d₂.mem ∧
      (∀ a, fr + 2 * adj.length + 2 + (pref ++ midRowPrefEnc adj ts p hp (j + 1)).length ≤ a →
        d₂.mem a = 0) ∧
      (∀ a < fr + 2 * adj.length + 2, d₂.mem a = mem₀ a) ∧
      ∀ r, r ≠ rB → r ≠ rC → r ≠ rD → r ≠ rDst → d₂.regs r = d.regs r := by
  have hstep_row : midRowPrefEnc adj ts p hp (j + 1) =
      midRowPrefEnc adj ts p hp j ++ if t ∈ ts then [p, t, 0, 0, 0, 1, 1, 0, 0] else [] := by
    subst ht; exact midRowEnc_take_succ p adj[p] ts hj
  have hlen_j : (pref ++ midRowPrefEnc adj ts p hp j).length =
      pref.length + 9 * ((adj[p].take j).filter (· ∈ ts)).length := by
    rw [List.length_append]
    exact congrArg (pref.length + ·) (length_midRowEnc p (adj[p].take j) ts)
  by_cases ht_mem : t ∈ ts
  · have hbr : (Cond.eq rD rOne).Holds d₁ := by
      simp only [Cond.holds_eq, h1D, ite_eq_left ht_mem, h1One]
    have hstep_len : ((adj[p].take (j + 1)).filter (· ∈ ts)).length =
        ((adj[p].take j).filter (· ∈ ts)).length + 1 := by
      rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.length_append]
      have h1f : ([adj[p][j]].filter (· ∈ ts)).length = 1 := by
        rw [List.filter_cons, decide_eq_true (ht ▸ ht_mem)]; rfl
      exact congrArg (((adj[p].take j).filter (· ∈ ts)).length + ·) h1f
    obtain ⟨d₂, h2, ⟨h2Dst, h2Held, h2Zero, h2Frame, h2F⟩⟩ := writeUnitArcCode_spec (w := w)
      (pref := pref ++ midRowPrefEnc adj ts p hp j) h1A h1B h1One h1Stop h1Dst h1Held h1Zero
      (by rw [hlen_j]; omega)
    have happ : pref ++ midRowPrefEnc adj ts p hp (j + 1) =
        (pref ++ midRowPrefEnc adj ts p hp j) ++ [p, t, 0, 0, 0, 1, 1, 0, 0] := by
      rw [hstep_row, ite_eq_left ht_mem, List.append_assoc]
    exact ⟨d₂, (ExecWithin.branch_pos hbr h2).mono (by omega),
      by rw [happ]; exact h2Dst, by rw [happ]; exact h2Held, by rw [happ]; exact h2Zero,
      fun a ha => (h2Frame a (by omega)).trans (h1Frame a ha),
      fun r hrB hrC hrD hrDst => (h2F r hrC hrD hrDst).trans (h1F r hrB hrC hrD)⟩
  · have hbr : ¬ (Cond.eq rD rOne).Holds d₁ := by
      simp only [Cond.holds_eq, h1D, ite_eq_right ht_mem, h1One]; omega
    have happ : pref ++ midRowPrefEnc adj ts p hp (j + 1) =
        pref ++ midRowPrefEnc adj ts p hp j := by
      rw [hstep_row, ite_eq_right ht_mem, List.append_nil]
    exact ⟨d₁.set rD (d₁.regs rD), (ExecWithin.branch_neg hbr ExecWithin.copy).mono (by omega),
      by rw [happ]; simp only [Data.set_regs, Function.update_of_ne (by decide : rDst ≠ rD), h1Dst],
      by rw [happ, Data.set_mem]; exact h1Held, by rw [happ, Data.set_mem]; exact h1Zero,
      fun a ha => by rw [Data.set_mem]; exact h1Frame a ha,
      fun r hrB hrC hrD _ => by
        simp only [Data.set_regs, Function.update_of_ne hrD, h1F r hrB hrC hrD]⟩

/-- Helper: prefix fetch of `(t, inTs[t])` in `writeMidInner_step`. -/
private theorem writeMidInner_pre {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p idx₀ e t : ℕ} {pref : List ℕ} {mem₀ : ℕ → ℕ}
    {hp : p < adj.length} {d : Data 20}
    (hI : MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p idx₀ pref mem₀ hp d)
    (he_eq : d.regs rInner = e) (ht_eq : d.mem (edgePtr + e) = t)
    (hfl_eq : d.mem (fr + t) = if t ∈ ts then 1 else 0)
    (hf_ea : Fits w (edgePtr + e)) (hf_fa : Fits w (fr + t)) :
    ∃ d₁, ExecWithin w ram[rC ← rEdge + rInner; rB ← *rC; rC ← rFr + rB; rD ← *rC]
        d d₁ 4 ∧ d₁.regs rB = t ∧ d₁.regs rD = (if t ∈ ts then 1 else 0) ∧ d₁.mem = d.mem ∧
      ∀ r, r ≠ rB → r ≠ rC → r ≠ rD → d₁.regs r = d.regs r := by
  refine WP.exists_execWithin ?_
  wram_exec [hI.base.rEdge_eq, hI.base.rFr_eq, he_eq, ht_eq, hfl_eq]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h1 h2 h3 => by wram_simp [h1, h2, h3]⟩

/-- Helper: rebuild `MidInnerInv` after incrementing `rInner` in `writeMidInner_step`. -/
private theorem writeMidInner_finish {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p idx₀ e : ℕ} {pref : List ℕ} {mem₀ : ℕ → ℕ}
    {hp : p < adj.length} {d d₂ : Data 20}
    (hI : MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p idx₀ pref mem₀ hp d)
    (he_eq : d.regs rInner = e) (hlt : e < Weighted.csrOffset adj (p + 1))
    (h2Dst : d₂.regs rDst = (fr + 2 * adj.length + 2) +
      (pref ++ midRowPrefEnc adj ts p hp (e - Weighted.csrOffset adj p + 1)).length)
    (h2Held : Block.HoldsList (fr + 2 * adj.length + 2)
      (pref ++ midRowPrefEnc adj ts p hp (e - Weighted.csrOffset adj p + 1)) d₂.mem)
    (h2Zero : ∀ a, fr + 2 * adj.length + 2 +
      (pref ++ midRowPrefEnc adj ts p hp (e - Weighted.csrOffset adj p + 1)).length ≤ a →
      d₂.mem a = 0)
    (h2Frame : ∀ a < fr + 2 * adj.length + 2, d₂.mem a = mem₀ a)
    (h2F : ∀ r, r ≠ rB → r ≠ rC → r ≠ rD → r ≠ rDst → d₂.regs r = d.regs r) :
    let z := d₂.set rInner (e + 1)
    MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p idx₀ pref mem₀ hp z ∧
      Weighted.csrOffset adj (p + 1) - z.regs rInner <
        Weighted.csrOffset adj (p + 1) - d.regs rInner := by
  intro z
  have hzf : ∀ r, r ≠ rB → r ≠ rC → r ≠ rD → r ≠ rDst → r ≠ rInner → z.regs r = d.regs r :=
    fun r h1' h2' h3' h4' h5' => by
      simp only [z, Data.set_regs, Function.update_of_ne h5', h2F r h1' h2' h3' h4']
  have hz_j : z.regs rInner - Weighted.csrOffset adj p = e - Weighted.csrOffset adj p + 1 := by
    simp only [z, Data.set_regs, Function.update_self]; have := hI.e_ge; omega
  exact ⟨⟨hI.base.of_regs (fun r hr => by
       have hne : r ≠ rB ∧ r ≠ rC ∧ r ≠ rD ∧ r ≠ rDst ∧ r ≠ rInner := by
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
       obtain ⟨hB, hC, hD, hDst, hIn⟩ := hne
       exact hzf r hB hC hD hDst hIn),
     (hzf rA (by decide) (by decide) (by decide) (by decide) (by decide)).trans hI.rA_eq,
     (hzf rLimb (by decide) (by decide) (by decide) (by decide) (by decide)).trans hI.rLimb_eq,
     (hzf rIdx (by decide) (by decide) (by decide) (by decide) (by decide)).trans hI.rIdx_eq,
     by simp only [z, Data.set_regs, Function.update_self]; have := hI.e_ge; omega,
     by simp only [z, Data.set_regs, Function.update_self]; omega,
     by rw [hz_j]
        simp only [z, Data.set_regs, Function.update_of_ne (by decide : rDst ≠ rInner), h2Dst],
     by rw [hz_j, show z.mem = d₂.mem from rfl]; exact h2Held,
     by rw [hz_j, show z.mem = d₂.mem from rfl]; exact h2Zero, h2Frame⟩,
    by simp only [z, Data.set_regs, Function.update_self]; omega⟩

/-- Helper: one iteration of the `writeMidInnerLoop` body. -/
private theorem writeMidInner_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p idx₀ : ℕ} {pref : List ℕ} {mem₀ : ℕ → ℕ}
    {hp : p < adj.length} {d : Data 20}
    (hcsr : Weighted.HoldsCSR mem₀ offPtr edgePtr adj)
    (hinTs : ∀ u < adj.length, mem₀ (fr + u) = if u ∈ ts then 1 else 0)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hedge_fr : edgePtr + edgeCount adj ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length +
      9 * ((adj.getD p []).filter (· ∈ ts)).length < 2 ^ w)
    (hI : MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p idx₀ pref mem₀ hp d)
    (hc : (Cond.lt rInner rLimb).Holds d) :
    ∃ z, ExecWithin w
        (.seq ram[rC ← rEdge + rInner; rB ← *rC; rC ← rFr + rB; rD ← *rC]
          (.seq (.branch (.eq rD rOne) writeUnitArcCode (.op (.copy rD rD)))
            (.op (.bin .add rInner rInner rOne)))) d z 16 ∧
      MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p idx₀ pref mem₀ hp z ∧
      Weighted.csrOffset adj (p + 1) - z.regs rInner <
        Weighted.csrOffset adj (p + 1) - d.regs rInner := by
  set e0 := Weighted.csrOffset adj p; set e1 := Weighted.csrOffset adj (p + 1)
  have he1 : e1 = e0 + adj[p].length := Weighted.csrOffset_succ hp
  have hgetD : adj.getD p [] = adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have he1_le : e1 ≤ edgeCount adj := Weighted.csrOffset_le_numEdges (by omega)
  have hlt : d.regs rInner < e1 := by simpa only [Cond.holds_lt, hI.rLimb_eq] using hc
  set e := d.regs rInner with he_eq; set j := e - e0
  have hj : j < adj[p].length := by have := hI.e_ge; omega
  set t := adj[p][j]
  have ht_eq : d.mem (edgePtr + e) = t := by
    rw [hI.frame_below (edgePtr + e) (by omega),
      show edgePtr + e = edgePtr + e0 + j by have := hI.e_ge; omega]
    exact hcsr.edge p hp j hj
  have ht_lt : t < adj.length := hadj_lt adj[p] (List.getElem_mem hp) t (List.getElem_mem hj)
  have hfl_eq : d.mem (fr + t) = if t ∈ ts then 1 else 0 := by
    rw [hI.frame_below (fr + t) (by omega)]; exact hinTs t ht_lt
  obtain ⟨d₁, h1, h1B, h1D, h1Mem, h1F⟩ := writeMidInner_pre (w := w) hI he_eq.symm ht_eq hfl_eq
    (fits_iff.mpr (by omega)) (fits_iff.mpr (by omega))
  have hsub_le : ((adj[p].take (j + 1)).filter (· ∈ ts)).length ≤
      ((adj.getD p []).filter (· ∈ ts)).length := by
    rw [hgetD]
    conv_rhs => rw [← List.take_append_drop (j + 1) adj[p], List.filter_append, List.length_append]
    omega
  obtain ⟨d₂, h2, h2Dst, h2Held, h2Zero, h2Frame, h2F⟩ :=
    writeMidInner_branch (w := w) (mem₀ := mem₀) hj rfl
    ((h1F rA (by decide) (by decide) (by decide)).trans hI.rA_eq) h1B h1D
    ((h1F rOne (by decide) (by decide) (by decide)).trans hI.base.rOne_eq)
    ((h1F rStop (by decide) (by decide) (by decide)).trans hI.base.rStop_eq)
    ((h1F rDst (by decide) (by decide) (by decide)).trans (by simpa only [← he_eq] using hI.dst_eq))
    (by rw [h1Mem]; simpa only [← he_eq] using hI.held)
    (by rw [h1Mem]; simpa only [← he_eq] using hI.zero_above)
    (fun a ha => by rw [h1Mem]; exact hI.frame_below a ha) h1F (by omega)
  have h2_in : d₂.regs rInner = e :=
    (h2F rInner (by decide) (by decide) (by decide) (by decide)).trans he_eq.symm
  have h2_one : d₂.regs rOne = 1 :=
    (h2F rOne (by decide) (by decide) (by decide) (by decide)).trans hI.base.rOne_eq
  let z := d₂.set rInner (e + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rInner rInner rOne)) d₂ z 1 := by
    have hfe : Fits w (e + 1) := fits_iff.mpr (by omega)
    simpa only [z, BinOp.eval, h2_in, h2_one] using
      ExecWithin.bin (w := w) (f := .add) (d := rInner) (i := rInner) (j := rOne) (x := d₂)
        (by simpa only [BinOp.eval, h2_in, h2_one] using hfe)
  obtain ⟨hinv, hdec⟩ := writeMidInner_finish hI he_eq.symm hlt h2Dst h2Held h2Zero h2Frame h2F
  exact ⟨z, (h1.seq (h2.seq h3)).mono (by omega), hinv, hdec⟩

/-- Inner loop specification for `writeMidInnerLoop`. -/
private theorem writeMidInnerLoop_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr p : ℕ} {pref : List ℕ} {x : Data 20}
    (hp : p < adj.length)
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hA : x.regs rA = p) (hInner : x.regs rInner = Weighted.csrOffset adj p)
    (hLimb : x.regs rLimb = Weighted.csrOffset adj (p + 1))
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hinTs : ∀ u < adj.length, x.mem (fr + u) = if u ∈ ts then 1 else 0)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hedge_fr : edgePtr + edgeCount adj ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length +
      9 * ((adj.getD p []).filter (· ∈ ts)).length < 2 ^ w) :
    ∃ y, ExecWithin w writeMidInnerLoop x y (18 * (adj.getD p []).length + 2) ∧
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rIdx = x.regs rIdx ∧
      y.regs rDst = (fr + 2 * adj.length + 2) +
        (pref ++ ((adj.getD p []).filter (· ∈ ts)).flatMap
          fun t => [p, t, 0, 0, 0, 1, 1, 0, 0]).length ∧
      Block.HoldsList (fr + 2 * adj.length + 2)
        (pref ++ ((adj.getD p []).filter (· ∈ ts)).flatMap
          fun t => [p, t, 0, 0, 0, 1, 1, 0, 0]) y.mem ∧
      (∀ a, fr + 2 * adj.length + 2 +
        (pref ++ ((adj.getD p []).filter (· ∈ ts)).flatMap
          fun t => [p, t, 0, 0, 0, 1, 1, 0, 0]).length ≤ a → y.mem a = 0) ∧
      (∀ a < fr + 2 * adj.length + 2, y.mem a = x.mem a) := by
  set e0 := Weighted.csrOffset adj p; set e1 := Weighted.csrOffset adj (p + 1)
  have he1 : e1 = e0 + adj[p].length := Weighted.csrOffset_succ hp
  have hgetD : adj.getD p [] = adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hinit :
      MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p (x.regs rIdx) pref x.mem hp x :=
    ⟨hb, hA, hLimb, rfl, by omega, by omega,
     by rw [hInner, Nat.sub_self]; simpa only [midRowPrefEnc, List.take_zero, List.filter_nil,
          List.flatMap_nil, List.append_nil] using hDst,
     by rw [hInner, Nat.sub_self]; simpa only [midRowPrefEnc, List.take_zero, List.filter_nil,
          List.flatMap_nil, List.append_nil] using hheld,
     by rw [hInner, Nat.sub_self]; simpa only [midRowPrefEnc, List.take_zero, List.filter_nil,
          List.flatMap_nil, List.append_nil] using hzero, fun _ _ => rfl⟩
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 16)
    (MidInnerInv adj ps ts offPtr edgePtr psPtr tsPtr fr p (x.regs rIdx) pref x.mem hp)
    (fun d => e1 - d.regs rInner)
    (fun _ hI hc => writeMidInner_step hcsr hinTs hadj_lt hedge_fr hfit_end hI hc) hinit
  have hge : e1 ≤ y.regs rInner := by simpa only [Cond.holds_lt, hyi.rLimb_eq, not_lt] using hnc
  have hdiff : y.regs rInner - e0 = adj[p].length := by have := hyi.e_le; omega
  have hyDst := hyi.dst_eq; have hyHeld := hyi.held; have hyZero := hyi.zero_above
  rw [hdiff] at hyDst hyHeld hyZero
  have hrow : midRowPrefEnc adj ts p hp adj[p].length =
      ((adj.getD p []).filter (· ∈ ts)).flatMap fun t => [p, t, 0, 0, 0, 1, 1, 0, 0] := by
    simp only [midRowPrefEnc, List.take_length, hgetD]
  rw [hrow] at hyDst hyHeld hyZero
  exact ⟨y, hy.mono (by rw [hInner, hgetD]; omega), hyi.base, hyi.rIdx_eq, hyDst, hyHeld, hyZero,
    hyi.frame_below⟩

/-- Helper: executes `writeMidOuterPre` to load vertex `ps[i]` and its CSR slice `[e0, e1)`. -/
private theorem writeMidOuterPre_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr i : ℕ} {d : Data 20}
    (hi : i < ps.length) (hp_lt : ps[i] < adj.length)
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d) (hIdx : d.regs rIdx = i)
    (hcsr : Weighted.HoldsCSR d.mem offPtr edgePtr adj) (hps_mem : Block.HoldsList psPtr ps d.mem)
    (hoff_fr : offPtr + adj.length + 1 ≤ fr) (hps_fr : psPtr + ps.length ≤ fr)
    (hfit : fr < 2 ^ w) :
    ∃ d₁, ExecWithin w writeMidOuterPre d d₁ 6 ∧
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d₁ ∧
      d₁.regs rA = ps[i] ∧ d₁.regs rInner = Weighted.csrOffset adj ps[i] ∧
      d₁.regs rLimb = Weighted.csrOffset adj (ps[i] + 1) ∧ d₁.mem = d.mem ∧
      ∀ r, r ≠ rA → r ≠ rC → r ≠ rInner → r ≠ rLimb → d₁.regs r = d.regs r := by
  have hps_v : d.mem (psPtr + i) = ps[i] := hps_mem.get i hi
  have hoff0 : d.mem (offPtr + ps[i]) = Weighted.csrOffset adj ps[i] := hcsr.off ps[i] (by omega)
  have hoff1 : d.mem (offPtr + ps[i] + 1) = Weighted.csrOffset adj (ps[i] + 1) := by
    rw [show offPtr + ps[i] + 1 = offPtr + (ps[i] + 1) by omega]; exact hcsr.off _ (by omega)
  have hf_pa : Fits w (psPtr + i) := fits_iff.mpr (by omega)
  have hf_o0 : Fits w (offPtr + ps[i]) := fits_iff.mpr (by omega)
  have hf_o1 : Fits w (offPtr + ps[i] + 1) := fits_iff.mpr (by omega)
  unfold writeMidOuterPre
  wram_exec [hb.rPsPtr_eq, hb.rOff_eq, hb.rOne_eq, hIdx, hps_v, hoff0, hoff1]
  exact ⟨hb.of_regs (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp),
    by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun r h1 h2 h3 h4 => by wram_simp [h1, h2, h3, h4]⟩

/-- Helper: one outer iteration of `writeMidOuter_spec`. -/
private theorem writeMidOuter_step {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr i : ℕ} {pref : List ℕ} {d : Data 20} (hi : i < ps.length)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hoff_fr : offPtr + adj.length + 1 ≤ fr) (hedge_fr : edgePtr + edgeCount adj ≤ fr)
    (hps_fr : psPtr + ps.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * midEdgeCount adj ps ts < 2 ^ w)
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d) (hIdx : d.regs rIdx = i)
    (hDst : d.regs rDst = (fr + 2 * adj.length + 2) + (pref ++ midEnc adj (ps.take i) ts).length)
    (hHeld : Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ midEnc adj (ps.take i) ts) d.mem)
    (hZero : ∀ a, fr + 2 * adj.length + 2 + (pref ++ midEnc adj (ps.take i) ts).length ≤ a →
      d.mem a = 0)
    (hcsr : Weighted.HoldsCSR d.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps d.mem)
    (hinTs : ∀ u < adj.length, d.mem (fr + u) = if u ∈ ts then 1 else 0) :
    ∃ d₃, ExecWithin w
        (.seq writeMidOuterPre (.seq writeMidInnerLoop (.op (.bin .add rIdx rIdx rOne))))
        d d₃ (18 * (adj.getD ps[i] []).length + 9) ∧
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d₃ ∧
      d₃.regs rIdx = i + 1 ∧
      d₃.regs rDst = (fr + 2 * adj.length + 2) +
        (pref ++ midEnc adj (ps.take (i + 1)) ts).length ∧
      Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ midEnc adj (ps.take (i + 1)) ts) d₃.mem ∧
      (∀ a, fr + 2 * adj.length + 2 + (pref ++ midEnc adj (ps.take (i + 1)) ts).length ≤ a →
        d₃.mem a = 0) ∧
      (∀ a < fr + 2 * adj.length + 2, d₃.mem a = d.mem a) := by
  have hp_lt : ps[i] < adj.length := hps_lt ps[i] (List.getElem_mem hi)
  obtain ⟨d₁, h1, h1b, h1A, h1In, h1Li, h1Mem, h1F⟩ :=
    writeMidOuterPre_spec (w := w) hi hp_lt hb hIdx hcsr hps_mem hoff_fr hps_fr (by omega)
  have hmid_le : midEdgeCount adj (ps.take (i + 1)) ts ≤ midEdgeCount adj ps ts := by
    unfold midEdgeCount
    conv_rhs => rw [← List.take_append_drop (i + 1) ps, List.map_append, List.sum_append]
    omega
  have hmid_succ : midEdgeCount adj (ps.take (i + 1)) ts =
      midEdgeCount adj (ps.take i) ts + ((adj.getD ps[i] []).filter (· ∈ ts)).length := by
    unfold midEdgeCount
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hlen_m : (pref ++ midEnc adj (ps.take i) ts).length =
      pref.length + 9 * midEdgeCount adj (ps.take i) ts := by
    rw [List.length_append, length_midEnc]
  obtain ⟨d₂, h2, h2b, h2Idx, h2Dst, h2Held, h2Zero, h2Frame⟩ :=
    writeMidInnerLoop_spec (w := w) hp_lt h1b h1A h1In h1Li
      ((h1F rDst (by decide) (by decide) (by decide) (by decide)).trans hDst)
      (h1Mem ▸ hHeld) (h1Mem ▸ hZero) (h1Mem ▸ hcsr) (h1Mem ▸ hinTs) hadj_lt hedge_fr
      (by rw [hlen_m]; omega)
  have h2_idx : d₂.regs rIdx = i :=
    h2Idx.trans ((h1F rIdx (by decide) (by decide) (by decide) (by decide)).trans hIdx)
  let d₃ := d₂.set rIdx (i + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add rIdx rIdx rOne)) d₂ d₃ 1 := by
    have hfi : Fits w (i + 1) := fits_iff.mpr (by omega)
    simpa only [d₃, BinOp.eval, h2_idx, h2b.rOne_eq] using
      ExecWithin.bin (w := w) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := d₂)
        (by simpa only [BinOp.eval, h2_idx, h2b.rOne_eq] using hfi)
  have happ : pref ++ midEnc adj (ps.take (i + 1)) ts =
      (pref ++ midEnc adj (ps.take i) ts) ++
        ((adj.getD ps[i] []).filter (· ∈ ts)).flatMap
          fun t => [ps[i], t, 0, 0, 0, 1, 1, 0, 0] := by
    rw [midEnc_take_succ adj ps ts hi, List.append_assoc]
  exact ⟨d₃, (h1.seq (h2.seq h3)).mono (by omega), h2b.set_rIdx,
    by simp only [d₃, Data.set_regs, Function.update_self],
    by simp only [d₃, Data.set_regs, Function.update_of_ne (by decide : rDst ≠ rIdx), happ]
       exact h2Dst,
    by rw [happ, show d₃.mem = d₂.mem from rfl]; exact h2Held,
    by rw [happ, show d₃.mem = d₂.mem from rfl]; exact h2Zero,
    fun a ha => (h2Frame a ha).trans (h1Mem ▸ rfl)⟩

/-- Outer loop for `writeMidArcsCode` by induction on `k = ps.length - i`. -/
private theorem writeMidOuter_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hoff_fr : offPtr + adj.length + 1 ≤ fr)
    (hedge_fr : edgePtr + edgeCount adj ≤ fr)
    (hps_fr : psPtr + ps.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * midEdgeCount adj ps ts < 2 ^ w) :
    ∀ k i (d : Data 20), i + k = ps.length →
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr d →
      d.regs rIdx = i →
      d.regs rDst = (fr + 2 * adj.length + 2) + (pref ++ midEnc adj (ps.take i) ts).length →
      Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ midEnc adj (ps.take i) ts) d.mem →
      (∀ a, fr + 2 * adj.length + 2 + (pref ++ midEnc adj (ps.take i) ts).length ≤ a →
        d.mem a = 0) →
      Weighted.HoldsCSR d.mem offPtr edgePtr adj →
      Block.HoldsList psPtr ps d.mem →
      (∀ u < adj.length, d.mem (fr + u) = if u ∈ ts then 1 else 0) →
      ∃ y, ExecWithin w
          (.loop (.lt rIdx rPsLen)
            (.seq writeMidOuterPre (.seq writeMidInnerLoop (.op (.bin .add rIdx rIdx rOne)))))
          d y (11 * k + 18 * (psDegSum adj ps - psDegSum adj (ps.take i)) + 2) ∧
        WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
        y.regs rDst = (fr + 2 * adj.length + 2) + (pref ++ midEnc adj ps ts).length ∧
        Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ midEnc adj ps ts) y.mem ∧
        (∀ a, fr + 2 * adj.length + 2 + (pref ++ midEnc adj ps ts).length ≤ a → y.mem a = 0) ∧
        (∀ a < fr + 2 * adj.length + 2, y.mem a = d.mem a) := by
  intro k
  induction k with
  | zero =>
    intro i d hik hb hIdx hDst hHeld hZero _ _ _
    have hi : i = ps.length := by omega
    subst hi
    have hnc : ¬ (Cond.lt rIdx rPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hb.rPsLen_eq]; omega
    rw [List.take_length] at hDst hHeld hZero
    exact ⟨d, (ExecWithin.loop_exit hnc).mono (by omega), hb, hDst, hHeld, hZero, fun _ _ => rfl⟩
  | succ k ih =>
    intro i d hik hb hIdx hDst hHeld hZero hcsr hps_mem hinTs
    have hi : i < ps.length := by omega
    have hc : (Cond.lt rIdx rPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hb.rPsLen_eq]; exact hi
    have hdeg_succ : psDegSum adj (ps.take (i + 1)) =
        psDegSum adj (ps.take i) + (adj.getD ps[i] []).length := by
      unfold psDegSum
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have hdeg_le : psDegSum adj (ps.take (i + 1)) ≤ psDegSum adj ps := by
      unfold psDegSum
      conv_rhs => rw [← List.take_append_drop (i + 1) ps, List.map_append, List.sum_append]
      omega
    obtain ⟨d₃, h123, h3b, h3Idx, h3Dst, h3Held, h3Zero, h3_fr⟩ :=
      writeMidOuter_step hi hps_lt hadj_lt hoff_fr hedge_fr hps_fr hfit_end
        hb hIdx hDst hHeld hZero hcsr hps_mem hinTs
    obtain ⟨y, hy, hyb, hyDst, hyHeld, hyZero, hyFrame⟩ :=
      ih (i + 1) d₃ (by omega) h3b h3Idx h3Dst h3Held h3Zero
        (hcsr.frame (fun u hu => h3_fr _ (by omega))
          (fun p hp => h3_fr _ (by rw [numEdges_eq_edgeCount] at hp; omega)))
        (hps_mem.frame fun p _ hp => h3_fr p (by omega))
        (fun u hu => (h3_fr _ (by omega)).trans (hinTs u hu))
    exact ⟨y, (ExecWithin.loop_iter hc h123 hy).mono (by omega), hyb, hyDst, hyHeld,
      hyZero, fun a ha => (hyFrame a ha).trans (h3_fr a ha)⟩

/-- Specification of `writeMidArcsCode`: emits all middle-layer `(p, t)` arcs from `ps` into `ts`
in CSR order. -/
private theorem writeMidArcsCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {pref : List ℕ} {x : Data 20}
    (hb : WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hDst : x.regs rDst = (fr + 2 * adj.length + 2) + pref.length)
    (hheld : Block.HoldsList (fr + 2 * adj.length + 2) pref x.mem)
    (hzero : ∀ a, fr + 2 * adj.length + 2 + pref.length ≤ a → x.mem a = 0)
    (hcsr : Weighted.HoldsCSR x.mem offPtr edgePtr adj)
    (hps_mem : Block.HoldsList psPtr ps x.mem)
    (hinTs : ∀ u < adj.length, x.mem (fr + u) = if u ∈ ts then 1 else 0)
    (hps_lt : ∀ p ∈ ps, p < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hoff_fr : offPtr + adj.length + 1 ≤ fr)
    (hedge_fr : edgePtr + edgeCount adj ≤ fr)
    (hps_fr : psPtr + ps.length ≤ fr)
    (hfit_end : fr + 2 * adj.length + 2 + pref.length + 9 * midEdgeCount adj ps ts < 2 ^ w) :
    ∃ y, ExecWithin w writeMidArcsCode x y (11 * ps.length + 18 * psDegSum adj ps + 3) ∧
      WriteBase adj ps ts offPtr edgePtr psPtr tsPtr fr y ∧
      y.regs rDst = (fr + 2 * adj.length + 2) + (pref ++ midEnc adj ps ts).length ∧
      Block.HoldsList (fr + 2 * adj.length + 2) (pref ++ midEnc adj ps ts) y.mem ∧
      (∀ a, fr + 2 * adj.length + 2 + (pref ++ midEnc adj ps ts).length ≤ a → y.mem a = 0) ∧
      (∀ a < fr + 2 * adj.length + 2, y.mem a = x.mem a) := by
  let x₀ := x.set rIdx 0
  have h0 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) x x₀ 1 :=
    ExecWithin.const (fits_iff.mpr (by omega))
  obtain ⟨y, hy, hyb, hyDst, hyHeld, hyZero, hyFrame⟩ :=
    writeMidOuter_spec hps_lt hadj_lt hoff_fr hedge_fr hps_fr hfit_end ps.length 0 x₀ (zero_add _)
      hb.set_rIdx (by simp only [x₀, Data.set_regs, Function.update_self])
      (by simp only [x₀, Data.set_regs, Function.update_of_ne (by decide : rDst ≠ rIdx),
            List.take_zero, midEnc_nil, List.append_nil, hDst])
      (by rw [show x₀.mem = x.mem from rfl]
          simpa only [List.take_zero, midEnc_nil, List.append_nil] using hheld)
      (by rw [show x₀.mem = x.mem from rfl]
          simpa only [List.take_zero, midEnc_nil, List.append_nil] using hzero)
      hcsr hps_mem hinTs
  have hdeg0 : psDegSum adj (ps.take 0) = 0 := rfl
  rw [hdeg0, Nat.sub_zero] at hy
  exact ⟨y, (h0.seq hy).mono (by omega), hyb, hyDst, hyHeld, hyZero, hyFrame⟩


/-! ## Main specifications: `writeMatchingNetworkCSRCode` and `writeMatchingNetworkCode` -/

/-- Helper: converts the completed header + arcs + zero-tail invariant into the final encoded
instance fields of `MatchNetPost`. -/
private theorem holdsEncodedInstance_of_arcs {adj : List (List ℕ)} {ps ts : List ℕ} {b : ℕ}
    {mem : ℕ → ℕ}
    (hHeld : Block.HoldsList b
      ([(matchingFlowInstance adj ps ts).encode.length, (matchingFlowInstance adj ps ts).limbWidth,
        adj.length + 2, (matchingFlowInstance adj ps ts).m] ++
        srcEnc adj.length ps ++ midEnc adj ps ts ++ sinkEnc adj.length ts ++
        retEnc adj.length ts.length) mem)
    (hZero : ∀ a, b +
      ([(matchingFlowInstance adj ps ts).encode.length, (matchingFlowInstance adj ps ts).limbWidth,
        adj.length + 2, (matchingFlowInstance adj ps ts).m] ++
        srcEnc adj.length ps ++ midEnc adj ps ts ++ sinkEnc adj.length ts ++
        retEnc adj.length ts.length).length ≤ a → mem a = 0) :
    let I := matchingFlowInstance adj ps ts
    mem b = I.encode.length ∧ Block.HoldsList (b + 1) I.encode mem ∧
      ∀ a, b + 1 + I.encode.length ≤ a → mem a = 0 := by
  intro I
  have hfull_held : Block.HoldsList b (I.encode.length :: I.encode) mem := by
    rw [matching_len_encode_eq adj ps ts]
    exact Block.holdsList_append_iff.mpr ⟨hHeld, holdsList_replicate_zero fun a ha _ => hZero a ha⟩
  have hfull_len : (I.encode.length :: I.encode).length = 1 + I.encode.length := by
    simp only [List.length_cons]; omega
  refine ⟨by
      have := hfull_held.get 0 (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using this,
    fun ⟨j, hj⟩ => by
      have hj' : j < I.encode.length := hj
      have h := hfull_held.get (j + 1) (by simp only [List.length_cons]; omega)
      rwa [show b + (j + 1) = b + 1 + j by omega, List.getElem_cons_succ] at h,
    fun a ha => hZero a (by
      have h := congrArg List.length (matching_len_encode_eq adj ps ts)
      dsimp only [I] at hfull_len ha
      rw [hfull_len, List.length_append, List.length_replicate] at h; omega)⟩

/-- Specification of `writeMatchingNetworkCSRCode`: writes `len :: I.encode` for
`I = matchingFlowInstance adj ps ts` at `b = fr + 2 * n + 2` in
`21 * n + 52 * |ps| + 44 * psDegSum adj ps + 46 * |ts| + 185` instructions. -/
theorem writeMatchingNetworkCSRCode_spec {w : ℕ} {adj : List (List ℕ)} {ps ts : List ℕ}
    {offPtr edgePtr psPtr tsPtr fr : ℕ} {x : Data 20}
    (hin : MatchNetInput w adj ps ts offPtr edgePtr psPtr tsPtr fr x)
    (hfit_end : fr + 2 * adj.length + 3 + (matchingFlowInstance adj ps ts).encode.length < 2 ^ w) :
    ∃ y, ExecWithin w writeMatchingNetworkCSRCode x y
        (21 * adj.length + 52 * ps.length + 44 * psDegSum adj ps + 46 * ts.length + 185) ∧
      MatchNetPost adj ps ts offPtr edgePtr psPtr tsPtr fr x.mem y := by
  set I := matchingFlowInstance adj ps ts; set b := fr + 2 * adj.length + 2
  obtain ⟨hoff_fr, hedge_fr, hps_fr, hts_fr⟩ := hin.below_fr
  have hel : I.encode.length = 2 * adj.length +
      9 * (ps.length + midEdgeCount adj ps ts + ts.length) +
      (if ts.length = 0 then 16 else 17) := matchingFlowInstance_encode_length adj ps ts
  obtain ⟨y₁, h1, hp₁⟩ := computeMatchingBitsCode_spec hin
  obtain ⟨y₂, h2, ⟨hb₂, hDst₂, hHeld₂, hZero₂, hFr₂⟩⟩ := writeMatchHeaderCode_spec hp₁ hfit_end
  have h2_below : ∀ a < fr, y₂.mem a = x.mem a := fun a ha =>
    (hFr₂ a (by omega)).trans (hp₁.frame_below a ha)
  have h2_inTs : ∀ u < adj.length, y₂.mem (fr + u) = if u ∈ ts then 1 else 0 := fun u hu =>
    (hFr₂ (fr + u) (by omega)).trans (hp₁.in_ts u hu)
  have h2_ps : Block.HoldsList psPtr ps y₂.mem :=
    hin.holds_ps.frame fun p _ hp => h2_below p (by omega)
  have h2_csr : Weighted.HoldsCSR y₂.mem offPtr edgePtr adj :=
    hin.csr.frame (fun u hu => h2_below _ (by omega))
      (fun p hp => h2_below _ (by rw [numEdges_eq_edgeCount] at hp; omega))
  obtain ⟨y₃, h3, ⟨hb₃, hDst₃, hHeld₃, hZero₃, hFr₃⟩⟩ := writeSrcArcsCode_spec (w := w)
    (pref := [I.encode.length, I.limbWidth, adj.length + 2, I.m]) hb₂ hDst₂ hHeld₂ hZero₂ h2_ps
    hps_fr (by simp only [List.length_cons, List.length_nil]; split_ifs at hel <;> omega)
  have h3_below : ∀ a < fr, y₃.mem a = x.mem a := fun a ha =>
    (hFr₃ a (by omega)).trans (h2_below a ha)
  obtain ⟨y₄, h4, hb₄, hDst₄, hHeld₄, hZero₄, hFr₄⟩ := writeMidArcsCode_spec (w := w) hb₃ hDst₃
    hHeld₃ hZero₃ (h2_csr.frame (fun u hu => hFr₃ _ (by omega))
      (fun p hp => hFr₃ _ (by rw [numEdges_eq_edgeCount] at hp; omega)))
    (h2_ps.frame fun p _ hp => hFr₃ p (by omega))
    (fun u hu => (hFr₃ _ (by omega)).trans (h2_inTs u hu)) hin.ps_lt hin.adj_lt hoff_fr hedge_fr
    hps_fr (by simp only [List.length_append, List.length_cons, List.length_nil, length_srcEnc]
               split_ifs at hel <;> omega)
  have h4_below : ∀ a < fr, y₄.mem a = x.mem a := fun a ha =>
    (hFr₄ a (by omega)).trans (h3_below a ha)
  obtain ⟨y₅, h5, ⟨hb₅, hDst₅, hHeld₅, hZero₅, hFr₅⟩⟩ := writeSinkArcsCode_spec (w := w) hb₄ hDst₄
    hHeld₄ hZero₄ (hin.holds_ts.frame fun p _ hp => h4_below p (by omega)) hts_fr (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_srcEnc,
        length_midEnc]; split_ifs at hel <;> omega)
  obtain ⟨y₆, h6, ⟨hb₆, hHeld₆, hZero₆, hFr₆⟩⟩ := writeReturnArcCode_spec (w := w) hb₅ hDst₅ hHeld₅
    hZero₅ (by simp only [List.length_append, List.length_cons, List.length_nil, length_srcEnc,
      length_midEnc, length_sinkEnc]; split_ifs at hel <;> omega)
  have h6_below : ∀ a < b, y₆.mem a = y₂.mem a := fun a ha =>
    (hFr₆ a ha).trans ((hFr₅ a ha).trans ((hFr₄ a ha).trans (hFr₃ a ha)))
  obtain ⟨h6_len_eq, h6_words, h6_zero_tail⟩ := holdsEncodedInstance_of_arcs hHeld₆ hZero₆
  exact ⟨y₆, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).mono (by omega),
    ⟨⟨hb₆.rN_eq, hb₆.rOff_eq, hb₆.rEdge_eq, hb₆.rPsPtr_eq, hb₆.rPsLen_eq,
      hb₆.rTsPtr_eq, hb₆.rTsLen_eq, hb₆.rFr_eq⟩, hb₆.rBase_eq,
     fun u hu => (h6_below _ (by omega)).trans (h2_inTs u hu),
     h6_len_eq, h6_words, h6_zero_tail,
     fun a ha => (h6_below a (by omega)).trans (h2_below a ha)⟩⟩

/-- Helper: executes `unpackGraphCode` (`Fin 21`) to load `n`, `offPtr`, `edgePtr` from a
`HoldsGraph` block at `rGraphG`. -/
private theorem unpackGraph_exec {w g psPtr tsPtr fr : ℕ} {adj : List (List ℕ)}
    {ts' ps ts : List ℕ} {x : Data 21} (hG : x.regs rGraphG = g)
    (hPs : x.regs rPsPtr.castSucc = psPtr ∧ x.regs rPsLen.castSucc = ps.length)
    (hTs : x.regs rTsPtr.castSucc = tsPtr ∧ x.regs rTsLen.castSucc = ts.length)
    (hFr : x.regs rFr.castSucc = fr) (hgraph : HoldsGraph x.mem g adj ts')
    (hg_fr : g + graphSize adj.length ts'.length (edgeCount adj) ≤ fr) (hfit : fr < 2 ^ w) :
    ∃ x₁, ExecWithin w unpackGraphCode x x₁ 10 ∧ x₁.regs rGraphG = g ∧
      x₁.regs rN.castSucc = adj.length ∧
      x₁.regs rOff.castSucc = offAddr g adj.length ts'.length ∧
      x₁.regs rEdge.castSucc = tgtAddr g adj.length ts'.length ∧
      x₁.regs rPsPtr.castSucc = psPtr ∧ x₁.regs rPsLen.castSucc = ps.length ∧
      x₁.regs rTsPtr.castSucc = tsPtr ∧ x₁.regs rTsLen.castSucc = ts.length ∧
      x₁.regs rFr.castSucc = fr ∧ x₁.mem = x.mem := by
  have hg_sz : graphSize adj.length ts'.length (edgeCount adj) =
      4 + ts'.length + 2 * adj.length + edgeCount adj := rfl
  have hm0 : x.mem g = adj.length := hgraph.header_n
  have hm1 : x.mem (g + 1) = ts'.length := hgraph.header_k
  have hf : ∀ v, v ≤ fr → Fits w v := fun v hv => fits_iff.mpr (by omega)
  have hf1 : Fits w 1 := hf 1 (by omega); have hf3 : Fits w 3 := hf 3 (by omega)
  have hfg1 : Fits w (g + 1) := hf _ (by omega); have hfg3 : Fits w (g + 3) := hf _ (by omega)
  have hfgk : Fits w (g + 3 + ts'.length) := hf _ (by omega)
  have hfgo : Fits w (g + 3 + ts'.length + adj.length) := hf _ (by omega)
  have hfge0 : Fits w (g + 3 + ts'.length + adj.length + adj.length) := hf _ (by omega)
  have hfge1 : Fits w (g + 3 + ts'.length + adj.length + adj.length + 1) := hf _ (by omega)
  unfold unpackGraphCode
  wram_exec [hG, hPs.left, hPs.right, hTs.left, hTs.right, hFr, hm0, hm1]
  exact ⟨by wram_simp; exact hG, by wram_simp, by wram_simp [offAddr],
    by wram_simp [tgtAddr]; omega, by wram_simp; exact hPs.left, by wram_simp; exact hPs.right,
    by wram_simp; exact hTs.left, by wram_simp; exact hTs.right, by wram_simp; exact hFr,
    by wram_simp⟩

/-- Specification of `writeMatchingNetworkCode` (`Fin 21`): from a graph held as `HoldsGraph` at
`rGraphG` and word arrays `ps`, `ts` below `fr`, writes `len :: I.encode` for
`I = matchingFlowInstance adj ps ts` at `b = fr + 2 * n + 2` in
`21 * n + 52 * |ps| + 44 * psDegSum adj ps + 46 * |ts| + 195` instructions. -/
theorem writeMatchingNetworkCode_spec {w g psPtr tsPtr fr : ℕ}
    {adj : List (List ℕ)} {ts' ps ts : List ℕ} {x : Data 21}
    (hG : x.regs rGraphG = g)
    (hPs : x.regs rPsPtr.castSucc = psPtr ∧ x.regs rPsLen.castSucc = ps.length)
    (hTs : x.regs rTsPtr.castSucc = tsPtr ∧ x.regs rTsLen.castSucc = ts.length)
    (hFr : x.regs rFr.castSucc = fr)
    (hgraph : HoldsGraph x.mem g adj ts')
    (hps_mem : Block.HoldsList psPtr ps x.mem) (hts_mem : Block.HoldsList tsPtr ts x.mem)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hbelow : g + graphSize adj.length ts'.length (edgeCount adj) ≤ fr ∧
      psPtr + ps.length ≤ fr ∧ tsPtr + ts.length ≤ fr)
    (hzero : ∀ a, fr ≤ a → x.mem a = 0)
    (hfit_end : fr + 2 * adj.length + 3 + (matchingFlowInstance adj ps ts).encode.length < 2 ^ w)
    (hfit_bits : (matchingFlowInstance adj ps ts).bitLength < 2 ^ w) :
    ∃ y, ExecWithin w writeMatchingNetworkCode x y
        (21 * adj.length + 52 * ps.length + 44 * psDegSum adj ps + 46 * ts.length + 195) ∧
      y.regs rGraphG = g ∧
      MatchNetPost adj ps ts (offAddr g adj.length ts'.length) (tgtAddr g adj.length ts'.length)
        psPtr tsPtr fr x.mem (y.comap Fin.castSucc) := by
  obtain ⟨hg_b, hps_b, hts_b⟩ := hbelow
  have hg_sz : graphSize adj.length ts'.length (edgeCount adj) =
      4 + ts'.length + 2 * adj.length + edgeCount adj := rfl
  obtain ⟨x₁, hx1, hx1G, hx1N, hx1Off, hx1Edge, hx1PsP, hx1PsL, hx1TsP, hx1TsL, hx1Fr, hx1M⟩ :=
    unpackGraph_exec (w := w) hG hPs hTs hFr hgraph hg_b (by omega)
  have hin : MatchNetInput w adj ps ts (offAddr g adj.length ts'.length)
      (tgtAddr g adj.length ts'.length) psPtr tsPtr fr (x₁.comap Fin.castSucc) :=
    { regs := ⟨hx1N, hx1Off, hx1Edge, hx1PsP, hx1PsL, hx1TsP, hx1TsL, hx1Fr⟩
      csr := hx1M ▸ holdsCSR_of_holdsGraph hgraph
      holds_ps := hx1M ▸ hps_mem, holds_ts := hx1M ▸ hts_mem
      ps_lt := hps_lt, ts_lt := hts_lt, adj_lt := hadj_lt
      below_fr := ⟨by unfold offAddr; omega, by unfold tgtAddr; omega, hps_b, hts_b⟩
      zero_above := hx1M ▸ hzero, fits_fr := by omega, fits_bits := hfit_bits }
  obtain ⟨y₀, hy₀, hpost₀⟩ := writeMatchingNetworkCSRCode_spec hin hfit_end
  obtain ⟨y, hy, hpost, hframe⟩ :=
    ExecWithin.rename_post (Fin.castSucc_injective 20) ⟨y₀, hy₀, hpost₀⟩
  have hyG : y.regs rGraphG = g := by
    rw [hframe rGraphG (fun j hj => by
      have := congrArg Fin.val hj; simp only [Fin.val_castSucc] at this; omega)]
    exact hx1G
  exact ⟨y, (hx1.seq hy).mono (by omega), hyG, by simpa only [Data.comap_mem, hx1M] using hpost⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
