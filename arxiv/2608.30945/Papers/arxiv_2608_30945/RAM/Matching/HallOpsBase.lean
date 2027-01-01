/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.HallSetMath

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Low-level array and predecessor-marking routines for `hallDeficientSetWith`

Provides the array-copy, candidate-erasure, nonterminal-extraction, and predecessor-marking
word-RAM subroutines used by `RAM/Matching/HallOps.lean` and `RAM/Matching/HallLoop.lean`:

* `copyArrayCode : Code .standard 8`: copies `len` words from `src` to a disjoint buffer `dst` in
  `7 * len + 4` instructions.
* `buildCandCode : Code .standard 9`: writes `D.eraseIdx skip` from `curPtr` into a disjoint
  buffer `candPtr` in `10 * D.length + 5` instructions.
* `extractPsCode` and `markPredCode` (`Code .standard 20`): Phases A and B of `hallInitCode`,
  extracting `S.nonterminals` and marking every vertex with a pre-terminal in-neighbour.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM Papers.arxiv_2608_30945.RAM.Weighted

/-! ## `copyArrayCode` (`Fin 8`) -/

namespace CopyArrReg
/-- Source array base address. -/ abbrev caSrc : Fin 8 := 0
/-- Destination array base address. -/ abbrev caDst : Fin 8 := 1
/-- Number of words to copy. -/ abbrev caLen : Fin 8 := 2
/-- Constant `1`. -/ abbrev caOne : Fin 8 := 3
/-- Loop index. -/ abbrev caIdx : Fin 8 := 4
/-- Scratch register A. -/ abbrev caA : Fin 8 := 5
/-- Scratch register B. -/ abbrev caB : Fin 8 := 6
/-- Scratch register C. -/ abbrev caC : Fin 8 := 7
end CopyArrReg

open CopyArrReg

/-- Copy `caLen` words from `caSrc` to `caDst`. -/
@[expose] def copyArrayCode : Code .standard 8 :=
  .seq ram[caOne ← #1; caIdx ← #0]
    (.loop (.lt caIdx caLen)
      ram[
        caA ← caSrc + caIdx;
        caC ← *caA;
        caB ← caDst + caIdx;
        *caB ← caC;
        caIdx ← caIdx + caOne
      ])

/-- `copyArrayCode` contains no `rand` instruction. -/
theorem isRandFree_copyArrayCode : copyArrayCode.IsRandFree := by decide +kernel

/-- Loop invariant for `copyArrayCode`. -/
private structure CopyArrInv (src dst : ℕ) (L : List ℕ) (mem₀ : ℕ → ℕ) (d : Data 8) : Prop where
  src_eq : d.regs caSrc = src
  dst_eq : d.regs caDst = dst
  len_eq : d.regs caLen = L.length
  one_eq : d.regs caOne = 1
  idx_le : d.regs caIdx ≤ L.length
  held : Block.HoldsList dst (L.take (d.regs caIdx)) d.mem
  frame : ∀ a, a < dst ∨ dst + L.length ≤ a → d.mem a = mem₀ a

/-- Helper: one iteration of `copyArrayCode`. -/
private theorem copyArray_step {w src dst : ℕ} {L : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 8}
    (hL : Block.HoldsList src L mem₀) (hdisj : src + L.length ≤ dst ∨ dst + L.length ≤ src)
    (hfit : max (src + L.length) (dst + L.length) + 1 < 2 ^ w)
    (hi : CopyArrInv src dst L mem₀ d) (hc : (Cond.lt caIdx caLen).Holds d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          caA ← caSrc + caIdx; caC ← *caA; caB ← caDst + caIdx;
          *caB ← caC; caIdx ← caIdx + caOne
        ] d z 5 ∧
      CopyArrInv src dst L mem₀ z ∧ L.length - z.regs caIdx < L.length - d.regs caIdx := by
  have hlt : d.regs caIdx < L.length := by simpa only [Cond.holds_lt, hi.len_eq] using hc
  set i := d.regs caIdx with hi_eq
  have hv : d.mem (src + i) = L[i] := by
    have hout : src + i < dst ∨ dst + L.length ≤ src + i := by
      rcases hdisj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [hi.frame _ hout]; exact hL.get i hlt
  have hfS : Fits w (src + i) := fits_iff.mpr (by omega)
  have hfD : Fits w (dst + i) := fits_iff.mpr (by omega)
  have hf1 : Fits w (i + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hi.src_eq, hi.dst_eq, hi.len_eq, hi.one_eq, hi_eq.symm, hv, hfS, hfD, hf1]
  refine ⟨⟨by wram_simp [hi.src_eq], by wram_simp [hi.dst_eq], by wram_simp [hi.len_eq],
    by wram_simp [hi.one_eq], by wram_simp; omega, ?_, ?_⟩, by wram_simp; omega⟩
  · wram_simp
    rw [List.take_succ_eq_append_getElem hlt, Block.holdsList_append_iff]
    have hlen_t : (L.take i).length = i := by rw [List.length_take, Nat.min_eq_left (by omega)]
    refine ⟨hi.held.frame fun a _ ha2 => by
        rw [hlen_t] at ha2; exact Function.update_of_ne (by omega) _ _, ?_⟩
    rw [hlen_t, Block.holdsList_cons_iff]
    refine ⟨Function.update_self _ _ _, ?_⟩
    intro ⟨j, hj⟩; simp only [List.length_nil] at hj; omega
  · intro a ha; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hi.frame a ha

/-- Postcondition of `copyArrayCode`: input registers are preserved, `L` is copied to `dst`, and
memory outside `[dst, dst + L.length)` is unchanged. -/
structure CopyArrayPost (src dst : ℕ) (L : List ℕ) (mem₀ : ℕ → ℕ) (y : Data 8) : Prop where
  /-- Source pointer register `caSrc` is preserved. -/
  src_eq : y.regs caSrc = src
  /-- Destination pointer register `caDst` is preserved. -/
  dst_eq : y.regs caDst = dst
  /-- Length register `caLen` is preserved. -/
  len_eq : y.regs caLen = L.length
  /-- Memory at `dst` holds `L`. -/
  holdsList : Block.HoldsList dst L y.mem
  /-- Memory outside `[dst, dst + L.length)` is unchanged. -/
  mem_out : ∀ a, a < dst ∨ dst + L.length ≤ a → y.mem a = mem₀ a

/-- Specification of `copyArrayCode`: copies `L` from `src` to a disjoint `dst` in `7 * |L| + 4`
instructions, leaving all memory outside `[dst, dst + |L|)` unchanged. -/
theorem copyArrayCode_spec {w src dst : ℕ} {L : List ℕ} {x : Data 8}
    (hSrc : x.regs caSrc = src) (hDst : x.regs caDst = dst) (hLen : x.regs caLen = L.length)
    (hL : Block.HoldsList src L x.mem)
    (hdisj : src + L.length ≤ dst ∨ dst + L.length ≤ src)
    (hfit : max (src + L.length) (dst + L.length) + 1 < 2 ^ w) :
    ∃ y, ExecWithin w copyArrayCode x y (7 * L.length + 4) ∧
      CopyArrayPost src dst L x.mem y := by
  have hpre : ∃ d₀, ExecWithin (B := .standard) w ram[caOne ← #1; caIdx ← #0] x d₀ 2 ∧
      CopyArrInv src dst L x.mem d₀ ∧ d₀.regs caIdx = 0 := by
    have hf0 : Fits w 0 := fits_iff.mpr (by omega)
    have hf1 : Fits w 1 := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hSrc, hDst, hLen, hf0, hf1]
    exact ⟨⟨by wram_simp [hSrc], by wram_simp [hDst], by wram_simp [hLen], by wram_simp,
      by wram_simp; omega,
      by wram_simp [List.take_zero]; intro ⟨j, hj⟩; simp only [List.length_nil] at hj; omega,
      fun _ _ => by wram_simp⟩, by wram_simp⟩
  obtain ⟨d₀, h0, hinit, h0Idx⟩ := hpre
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 5) (CopyArrInv src dst L x.mem)
    (fun d => L.length - d.regs caIdx) (fun _ hi hc => copyArray_step hL hdisj hfit hi hc) hinit
  have hge : L.length ≤ y.regs caIdx := by simpa only [Cond.holds_lt, hyi.len_eq, not_lt] using hnc
  have heq : y.regs caIdx = L.length := by have := hyi.idx_le; omega
  have hyH := hyi.held; rw [heq, List.take_length] at hyH
  exact ⟨y, (h0.seq hy).mono (by rw [h0Idx]; omega), ⟨hyi.src_eq, hyi.dst_eq, hyi.len_eq,
    hyH, hyi.frame⟩⟩

/-! ## `buildCandCode` (`Fin 9`) -/

namespace BuildCandReg
/-- Source array `D` base address. -/ abbrev bcCur : Fin 9 := 0
/-- Source array length `D.length`. -/ abbrev bcDLen : Fin 9 := 1
/-- Index to skip (`skip`). -/ abbrev bcSkip : Fin 9 := 2
/-- Destination array `D.eraseIdx skip` base address. -/ abbrev bcCand : Fin 9 := 3
/-- Constant `1`. -/ abbrev bcOne : Fin 9 := 4
/-- Input loop index. -/ abbrev bcIdx : Fin 9 := 5
/-- Output write index. -/ abbrev bcJ : Fin 9 := 6
/-- Scratch value register. -/ abbrev bcTmp : Fin 9 := 7
/-- Scratch address register. -/ abbrev bcAddr : Fin 9 := 8
end BuildCandReg

open BuildCandReg

/-- Write `D.eraseIdx bcSkip` from `bcCur` (length `bcDLen`) into `bcCand`. -/
@[expose] def buildCandCode : Code .standard 9 :=
  .seq ram[bcOne ← #1; bcIdx ← #0; bcJ ← #0]
    (.loop (.lt bcIdx bcDLen)
      ram[
        if bcIdx = bcSkip then [
          bcTmp ← bcTmp
        ] else [
          bcAddr ← bcCur + bcIdx;
          bcTmp ← *bcAddr;
          bcAddr ← bcCand + bcJ;
          *bcAddr ← bcTmp;
          bcJ ← bcJ + bcOne
        ];
        bcIdx ← bcIdx + bcOne
      ])

/-- `buildCandCode` contains no `rand` instruction. -/
theorem isRandFree_buildCandCode : buildCandCode.IsRandFree := by decide +kernel

/-- Loop invariant for `buildCandCode`. -/
private structure BuildCandInv (cur cand skip : ℕ) (D : List ℕ) (mem₀ : ℕ → ℕ)
    (d : Data 9) : Prop where
  cur_eq : d.regs bcCur = cur
  len_eq : d.regs bcDLen = D.length
  skip_eq : d.regs bcSkip = skip
  cand_eq : d.regs bcCand = cand
  one_eq : d.regs bcOne = 1
  idx_le : d.regs bcIdx ≤ D.length
  j_eq : d.regs bcJ = ((D.take (d.regs bcIdx)).eraseIdx skip).length
  held : Block.HoldsList cand ((D.take (d.regs bcIdx)).eraseIdx skip) d.mem
  frame : ∀ a, a < cand ∨ cand + (D.length - 1) ≤ a → d.mem a = mem₀ a

/-- Helper: one iteration of `buildCandCode` when `i = skip`. -/
private theorem buildCand_step_eq {w cur cand skip : ℕ} {D : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 9}
    (hlt : d.regs bcIdx < D.length) (his : d.regs bcIdx = skip) (hf1 : Fits w (d.regs bcIdx + 1))
    (hi : BuildCandInv cur cand skip D mem₀ d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          if bcIdx = bcSkip then [ bcTmp ← bcTmp ]
          else [
            bcAddr ← bcCur + bcIdx; bcTmp ← *bcAddr;
            bcAddr ← bcCand + bcJ; *bcAddr ← bcTmp; bcJ ← bcJ + bcOne
          ];
          bcIdx ← bcIdx + bcOne
        ] d z 8 ∧
      BuildCandInv cur cand skip D mem₀ z ∧ D.length - z.regs bcIdx < D.length - d.regs bcIdx := by
  set i := d.regs bcIdx with hi_eq
  have hdrop : (D.take i ++ [D[i]]).drop (skip + 1) = [] :=
    List.drop_eq_nil_of_le (by
      rw [List.length_append, List.length_take, List.length_singleton]; omega)
  have hpref_eq : (D.take (i + 1)).eraseIdx skip = (D.take i).eraseIdx skip := by
    rw [List.take_succ_eq_append_getElem hlt, eraseIdx_eq_take_append_drop
        (by rw [List.length_append, List.length_take, List.length_singleton]; omega),
      List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_eq_left (by omega), hdrop,
      List.append_nil, List.eraseIdx_of_length_le (by rw [List.length_take]; omega), his]
  refine WP.exists_execWithin ?_
  wram_exec [hi.skip_eq, hi.one_eq, hi_eq.symm, his, hf1]
  exact ⟨⟨by wram_simp [hi.cur_eq], by wram_simp [hi.len_eq], by wram_simp [hi.skip_eq],
    by wram_simp [hi.cand_eq], by wram_simp [hi.one_eq], by wram_simp; omega,
    by wram_simp [hi.j_eq]; rw [← hi_eq]; rw [his] at hpref_eq ⊢; rw [hpref_eq],
    by wram_simp; rw [his] at hpref_eq; rw [hpref_eq]; simpa only [← hi_eq, his] using hi.held,
    fun a ha => by wram_simp; exact hi.frame a ha⟩, by wram_simp; omega⟩

/-- Helper: one iteration of `buildCandCode` when `i ≠ skip`. -/
private theorem buildCand_step_ne {w cur cand skip : ℕ} {D : List ℕ} {mem₀ : ℕ → ℕ} {d : Data 9}
    (hskip_lt : skip < D.length) (hD : Block.HoldsList cur D mem₀)
    (hdisj : cur + D.length ≤ cand ∨ cand + (D.length - 1) ≤ cur)
    (hfit : max (cur + D.length) (cand + D.length) + 1 < 2 ^ w)
    (hlt : d.regs bcIdx < D.length) (his : d.regs bcIdx ≠ skip)
    (hi : BuildCandInv cur cand skip D mem₀ d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          if bcIdx = bcSkip then [ bcTmp ← bcTmp ]
          else [
            bcAddr ← bcCur + bcIdx; bcTmp ← *bcAddr;
            bcAddr ← bcCand + bcJ; *bcAddr ← bcTmp; bcJ ← bcJ + bcOne
          ];
          bcIdx ← bcIdx + bcOne
        ] d z 8 ∧
      BuildCandInv cur cand skip D mem₀ z ∧ D.length - z.regs bcIdx < D.length - d.regs bcIdx := by
  set i := d.regs bcIdx with hi_eq
  have hpref_succ : (D.take (i + 1)).eraseIdx skip = (D.take i).eraseIdx skip ++ [D[i]] := by
    rw [List.take_succ_eq_append_getElem hlt]
    by_cases hlt' : i < skip
    · have hle1 : (D.take i ++ [D[i]]).length ≤ skip := by
        rw [List.length_append, List.length_take, List.length_singleton]; omega
      rw [List.eraseIdx_of_length_le hle1,
        List.eraseIdx_of_length_le (by rw [List.length_take]; omega)]
    · rw [List.eraseIdx_append_of_lt_length (by rw [List.length_take]; omega)]
  have hj_lt : ((D.take i).eraseIdx skip).length < D.length - 1 := by
    by_cases hle : i ≤ skip
    · rw [List.eraseIdx_of_length_le (by rw [List.length_take]; omega), List.length_take,
        Nat.min_eq_left (by omega)]; omega
    · rw [List.length_eraseIdx_of_lt (by rw [List.length_take]; omega), List.length_take,
        Nat.min_eq_left (by omega)]; omega
  have hv : d.mem (cur + i) = D[i] := by
    have hout : cur + i < cand ∨ cand + (D.length - 1) ≤ cur + i := by
      rcases hdisj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [hi.frame _ hout]; exact hD.get i hlt
  have hj_eq : d.regs bcJ = ((D.take i).eraseIdx skip).length := hi.j_eq
  have hheld_i : Block.HoldsList cand ((D.take i).eraseIdx skip) d.mem := hi.held
  have hfCu : Fits w (cur + i) := fits_iff.mpr (by omega)
  have hfCa : Fits w (cand + ((D.take i).eraseIdx skip).length) := fits_iff.mpr (by omega)
  have hfJ1 : Fits w (((D.take i).eraseIdx skip).length + 1) := fits_iff.mpr (by omega)
  have hf1 : Fits w (i + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hi.cur_eq, hi.skip_eq, hi.cand_eq, hi.one_eq, hi_eq.symm, hj_eq, his, hv,
    hfCu, hfCa, hfJ1, hf1]
  refine ⟨⟨by wram_simp [hi.cur_eq], by wram_simp [hi.len_eq], by wram_simp [hi.skip_eq],
    by wram_simp [hi.cand_eq], by wram_simp [hi.one_eq], by wram_simp; omega,
    by wram_simp [hpref_succ, List.length_append, List.length_singleton], ?_, ?_⟩,
    by wram_simp; omega⟩
  · wram_simp [hpref_succ]; rw [Block.holdsList_append_iff]
    refine ⟨hheld_i.frame fun a _ ha2 => Function.update_of_ne (by omega) _ _, ?_⟩
    rw [Block.holdsList_cons_iff]
    refine ⟨Function.update_self _ _ _, ?_⟩
    intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega
  · intro a ha; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hi.frame a ha

/-- Postcondition of `buildCandCode`: input registers are preserved, `D.eraseIdx skip` is written
to `cand`, and memory outside `[cand, cand + (D.length - 1))` is unchanged. -/
structure BuildCandPost (cur cand skip : ℕ) (D : List ℕ) (mem₀ : ℕ → ℕ) (y : Data 9) : Prop where
  /-- Source pointer register `bcCur` is preserved. -/
  cur_eq : y.regs bcCur = cur
  /-- Source length register `bcDLen` is preserved. -/
  dLen_eq : y.regs bcDLen = D.length
  /-- Skip index register `bcSkip` is preserved. -/
  skip_eq : y.regs bcSkip = skip
  /-- Candidate destination pointer register `bcCand` is preserved. -/
  cand_eq : y.regs bcCand = cand
  /-- Memory at `cand` holds `D.eraseIdx skip`. -/
  holds_cand : Block.HoldsList cand (D.eraseIdx skip) y.mem
  /-- Memory outside `[cand, cand + (D.length - 1))` is unchanged. -/
  mem_out : ∀ a, a < cand ∨ cand + (D.length - 1) ≤ a → y.mem a = mem₀ a

/-- Specification of `buildCandCode`: writes `D.eraseIdx skip` into disjoint `cand` in
`10 * D.length + 5` instructions, leaving memory outside `[cand, cand + (D.length - 1))`
unchanged. -/
theorem buildCandCode_spec {w cur cand skip : ℕ} {D : List ℕ} {x : Data 9}
    (hCur : x.regs bcCur = cur) (hDLen : x.regs bcDLen = D.length)
    (hSkip : x.regs bcSkip = skip) (hCand : x.regs bcCand = cand)
    (hskip_lt : skip < D.length) (hD : Block.HoldsList cur D x.mem)
    (hdisj : cur + D.length ≤ cand ∨ cand + (D.length - 1) ≤ cur)
    (hfit : max (cur + D.length) (cand + D.length) + 1 < 2 ^ w) :
    ∃ y, ExecWithin w buildCandCode x y (10 * D.length + 5) ∧
      BuildCandPost cur cand skip D x.mem y := by
  have hpre : ∃ d₀, ExecWithin (B := .standard) w ram[bcOne ← #1; bcIdx ← #0; bcJ ← #0] x d₀ 3 ∧
      BuildCandInv cur cand skip D x.mem d₀ ∧ d₀.regs bcIdx = 0 := by
    have hf0 : Fits w 0 := fits_iff.mpr (by omega)
    have hf1 : Fits w 1 := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hCur, hDLen, hSkip, hCand, hf0, hf1]
    exact ⟨⟨by wram_simp [hCur], by wram_simp [hDLen], by wram_simp [hSkip], by wram_simp [hCand],
      by wram_simp, by wram_simp; omega,
      by wram_simp [List.take_zero, List.eraseIdx, List.length_nil],
      by wram_simp [List.take_zero, List.eraseIdx]
         intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega,
      fun _ _ => by wram_simp⟩, by wram_simp⟩
  obtain ⟨d₀, h0, hinit, h0Idx⟩ := hpre
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt bcIdx bcDLen)
    (T := 8) (BuildCandInv cur cand skip D x.mem)
    (fun d => D.length - d.regs bcIdx) (fun d hi hc => by
      have hlt : d.regs bcIdx < D.length := by simpa only [Cond.holds_lt, hi.len_eq] using hc
      by_cases his : d.regs bcIdx = skip
      · exact buildCand_step_eq hlt his (fits_iff.mpr (by omega)) hi
      · exact buildCand_step_ne hskip_lt hD hdisj hfit hlt his hi) hinit
  have hge : D.length ≤ y.regs bcIdx := by simpa only [Cond.holds_lt, hyi.len_eq, not_lt] using hnc
  have heq : y.regs bcIdx = D.length := by have := hyi.idx_le; omega
  have hyH := hyi.held; rw [heq, List.take_length] at hyH
  exact ⟨y, (h0.seq hy).mono (by rw [h0Idx]; omega), ⟨hyi.cur_eq, hyi.len_eq, hyi.skip_eq,
    hyi.cand_eq, hyH, hyi.frame⟩⟩

/-! ## Phases A and B of `hallInitCode` (`extractPsCode`, `markPredCode`) -/

namespace HallInitReg
/-- State header pointer `st`. -/ abbrev hiSt : Fin 20 := 0
/-- Vertex count `n`. -/ abbrev hiN : Fin 20 := 1
/-- CSR offset array base pointer. -/ abbrev hiOff : Fin 20 := 2
/-- CSR edge array base pointer. -/ abbrev hiEdge : Fin 20 := 3
/-- Terminal count `k`. -/ abbrev hiK : Fin 20 := 4
/-- Extracted `S.nonterminals` base pointer. -/ abbrev hiPsPtr : Fin 20 := 5
/-- Extracted `S.nonterminals.length`. -/ abbrev hiPsLen : Fin 20 := 6
/-- Candidate array `curD` base pointer. -/ abbrev hiCurPtr : Fin 20 := 7
/-- Candidate array length. -/ abbrev hiDLen : Fin 20 := 8
/-- Scratch buffer `candD` base pointer. -/ abbrev hiCandPtr : Fin 20 := 9
/-- Singleton-found flag (`1` iff singleton found). -/ abbrev hiFoundSingle : Fin 20 := 10
/-- Output pointer for singleton or `curD`. -/ abbrev hiOutPtr : Fin 20 := 11
/-- Output length for singleton or `curD`. -/ abbrev hiOutLen : Fin 20 := 12
/-- Frontier address (input `fr`, updated to `fr'`). -/ abbrev hiFr : Fin 20 := 13
/-- Constant `1`. -/ abbrev hiOne : Fin 20 := 14
/-- Constant `0`. -/ abbrev hiZero : Fin 20 := 15
/-- Loop index register. -/ abbrev hiIdx : Fin 20 := 16
/-- Scratch register A. -/ abbrev hiA : Fin 20 := 17
/-- Scratch register B. -/ abbrev hiB : Fin 20 := 18
/-- Scratch register C. -/ abbrev hiC : Fin 20 := 19
end HallInitReg

open HallInitReg

/-- Phase A of `hallInitCode`: load state header fields and extract `ps = S.nonterminals` at
`fr`. -/
@[expose] def extractPsCode : Code .standard 20 :=
  .seq ram[
      hiOne ← #1;
      hiZero ← #0;
      hiN ← *hiSt;
      hiA ← #2; hiA ← hiSt + hiA; hiCurPtr ← *hiA;
      hiA ← #3; hiA ← hiSt + hiA; hiDLen ← *hiA;
      hiA ← #5; hiA ← hiSt + hiA; hiK ← *hiA;
      hiA ← #7; hiA ← hiSt + hiA; hiCandPtr ← *hiA;
      hiA ← #11; hiA ← hiSt + hiA; hiOff ← *hiA;
      hiA ← #12; hiA ← hiSt + hiA; hiEdge ← *hiA;
      hiPsPtr ← hiFr;
      hiPsLen ← #0;
      hiIdx ← #0
    ]
    (.loop (.lt hiIdx hiCurPtr)
      ram[
        hiA ← hiDLen + hiIdx;
        hiA ← *hiA;
        hiB ← hiCandPtr + hiA;
        hiB ← *hiB;
        if hiB = hiZero then [
          hiC ← hiPsPtr + hiPsLen;
          *hiC ← hiA;
          hiPsLen ← hiPsLen + hiOne
        ] else [
          hiB ← hiB
        ];
        hiIdx ← hiIdx + hiOne
      ])

/-- Inner loop of Phase B: mark `hasPred[u] = 1` at `hiOutPtr + u` for edges `[hiCurPtr, hiDLen)`.
-/
@[expose] def markPredInnerCode : Code .standard 20 :=
  .loop (.lt hiCurPtr hiDLen)
    ram[
      hiA ← hiEdge + hiCurPtr;
      hiA ← *hiA;
      hiB ← hiOutPtr + hiA;
      *hiB ← hiOne;
      hiCurPtr ← hiCurPtr + hiOne
    ]

/-- Phase B of `hallInitCode`: mark `hasPred[u] = 1` at `[fr + ps.length, fr + ps.length + n)` for
every vertex `u` with an incoming edge from `S.nonterminals`. -/
@[expose] def markPredCode : Code .standard 20 :=
  .seq ram[hiOutPtr ← hiPsPtr + hiPsLen; hiIdx ← #0]
    (.loop (.lt hiIdx hiPsLen)
      (.seq ram[
          hiA ← hiPsPtr + hiIdx;
          hiA ← *hiA;
          hiB ← hiOff + hiA;
          hiCurPtr ← *hiB;
          hiB ← hiB + hiOne;
          hiDLen ← *hiB
        ]
        (.seq markPredInnerCode (.op (.bin .add hiIdx hiIdx hiOne)))))

/-- Loop invariant for `extractPsCode`. -/
private structure ExtractPsInv (st fr : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (d : Data 20) : Prop where
  st_eq : d.regs hiSt = st
  n_eq : d.regs hiN = S.adj.length
  off_eq : d.regs hiOff = offBase st S.adj.length
  edge_eq : d.regs hiEdge = edgeBase st S.adj.length
  k_eq : d.regs hiK = S.terminals.length
  psPtr_eq : d.regs hiPsPtr = fr
  cur_eq : d.regs hiCurPtr = S.alive.length
  dLen_eq : d.regs hiDLen = aliveBase st
  cand_eq : d.regs hiCandPtr = isTermBase st S.adj.length
  one_eq : d.regs hiOne = 1
  zero_eq : d.regs hiZero = 0
  idx_le : d.regs hiIdx ≤ S.alive.length
  psLen_eq : d.regs hiPsLen = ((S.alive.take (d.regs hiIdx)).filter (· ∉ S.terminals)).length
  held : Block.HoldsList fr ((S.alive.take (d.regs hiIdx)).filter (· ∉ S.terminals)) d.mem
  frame_below : ∀ a < fr, d.mem a = mem₀ a
  zero_above : ∀ a,
    fr + ((S.alive.take (d.regs hiIdx)).filter (· ∉ S.terminals)).length ≤ a → d.mem a = 0

/-- Helper: executes the header-loading prefix of `extractPsCode`. -/
private theorem extractPs_pre {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data 20}
    (hSt : x.regs hiSt = st) (hFr : x.regs hiFr = fr)
    (hstate : HoldsState x.mem st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + 1 < 2 ^ w) :
    ∃ d₀, ExecWithin (B := .standard) w ram[
        hiOne ← #1; hiZero ← #0; hiN ← *hiSt;
        hiA ← #2; hiA ← hiSt + hiA; hiCurPtr ← *hiA;
        hiA ← #3; hiA ← hiSt + hiA; hiDLen ← *hiA;
        hiA ← #5; hiA ← hiSt + hiA; hiK ← *hiA;
        hiA ← #7; hiA ← hiSt + hiA; hiCandPtr ← *hiA;
        hiA ← #11; hiA ← hiSt + hiA; hiOff ← *hiA;
        hiA ← #12; hiA ← hiSt + hiA; hiEdge ← *hiA;
        hiPsPtr ← hiFr; hiPsLen ← #0; hiIdx ← #0
      ] x d₀ 24 ∧ ExtractPsInv st fr S x.mem d₀ ∧ d₀.regs hiIdx = 0 := by
  have hse := hstate.state_end_le; have hhdr := hstate.header
  have hf_le : ∀ v, v ≤ fr + S.nonterminals.length + 1 → Fits w v := fun v hv =>
    fits_iff.mpr (by omega)
  have hm0 : x.mem st = S.adj.length := by simpa only [hdrN, Nat.add_zero] using hhdr.n_eq
  have hm2 : x.mem (st + 2) = S.alive.length := hhdr.alive_len_eq
  have hm3 : x.mem (st + 3) = aliveBase st := hhdr.alive_ptr_eq
  have hm5 : x.mem (st + 5) = S.terminals.length := hhdr.k_eq
  have hm7 : x.mem (st + 7) = isTermBase st S.adj.length := hhdr.is_term_ptr_eq
  have hm11 : x.mem (st + 11) = offBase st S.adj.length := hhdr.off_ptr_eq
  have hm12 : x.mem (st + 12) = edgeBase st S.adj.length := hhdr.edge_ptr_eq
  have hf0 := hf_le 0 (by omega); have hf1 := hf_le 1 (by omega)
  have hf2 := hf_le 2 (by dsimp only [stateEnd] at hse; omega)
  have hf3 := hf_le 3 (by dsimp only [stateEnd] at hse; omega)
  have hf5 := hf_le 5 (by dsimp only [stateEnd] at hse; omega)
  have hf7 := hf_le 7 (by dsimp only [stateEnd] at hse; omega)
  have hf11 := hf_le 11 (by dsimp only [stateEnd] at hse; omega)
  have hf12 := hf_le 12 (by dsimp only [stateEnd] at hse; omega)
  have hfs2 := hf_le (st + 2) (by dsimp only [stateEnd] at hse; omega)
  have hfs3 := hf_le (st + 3) (by dsimp only [stateEnd] at hse; omega)
  have hfs5 := hf_le (st + 5) (by dsimp only [stateEnd] at hse; omega)
  have hfs7 := hf_le (st + 7) (by dsimp only [stateEnd] at hse; omega)
  have hfs11 := hf_le (st + 11) (by dsimp only [stateEnd] at hse; omega)
  have hfs12 := hf_le (st + 12) (by dsimp only [stateEnd] at hse; omega)
  refine WP.exists_execWithin ?_
  wram_exec [hSt, hFr, hm0, hm2, hm3, hm5, hm7, hm11, hm12, hf0, hf1, hf2, hf3, hf5, hf7,
    hf11, hf12, hfs2, hfs3, hfs5, hfs7, hfs11, hfs12]
  exact ⟨⟨by wram_simp [hSt], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp; omega, by wram_simp [List.take_zero, List.filter_nil, List.length_nil],
    by wram_simp [List.take_zero, List.filter_nil]
       intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega,
    fun _ _ => by wram_simp,
    fun a ha => by
      wram_simp [List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero] at ha ⊢
      exact hstate.zero_above a ha⟩, by wram_simp⟩

/-- Helper: nonterminal branch (`v ∉ S.terminals`) of `extractPs_step`. -/
private theorem extractPs_step_nonterm {w st fr : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ}
    {d : Data 20} (hfit : fr + S.nonterminals.length + 1 < 2 ^ w)
    (hi : ExtractPsInv st fr S mem₀ d) (hlt : d.regs hiIdx < S.alive.length)
    (hv_t : S.alive[d.regs hiIdx] ∉ S.terminals)
    (hal_v : d.mem (aliveBase st + d.regs hiIdx) = S.alive[d.regs hiIdx])
    (hit_v : d.mem (isTermBase st S.adj.length + S.alive[d.regs hiIdx]) = 0)
    (hfits : Fits w (aliveBase st + d.regs hiIdx) ∧
      Fits w (isTermBase st S.adj.length + S.alive[d.regs hiIdx]) ∧
      Fits w (d.regs hiIdx + 1)) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          hiA ← hiDLen + hiIdx; hiA ← *hiA;
          hiB ← hiCandPtr + hiA; hiB ← *hiB;
          if hiB = hiZero then [
            hiC ← hiPsPtr + hiPsLen; *hiC ← hiA; hiPsLen ← hiPsLen + hiOne
          ] else [ hiB ← hiB ];
          hiIdx ← hiIdx + hiOne
        ] d z 9 ∧
      ExtractPsInv st fr S mem₀ z ∧
      S.alive.length - z.regs hiIdx < S.alive.length - d.regs hiIdx := by
  obtain ⟨hf_al, hf_it, hf_i1⟩ := hfits
  set i := d.regs hiIdx; set v := S.alive[i]
  have hpref_succ : (S.alive.take (d.regs hiIdx + 1)).filter (· ∉ S.terminals) =
      (S.alive.take i).filter (· ∉ S.terminals) ++ [v] := by
    rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.filter_cons,
      decide_eq_true hv_t]; rfl
  have hpl_lt : ((S.alive.take i).filter (· ∉ S.terminals)).length < S.nonterminals.length := by
    have hle : ((S.alive.take (d.regs hiIdx + 1)).filter (· ∉ S.terminals)).length ≤
        S.nonterminals.length := by
      dsimp only [Algorithm.GLWState.nonterminals]
      conv_rhs => rw [← List.take_append_drop (d.regs hiIdx + 1) S.alive, List.filter_append,
        List.length_append]
      omega
    rw [hpref_succ, List.length_append, List.length_singleton] at hle; omega
  have hpsL : d.regs hiPsLen = ((S.alive.take i).filter (· ∉ S.terminals)).length := hi.psLen_eq
  have hheld_i : Block.HoldsList fr ((S.alive.take i).filter (· ∉ S.terminals)) d.mem := hi.held
  have hzero_i : ∀ a, fr + ((S.alive.take i).filter (· ∉ S.terminals)).length ≤ a → d.mem a = 0 :=
    hi.zero_above
  have hf_dst : Fits w (fr + ((S.alive.take i).filter (· ∉ S.terminals)).length) :=
    fits_iff.mpr (by omega)
  have hf_pl1 : Fits w (((S.alive.take i).filter (· ∉ S.terminals)).length + 1) :=
    fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hi.dLen_eq, hi.cand_eq, hi.psPtr_eq, hpsL, hi.zero_eq, hi.one_eq,
    hal_v, hit_v, hf_al, hf_it, hf_dst, hf_pl1, hf_i1]
  refine ⟨⟨by wram_simp [hi.st_eq], by wram_simp [hi.n_eq], by wram_simp [hi.off_eq],
    by wram_simp [hi.edge_eq], by wram_simp [hi.k_eq], by wram_simp [hi.psPtr_eq],
    by wram_simp [hi.cur_eq], by wram_simp [hi.dLen_eq], by wram_simp [hi.cand_eq],
    by wram_simp [hi.one_eq], by wram_simp [hi.zero_eq], by wram_simp; omega,
    by wram_simp [hpref_succ, List.length_append, List.length_singleton], ?_, ?_, ?_⟩,
    by wram_simp; omega⟩
  · wram_simp; rw [hpref_succ, Block.holdsList_append_iff]
    refine ⟨hheld_i.frame fun a _ ha2 => Function.update_of_ne (by omega) _ _, ?_⟩
    rw [Block.holdsList_cons_iff]
    refine ⟨Function.update_self _ _ _, ?_⟩
    intro ⟨k, hk⟩; simp only [List.length_nil] at hk; omega
  · intro a ha; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hi.frame_below a ha
  · intro a ha; wram_simp at ha
    rw [hpref_succ, List.length_append, List.length_singleton] at ha
    simp only [Data.set, Data.write]; rw [Function.update_of_ne (by omega)]
    exact hzero_i a (by omega)

/-- Helper: one iteration of the `extractPsCode` loop body. -/
private theorem extractPs_step {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ}
    {d : Data 20} (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + 1 < 2 ^ w)
    (hi : ExtractPsInv st fr S mem₀ d) (hc : (Cond.lt hiIdx hiCurPtr).Holds d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[
          hiA ← hiDLen + hiIdx; hiA ← *hiA;
          hiB ← hiCandPtr + hiA; hiB ← *hiB;
          if hiB = hiZero then [
            hiC ← hiPsPtr + hiPsLen; *hiC ← hiA; hiPsLen ← hiPsLen + hiOne
          ] else [ hiB ← hiB ];
          hiIdx ← hiIdx + hiOne
        ] d z 9 ∧
      ExtractPsInv st fr S mem₀ z ∧
      S.alive.length - z.regs hiIdx < S.alive.length - d.regs hiIdx := by
  have hse := hstate.state_end_le; have hal_le := hwf.alive_length_le
  have hf_le : ∀ v, v ≤ fr + S.nonterminals.length + 1 → Fits w v := fun v hv =>
    fits_iff.mpr (by omega)
  have hlt : d.regs hiIdx < S.alive.length := by simpa only [Cond.holds_lt, hi.cur_eq] using hc
  set i := d.regs hiIdx with hi_eq; set v := S.alive[i]
  have hv_lt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hlt)
  have hal_v : d.mem (aliveBase st + i) = v := by
    rw [hi.frame_below _ (by dsimp only [aliveBase, stateEnd] at hse ⊢; omega)]
    exact hstate.alive.get i hlt
  have hit_v : d.mem (isTermBase st S.adj.length + v) = if v ∈ S.terminals then 1 else 0 := by
    rw [hi.frame_below _ (by dsimp only [isTermBase, stateEnd] at hse ⊢; omega)]
    exact hstate.is_term v hv_lt
  have hf_al : Fits w (aliveBase st + i) :=
    hf_le _ (by dsimp only [aliveBase, stateEnd] at hse ⊢; omega)
  have hf_it : Fits w (isTermBase st S.adj.length + v) :=
    hf_le _ (by dsimp only [isTermBase, stateEnd] at hse ⊢; omega)
  have hf_i1 : Fits w (i + 1) := hf_le _ (by dsimp only [stateEnd] at hse; omega)
  by_cases hv_t : v ∈ S.terminals
  · have hpref_eq : (S.alive.take (i + 1)).filter (· ∉ S.terminals) =
        (S.alive.take i).filter (· ∉ S.terminals) := by
      rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.filter_cons,
        decide_eq_false (not_not.mpr hv_t)]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
    refine WP.exists_execWithin ?_
    wram_exec [hi.dLen_eq, hi.cand_eq, hi.zero_eq, hi.one_eq, hi_eq.symm, hal_v, hit_v,
      ite_eq_left hv_t, hf_al, hf_it, hf_i1]
    exact ⟨⟨by wram_simp [hi.st_eq], by wram_simp [hi.n_eq], by wram_simp [hi.off_eq],
      by wram_simp [hi.edge_eq], by wram_simp [hi.k_eq], by wram_simp [hi.psPtr_eq],
      by wram_simp [hi.cur_eq], by wram_simp [hi.dLen_eq], by wram_simp [hi.cand_eq],
      by wram_simp [hi.one_eq], by wram_simp [hi.zero_eq], by wram_simp; omega,
      by wram_simp [hi.psLen_eq, hpref_eq, ← hi_eq],
      by wram_simp [hpref_eq, ← hi_eq]; exact hi.held,
      fun a ha => by wram_simp; exact hi.frame_below a ha,
      fun a ha => by wram_simp [hpref_eq, ← hi_eq] at ha ⊢; exact hi.zero_above a ha⟩,
      by wram_simp; omega⟩
  · exact extractPs_step_nonterm hfit hi hlt hv_t hal_v (by rw [hit_v, ite_eq_right hv_t])
      ⟨hf_al, hf_it, hf_i1⟩

/-- Postcondition of `extractPsCode`: state header registers are loaded, `S.nonterminals` is
written at `fr`, memory below `fr` is unchanged, and memory at or above `fr + |ps|` is zero. -/
structure ExtractPsPost (st fr : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 20) : Prop where
  /-- State pointer register `hiSt` is preserved. -/
  st_eq : y.regs hiSt = st
  /-- Vertex count register `hiN` holds `S.adj.length`. -/
  n_eq : y.regs hiN = S.adj.length
  /-- CSR offset pointer register `hiOff` holds `offBase st n`. -/
  off_eq : y.regs hiOff = offBase st S.adj.length
  /-- CSR edge pointer register `hiEdge` holds `edgeBase st n`. -/
  edge_eq : y.regs hiEdge = edgeBase st S.adj.length
  /-- Terminal count register `hiK` holds `S.terminals.length`. -/
  k_eq : y.regs hiK = S.terminals.length
  /-- Non-terminals pointer register `hiPsPtr` equals `fr`. -/
  psPtr_eq : y.regs hiPsPtr = fr
  /-- Non-terminals length register `hiPsLen` equals `S.nonterminals.length`. -/
  psLen_eq : y.regs hiPsLen = S.nonterminals.length
  /-- Constant register `hiOne` equals `1`. -/
  one_eq : y.regs hiOne = 1
  /-- Constant register `hiZero` equals `0`. -/
  zero_eq : y.regs hiZero = 0
  /-- `S.nonterminals` is stored at `fr`. -/
  holds_ps : Block.HoldsList fr S.nonterminals y.mem
  /-- Memory strictly below `fr` is unchanged. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above `fr + S.nonterminals.length` is zero. -/
  zero_above : ∀ a, fr + S.nonterminals.length ≤ a → y.mem a = 0

/-- Specification of `extractPsCode`: loads the state header fields and writes `S.nonterminals` at
`fr` in `11 * S.alive.length + 26` instructions. -/
theorem extractPsCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {x : Data 20}
    (hSt : x.regs hiSt = st) (hFr : x.regs hiFr = fr)
    (hwf : StateWellFormed S) (hstate : HoldsState x.mem st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + 1 < 2 ^ w) :
    ∃ y, ExecWithin w extractPsCode x y (11 * S.alive.length + 26) ∧
      ExtractPsPost st fr S x.mem y := by
  obtain ⟨d₀, h0, hinit, h0Idx⟩ := extractPs_pre hSt hFr hstate hfit
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 9) (ExtractPsInv st fr S x.mem)
    (fun d => S.alive.length - d.regs hiIdx) (fun _ hi hc => extractPs_step hwf hstate hfit hi hc)
    hinit
  have hge : S.alive.length ≤ y.regs hiIdx := by
    simpa only [Cond.holds_lt, hyi.cur_eq, not_lt] using hnc
  have heq : y.regs hiIdx = S.alive.length := by have := hyi.idx_le; omega
  have hyPsL := hyi.psLen_eq; have hyH := hyi.held; have hyZeroM := hyi.zero_above
  rw [heq, List.take_length] at hyPsL hyH hyZeroM
  exact ⟨y, (h0.seq hy).mono (by rw [h0Idx]; omega), ⟨hyi.st_eq, hyi.n_eq, hyi.off_eq,
    hyi.edge_eq, hyi.k_eq, hyi.psPtr_eq, hyPsL, hyi.one_eq, hyi.zero_eq, hyH, hyi.frame_below,
    hyZeroM⟩⟩

open Classical in
/-- Loop invariant for `markPredInnerCode`. -/
private structure MarkPredInnerInv (st fr predPtr p idx₀ : ℕ) (S : Algorithm.GLWState)
    (mem₀ : ℕ → ℕ) (hp : p < S.adj.length) (d : Data 20) : Prop where
  st_eq : d.regs hiSt = st
  n_eq : d.regs hiN = S.adj.length
  off_eq : d.regs hiOff = offBase st S.adj.length
  edge_eq : d.regs hiEdge = edgeBase st S.adj.length
  k_eq : d.regs hiK = S.terminals.length
  psPtr_eq : d.regs hiPsPtr = fr
  psLen_eq : d.regs hiPsLen = S.nonterminals.length
  outPtr_eq : d.regs hiOutPtr = predPtr
  one_eq : d.regs hiOne = 1
  zero_eq : d.regs hiZero = 0
  idx_eq : d.regs hiIdx = idx₀
  dLen_eq : d.regs hiDLen = csrOffset S.adj (p + 1)
  cur_ge : csrOffset S.adj p ≤ d.regs hiCurPtr
  cur_le : d.regs hiCurPtr ≤ csrOffset S.adj (p + 1)
  pred_eq : ∀ u < S.adj.length, d.mem (predPtr + u) =
    if u ∈ S.adj[p].take (d.regs hiCurPtr - csrOffset S.adj p) then 1 else mem₀ (predPtr + u)
  frame : ∀ a, a < predPtr ∨ predPtr + S.adj.length ≤ a → d.mem a = mem₀ a

open Classical in
/-- Helper: one iteration of `markPredInnerCode`. -/
private theorem markPredInner_step {w st fr predPtr p idx₀ : ℕ} {S : Algorithm.GLWState}
    {mem₀ : ℕ → ℕ} {hp : p < S.adj.length} {d : Data 20} (hwf : StateWellFormed S)
    (hcsr : HoldsCSR mem₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hedge_lt : edgeBase st S.adj.length + edgeCount S.adj ≤ predPtr)
    (hfit : predPtr + S.adj.length < 2 ^ w)
    (hi : MarkPredInnerInv st fr predPtr p idx₀ S mem₀ hp d)
    (hc : (Cond.lt hiCurPtr hiDLen).Holds d) :
    ∃ z, ExecWithin (B := .standard) w
        ram[hiA ← hiEdge + hiCurPtr; hiA ← *hiA; hiB ← hiOutPtr + hiA;
          *hiB ← hiOne; hiCurPtr ← hiCurPtr + hiOne] d z 5 ∧
      MarkPredInnerInv st fr predPtr p idx₀ S mem₀ hp z ∧
      csrOffset S.adj (p + 1) - z.regs hiCurPtr < csrOffset S.adj (p + 1) - d.regs hiCurPtr := by
  set e0 := csrOffset S.adj p; set e1 := csrOffset S.adj (p + 1)
  have he1 : e1 = e0 + S.adj[p].length := csrOffset_succ hp
  have he1_le : e1 ≤ edgeCount S.adj := by
    rw [← numEdges_eq_edgeCount]; exact csrOffset_le_numEdges (by omega)
  have hlt : d.regs hiCurPtr < e1 := by simpa only [Cond.holds_lt, hi.dLen_eq] using hc
  set e := d.regs hiCurPtr with he_eq; set j := e - e0
  have hj : j < S.adj[p].length := by have := hi.cur_ge; omega
  set u := S.adj[p][j]
  have hu_lt : u < S.adj.length :=
    hwf.adj_lt S.adj[p] (List.getElem_mem hp) u (List.getElem_mem hj)
  have hu_eq : d.mem (edgeBase st S.adj.length + e) = u := by
    rw [hi.frame _ (Or.inl (by omega)),
      show edgeBase st S.adj.length + e = edgeBase st S.adj.length + e0 + j by
        have := hi.cur_ge; omega]
    exact hcsr.edge p hp j hj
  have hfE : Fits w (edgeBase st S.adj.length + e) := fits_iff.mpr (by omega)
  have hfP : Fits w (predPtr + u) := fits_iff.mpr (by omega)
  have hf1 : Fits w (e + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hi.edge_eq, hi.outPtr_eq, hi.one_eq, he_eq.symm, hu_eq, hfE, hfP, hf1]
  refine ⟨⟨by wram_simp [hi.st_eq], by wram_simp [hi.n_eq], by wram_simp [hi.off_eq],
    by wram_simp [hi.edge_eq], by wram_simp [hi.k_eq], by wram_simp [hi.psPtr_eq],
    by wram_simp [hi.psLen_eq], by wram_simp [hi.outPtr_eq], by wram_simp [hi.one_eq],
    by wram_simp [hi.zero_eq], by wram_simp [hi.idx_eq], by wram_simp [hi.dLen_eq],
    by wram_simp; have := hi.cur_ge; omega, by wram_simp; omega, ?_, ?_⟩, by wram_simp; omega⟩
  · intro v hv
    have hstep_j : e + 1 - csrOffset S.adj p = j + 1 := by have := hi.cur_ge; omega
    simp only [Data.set, Data.write, Function.update_self, hstep_j]
    rw [List.take_succ_eq_append_getElem hj]
    by_cases hvu : v = u
    · subst hvu; rw [Function.update_self,
        ite_eq_left (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))]
    · rw [Function.update_of_ne (show predPtr + v ≠ predPtr + u by omega), hi.pred_eq v hv]
      have hmem_iff : v ∈ S.adj[p].take j ++ [u] ↔ v ∈ S.adj[p].take j := by
        simp only [List.mem_append, List.mem_singleton, hvu, or_false]
      by_cases hm : v ∈ S.adj[p].take j
      · rw [ite_eq_left hm, ite_eq_left (hmem_iff.mpr hm)]
      · rw [ite_eq_right hm, ite_eq_right (mt hmem_iff.mp hm)]
  · intro a ha; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hi.frame a ha

open Classical in
/-- Specification of `markPredInnerCode`: sets `hasPred[u] = 1` for all `u ∈ S.adj.getD p []`. -/
private theorem markPredInnerCode_spec {w st fr predPtr p : ℕ} {S : Algorithm.GLWState}
    {x : Data 20} (hp : p < S.adj.length) (hwf : StateWellFormed S)
    (hSt : x.regs hiSt = st) (hN : x.regs hiN = S.adj.length)
    (hOff : x.regs hiOff = offBase st S.adj.length)
    (hEdge : x.regs hiEdge = edgeBase st S.adj.length)
    (hK : x.regs hiK = S.terminals.length) (hPsP : x.regs hiPsPtr = fr)
    (hPsL : x.regs hiPsLen = S.nonterminals.length) (hOutP : x.regs hiOutPtr = predPtr)
    (hOne : x.regs hiOne = 1) (hZero : x.regs hiZero = 0)
    (hCur : x.regs hiCurPtr = csrOffset S.adj p) (hEnd : x.regs hiDLen = csrOffset S.adj (p + 1))
    (hcsr : HoldsCSR x.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hedge_lt : edgeBase st S.adj.length + edgeCount S.adj ≤ predPtr)
    (hfit : predPtr + S.adj.length < 2 ^ w) :
    ∃ y, ExecWithin w markPredInnerCode x y (7 * (S.adj.getD p []).length + 2) ∧
      y.regs hiSt = st ∧ y.regs hiN = S.adj.length ∧
      y.regs hiOff = offBase st S.adj.length ∧ y.regs hiEdge = edgeBase st S.adj.length ∧
      y.regs hiK = S.terminals.length ∧ y.regs hiPsPtr = fr ∧
      y.regs hiPsLen = S.nonterminals.length ∧ y.regs hiOutPtr = predPtr ∧
      y.regs hiOne = 1 ∧ y.regs hiZero = 0 ∧ y.regs hiIdx = x.regs hiIdx ∧
      (∀ u < S.adj.length, y.mem (predPtr + u) =
        if u ∈ S.adj.getD p [] then 1 else x.mem (predPtr + u)) ∧
      (∀ a, a < predPtr ∨ predPtr + S.adj.length ≤ a → y.mem a = x.mem a) := by
  set e0 := csrOffset S.adj p; set e1 := csrOffset S.adj (p + 1)
  have he1 : e1 = e0 + S.adj[p].length := csrOffset_succ hp
  have hgetD : S.adj.getD p [] = S.adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hinit : MarkPredInnerInv st fr predPtr p (x.regs hiIdx) S x.mem hp x :=
    ⟨hSt, hN, hOff, hEdge, hK, hPsP, hPsL, hOutP, hOne, hZero, rfl, hEnd, by omega, by omega,
     fun u _ => by
       rw [hCur, Nat.sub_self, List.take_zero]; simp only [List.not_mem_nil, ↓reduceIte],
     fun _ _ => rfl⟩
  obtain ⟨y, hy, hyi, hnc⟩ := ExecWithin.loop_invariant (T := 5)
    (MarkPredInnerInv st fr predPtr p (x.regs hiIdx) S x.mem hp) (fun d => e1 - d.regs hiCurPtr)
    (fun _ hi hc => markPredInner_step hwf hcsr hedge_lt hfit hi hc) hinit
  have hge : e1 ≤ y.regs hiCurPtr := by simpa only [Cond.holds_lt, hyi.dLen_eq, not_lt] using hnc
  have hsub : y.regs hiCurPtr - e0 = S.adj[p].length := by have := hyi.cur_le; omega
  have hyPred := hyi.pred_eq; rw [hsub, List.take_length, ← hgetD] at hyPred
  exact ⟨y, hy.mono (by rw [hCur, hgetD]; omega), hyi.st_eq, hyi.n_eq, hyi.off_eq, hyi.edge_eq,
    hyi.k_eq, hyi.psPtr_eq, hyi.psLen_eq, hyi.outPtr_eq, hyi.one_eq, hyi.zero_eq, hyi.idx_eq,
    fun u hu => by convert hyPred u hu, hyi.frame⟩

open Classical in
/-- Helper: updates the `hasPred` table invariant when appending row `S.nonterminals[i]`. -/
private theorem markPredOuter_pred_step {predPtr i : ℕ} {S : Algorithm.GLWState}
    {mem₀ mem₂ : ℕ → ℕ} (hi : i < S.nonterminals.length)
    (hPred : ∀ u < S.adj.length, mem₀ (predPtr + u) =
      if ∃ q ∈ S.nonterminals.take i, u ∈ S.adj.getD q [] then 1 else 0)
    (h2Pred : ∀ u < S.adj.length, mem₂ (predPtr + u) =
      if u ∈ S.adj.getD S.nonterminals[i] [] then 1 else mem₀ (predPtr + u)) :
    ∀ u < S.adj.length, mem₂ (predPtr + u) =
      if ∃ q ∈ S.nonterminals.take (i + 1), u ∈ S.adj.getD q [] then 1 else 0 := by
  intro u hu
  rw [h2Pred u hu, hPred u hu]
  have hiff : (∃ q ∈ S.nonterminals.take (i + 1), u ∈ S.adj.getD q []) ↔
      u ∈ S.adj.getD S.nonterminals[i] [] ∨
        ∃ q ∈ S.nonterminals.take i, u ∈ S.adj.getD q [] := by
    rw [List.take_succ_eq_append_getElem hi]
    constructor
    · rintro ⟨q, hq, hqu⟩
      rcases List.mem_append.mp hq with h1 | h2
      · exact Or.inr ⟨q, h1, hqu⟩
      · rw [List.mem_singleton] at h2; subst h2; exact Or.inl hqu
    · rintro (hup | ⟨q, hq, hqu⟩)
      · exact ⟨S.nonterminals[i], List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hup⟩
      · exact ⟨q, List.mem_append.mpr (Or.inl hq), hqu⟩
  by_cases hu1 : u ∈ S.adj.getD S.nonterminals[i] []
  · rw [ite_eq_left hu1, ite_eq_left (hiff.mpr (Or.inl hu1))]
  · rw [ite_eq_right hu1]
    by_cases hu2 : ∃ q ∈ S.nonterminals.take i, u ∈ S.adj.getD q []
    · rw [ite_eq_left hu2, ite_eq_left (hiff.mpr (Or.inr hu2))]
    · rw [ite_eq_right hu2, ite_eq_right fun h => by
        rcases hiff.mp h with h1 | h2
        · exact hu1 h1
        · exact hu2 h2]

/-- Helper: loads `p = S.nonterminals[i]` and its CSR slice `[e0, e1)` for `markPredOuter_spec`. -/
private theorem markPredOuter_pre {w st fr predPtr i : ℕ} {S : Algorithm.GLWState} {d : Data 20}
    (hi : i < S.nonterminals.length) (hp_lt : S.nonterminals[i] < S.adj.length)
    (hoff_lt : offBase st S.adj.length + S.adj.length + 1 ≤ predPtr)
    (hps_lt : fr + S.nonterminals.length ≤ predPtr) (hfit : predPtr + S.adj.length < 2 ^ w)
    (hSt : d.regs hiSt = st) (hN : d.regs hiN = S.adj.length)
    (hOff : d.regs hiOff = offBase st S.adj.length)
    (hEdge : d.regs hiEdge = edgeBase st S.adj.length)
    (hK : d.regs hiK = S.terminals.length) (hPsP : d.regs hiPsPtr = fr)
    (hPsL : d.regs hiPsLen = S.nonterminals.length) (hOutP : d.regs hiOutPtr = predPtr)
    (hOne : d.regs hiOne = 1) (hZero : d.regs hiZero = 0) (hIdx : d.regs hiIdx = i)
    (hcsr : HoldsCSR d.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hps_mem : Block.HoldsList fr S.nonterminals d.mem) :
    ∃ d₁, ExecWithin (B := .standard) w
        ram[hiA ← hiPsPtr + hiIdx; hiA ← *hiA; hiB ← hiOff + hiA;
          hiCurPtr ← *hiB; hiB ← hiB + hiOne; hiDLen ← *hiB] d d₁ 6 ∧
      d₁.regs hiSt = st ∧ d₁.regs hiN = S.adj.length ∧
      d₁.regs hiOff = offBase st S.adj.length ∧ d₁.regs hiEdge = edgeBase st S.adj.length ∧
      d₁.regs hiK = S.terminals.length ∧ d₁.regs hiPsPtr = fr ∧
      d₁.regs hiPsLen = S.nonterminals.length ∧ d₁.regs hiOutPtr = predPtr ∧
      d₁.regs hiOne = 1 ∧ d₁.regs hiZero = 0 ∧ d₁.regs hiIdx = i ∧
      d₁.regs hiCurPtr = csrOffset S.adj S.nonterminals[i] ∧
      d₁.regs hiDLen = csrOffset S.adj (S.nonterminals[i] + 1) ∧ d₁.mem = d.mem := by
  set p := S.nonterminals[i]
  have hps_v : d.mem (fr + i) = p := hps_mem.get i hi
  have hoff0 : d.mem (offBase st S.adj.length + p) = csrOffset S.adj p := hcsr.off p (by omega)
  have hoff1 : d.mem (offBase st S.adj.length + p + 1) = csrOffset S.adj (p + 1) := by
    simpa only [Nat.add_assoc] using hcsr.off (p + 1) (by omega)
  have hf1 : Fits w (fr + i) := fits_iff.mpr (by omega)
  have hf2 : Fits w (offBase st S.adj.length + p) := fits_iff.mpr (by omega)
  have hf3 : Fits w (offBase st S.adj.length + p + 1) := fits_iff.mpr (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hPsP, hOff, hOne, hIdx, hps_v, hoff0, hoff1, hf1, hf2, hf3]
  exact ⟨by wram_simp [hSt], by wram_simp [hN], by wram_simp [hOff], by wram_simp [hEdge],
    by wram_simp [hK], by wram_simp [hPsP], by wram_simp [hPsL], by wram_simp [hOutP],
    by wram_simp [hOne], by wram_simp [hZero], by wram_simp [hIdx],
    by wram_simp, by wram_simp, by wram_simp⟩

open Classical in
/-- Helper: one outer iteration of `markPredOuter_spec`. -/
private theorem markPredOuter_step {w st fr predPtr i : ℕ} {S : Algorithm.GLWState} {d : Data 20}
    (hwf : StateWellFormed S) (hi : i < S.nonterminals.length)
    (hoff_lt : offBase st S.adj.length + S.adj.length + 1 ≤ predPtr)
    (hedge_lt : edgeBase st S.adj.length + edgeCount S.adj ≤ predPtr)
    (hps_lt : fr + S.nonterminals.length ≤ predPtr) (hfit : predPtr + S.adj.length < 2 ^ w)
    (hSt : d.regs hiSt = st) (hN : d.regs hiN = S.adj.length)
    (hOff : d.regs hiOff = offBase st S.adj.length)
    (hEdge : d.regs hiEdge = edgeBase st S.adj.length)
    (hK : d.regs hiK = S.terminals.length) (hPsP : d.regs hiPsPtr = fr)
    (hPsL : d.regs hiPsLen = S.nonterminals.length) (hOutP : d.regs hiOutPtr = predPtr)
    (hOne : d.regs hiOne = 1) (hZero : d.regs hiZero = 0) (hIdx : d.regs hiIdx = i)
    (hcsr : HoldsCSR d.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hps_mem : Block.HoldsList fr S.nonterminals d.mem)
    (hPred : ∀ u < S.adj.length, d.mem (predPtr + u) =
      if ∃ p ∈ S.nonterminals.take i, u ∈ S.adj.getD p [] then 1 else 0) :
    ∃ d₃, ExecWithin w
        (.seq ram[
            hiA ← hiPsPtr + hiIdx; hiA ← *hiA;
            hiB ← hiOff + hiA; hiCurPtr ← *hiB; hiB ← hiB + hiOne; hiDLen ← *hiB
          ]
          (.seq markPredInnerCode (.op (.bin .add hiIdx hiIdx hiOne))))
        d d₃ (7 * (S.adj.getD S.nonterminals[i] []).length + 9) ∧
      d₃.regs hiSt = st ∧ d₃.regs hiN = S.adj.length ∧
      d₃.regs hiOff = offBase st S.adj.length ∧ d₃.regs hiEdge = edgeBase st S.adj.length ∧
      d₃.regs hiK = S.terminals.length ∧ d₃.regs hiPsPtr = fr ∧
      d₃.regs hiPsLen = S.nonterminals.length ∧ d₃.regs hiOutPtr = predPtr ∧
      d₃.regs hiOne = 1 ∧ d₃.regs hiZero = 0 ∧ d₃.regs hiIdx = i + 1 ∧
      (∀ u < S.adj.length, d₃.mem (predPtr + u) =
        if ∃ p ∈ S.nonterminals.take (i + 1), u ∈ S.adj.getD p [] then 1 else 0) ∧
      (∀ a, a < predPtr ∨ predPtr + S.adj.length ≤ a → d₃.mem a = d.mem a) := by
  have hp_lt : S.nonterminals[i] < S.adj.length := nonterminals_lt hwf _ (List.getElem_mem hi)
  obtain ⟨d₁, h1, h1St, h1N, h1Off, h1Edge, h1K, h1PsP, h1PsL, h1OutP, h1One, h1Zero,
    h1Idx, h1Cur, h1End, h1Mem⟩ := markPredOuter_pre (w := w) hi hp_lt hoff_lt hps_lt hfit
    hSt hN hOff hEdge hK hPsP hPsL hOutP hOne hZero hIdx hcsr hps_mem
  obtain ⟨d₂, h2, h2St, h2N, h2Off, h2Edge, h2K, h2PsP, h2PsL, h2OutP, h2One, h2Zero,
    h2Idx, h2Pred, h2Fr⟩ := markPredInnerCode_spec (w := w) hp_lt hwf h1St h1N h1Off h1Edge
      h1K h1PsP h1PsL h1OutP h1One h1Zero h1Cur h1End (h1Mem ▸ hcsr) hedge_lt hfit
  have h2Idx' : d₂.regs hiIdx = i := h2Idx.trans h1Idx
  let d₃ := d₂.set hiIdx (i + 1)
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add hiIdx hiIdx hiOne)) d₂ d₃ 1 := by
    have hf1 : Fits w (i + 1) := fits_iff.mpr (by omega)
    simpa only [d₃, BinOp.eval, h2Idx', h2One] using
      ExecWithin.bin (w := w) (f := .add) (d := hiIdx) (i := hiIdx) (j := hiOne) (x := d₂)
        (by simpa only [BinOp.eval, h2Idx', h2One] using hf1)
  have hne : ∀ r, r ≠ hiIdx → d₃.regs r = d₂.regs r := fun r hr => by
    simp only [d₃, Data.set_regs, Function.update_of_ne hr]
  exact ⟨d₃, (h1.seq (h2.seq h3)).mono (by omega),
    (hne hiSt (by decide)).trans h2St, (hne hiN (by decide)).trans h2N,
    (hne hiOff (by decide)).trans h2Off, (hne hiEdge (by decide)).trans h2Edge,
    (hne hiK (by decide)).trans h2K, (hne hiPsPtr (by decide)).trans h2PsP,
    (hne hiPsLen (by decide)).trans h2PsL, (hne hiOutPtr (by decide)).trans h2OutP,
    (hne hiOne (by decide)).trans h2One, (hne hiZero (by decide)).trans h2Zero,
    by simp only [d₃, Data.set_regs, Function.update_self],
    fun u hu => by
      rw [show d₃.mem (predPtr + u) = d₂.mem (predPtr + u) from rfl]
      convert markPredOuter_pred_step hi hPred (by simpa only [h1Mem] using h2Pred) u hu,
    fun a ha => (h2Fr a ha).trans (congrFun h1Mem a)⟩

open Classical in
/-- Outer loop of `markPredCode` proved by induction on `k = S.nonterminals.length - i`. -/
private theorem markPredOuter_spec {w st fr predPtr : ℕ} {S : Algorithm.GLWState}
    (hwf : StateWellFormed S)
    (hoff_lt : offBase st S.adj.length + S.adj.length + 1 ≤ predPtr)
    (hedge_lt : edgeBase st S.adj.length + edgeCount S.adj ≤ predPtr)
    (hps_lt : fr + S.nonterminals.length ≤ predPtr)
    (hfit : predPtr + S.adj.length < 2 ^ w) :
    ∀ k i (d : Data 20), i + k = S.nonterminals.length →
      d.regs hiSt = st → d.regs hiN = S.adj.length →
      d.regs hiOff = offBase st S.adj.length → d.regs hiEdge = edgeBase st S.adj.length →
      d.regs hiK = S.terminals.length → d.regs hiPsPtr = fr →
      d.regs hiPsLen = S.nonterminals.length → d.regs hiOutPtr = predPtr →
      d.regs hiOne = 1 → d.regs hiZero = 0 → d.regs hiIdx = i →
      HoldsCSR d.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj →
      Block.HoldsList fr S.nonterminals d.mem →
      (∀ u < S.adj.length, d.mem (predPtr + u) =
        if ∃ p ∈ S.nonterminals.take i, u ∈ S.adj.getD p [] then 1 else 0) →
      ∃ y, ExecWithin w
          (.loop (.lt hiIdx hiPsLen)
            (.seq ram[
                hiA ← hiPsPtr + hiIdx; hiA ← *hiA;
                hiB ← hiOff + hiA; hiCurPtr ← *hiB; hiB ← hiB + hiOne; hiDLen ← *hiB
              ]
              (.seq markPredInnerCode (.op (.bin .add hiIdx hiIdx hiOne)))))
          d y (11 * k + 7 * (psDegSum S.adj S.nonterminals -
            psDegSum S.adj (S.nonterminals.take i)) + 2) ∧
        y.regs hiSt = st ∧ y.regs hiN = S.adj.length ∧
        y.regs hiOff = offBase st S.adj.length ∧ y.regs hiEdge = edgeBase st S.adj.length ∧
        y.regs hiK = S.terminals.length ∧ y.regs hiPsPtr = fr ∧
        y.regs hiPsLen = S.nonterminals.length ∧ y.regs hiOutPtr = predPtr ∧
        y.regs hiOne = 1 ∧ y.regs hiZero = 0 ∧
        (∀ u < S.adj.length, y.mem (predPtr + u) =
          if ∃ p ∈ S.nonterminals, u ∈ S.adj.getD p [] then 1 else 0) ∧
        (∀ a, a < predPtr ∨ predPtr + S.adj.length ≤ a → y.mem a = d.mem a) := by
  intro k; induction k with
  | zero =>
    intro i d hik hSt hN hOff hEdge hK hPsP hPsL hOutP hOne hZero hIdx _ _ hPred
    have hi : i = S.nonterminals.length := by omega
    subst hi
    have hnc : ¬(Cond.lt hiIdx hiPsLen).Holds d := by
      simp only [Cond.holds_lt, hIdx, hPsL, not_lt, le_refl]
    rw [List.take_length] at hPred
    exact ⟨d, (ExecWithin.loop_exit hnc).mono (by omega), hSt, hN, hOff, hEdge, hK, hPsP, hPsL,
      hOutP, hOne, hZero, hPred, fun _ _ => rfl⟩
  | succ k ih =>
    intro i d hik hSt hN hOff hEdge hK hPsP hPsL hOutP hOne hZero hIdx hcsr hps_mem hPred
    have hi : i < S.nonterminals.length := by omega
    have hc : (Cond.lt hiIdx hiPsLen).Holds d := by simp only [Cond.holds_lt, hIdx, hPsL]; omega
    obtain ⟨d₃, h123, h3St, h3N, h3Off, h3Edge, h3K, h3PsP, h3PsL, h3OutP, h3One, h3Zero, h3Idx,
      h3Pred, h3Fr⟩ := markPredOuter_step hwf hi hoff_lt hedge_lt hps_lt hfit hSt hN hOff hEdge hK
      hPsP hPsL hOutP hOne hZero hIdx hcsr hps_mem hPred
    have hdeg_succ : psDegSum S.adj (S.nonterminals.take (i + 1)) =
        psDegSum S.adj (S.nonterminals.take i) + (S.adj.getD S.nonterminals[i] []).length := by
      unfold psDegSum
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have hdeg_le :
        psDegSum S.adj (S.nonterminals.take (i + 1)) ≤ psDegSum S.adj S.nonterminals := by
      unfold psDegSum
      conv_rhs =>
        rw [← List.take_append_drop (i + 1) S.nonterminals, List.map_append, List.sum_append]
      omega
    obtain ⟨y, hy, hySt, hyN, hyOff, hyEdge, hyK, hyPsP, hyPsL, hyOutP, hyOne, hyZero,
      hyPred, hyFr⟩ := ih (i + 1) d₃ (by omega) h3St h3N h3Off h3Edge h3K h3PsP h3PsL h3OutP
      h3One h3Zero h3Idx
      (hcsr.frame (fun u hu => h3Fr _ (Or.inl (by omega)))
        (fun q hq => h3Fr _ (Or.inl (by rw [numEdges_eq_edgeCount] at hq; omega))))
      (hps_mem.frame fun q _ hq => h3Fr q (Or.inl (by omega)))
      (fun u hu => by convert h3Pred u hu)
    exact ⟨y, (ExecWithin.loop_iter hc h123 hy).mono (by omega),
      hySt, hyN, hyOff, hyEdge, hyK, hyPsP, hyPsL, hyOutP, hyOne, hyZero, hyPred,
      fun a ha => (hyFr a ha).trans (h3Fr a ha)⟩

open Classical in
/-- Postcondition of `markPredCode`: header registers and `S.nonterminals` are preserved,
`hasPred` is populated at `fr + |ps|`, and memory outside is framed/zero. -/
structure MarkPredPost (st fr : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ)
    (y : Data 20) : Prop where
  /-- State pointer register `hiSt` is preserved. -/
  st_eq : y.regs hiSt = st
  /-- Vertex count register `hiN` holds `S.adj.length`. -/
  n_eq : y.regs hiN = S.adj.length
  /-- CSR offset pointer register `hiOff` holds `offBase st n`. -/
  off_eq : y.regs hiOff = offBase st S.adj.length
  /-- CSR edge pointer register `hiEdge` holds `edgeBase st n`. -/
  edge_eq : y.regs hiEdge = edgeBase st S.adj.length
  /-- Terminal count register `hiK` holds `S.terminals.length`. -/
  k_eq : y.regs hiK = S.terminals.length
  /-- Non-terminals pointer register `hiPsPtr` equals `fr`. -/
  psPtr_eq : y.regs hiPsPtr = fr
  /-- Non-terminals length register `hiPsLen` equals `S.nonterminals.length`. -/
  psLen_eq : y.regs hiPsLen = S.nonterminals.length
  /-- Output `hasPred` pointer register `hiOutPtr` equals `fr + S.nonterminals.length`. -/
  outPtr_eq : y.regs hiOutPtr = fr + S.nonterminals.length
  /-- Constant register `hiOne` equals `1`. -/
  one_eq : y.regs hiOne = 1
  /-- Constant register `hiZero` equals `0`. -/
  zero_eq : y.regs hiZero = 0
  /-- `S.nonterminals` remains stored at `fr`. -/
  holds_ps : Block.HoldsList fr S.nonterminals y.mem
  /-- `hasPred[u]` is `1` iff some `p ∈ S.nonterminals` has an arc to `u`. -/
  pred_eq : ∀ u < S.adj.length, y.mem (fr + S.nonterminals.length + u) =
    if ∃ p ∈ S.nonterminals, u ∈ S.adj.getD p [] then 1 else 0
  /-- Memory strictly below `fr` is unchanged. -/
  frame_below : ∀ a < fr, y.mem a = mem₀ a
  /-- Memory at or above `fr + S.nonterminals.length + S.adj.length` is zero. -/
  zero_above : ∀ a, fr + S.nonterminals.length + S.adj.length ≤ a → y.mem a = 0

open Classical in
/-- Specification of `markPredCode`: populates `hasPred[u]` at `[fr + |ps|, fr + |ps| + n)` in
`11 * |ps| + 7 * psDegSum + 4` instructions. -/
theorem markPredCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState}
    {mem₀ : ℕ → ℕ} {y₁ : Data 20}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hfit : fr + S.nonterminals.length + S.adj.length + 2 < 2 ^ w)
    (h1St : y₁.regs hiSt = st) (h1N : y₁.regs hiN = S.adj.length)
    (h1Off : y₁.regs hiOff = offBase st S.adj.length)
    (h1Edge : y₁.regs hiEdge = edgeBase st S.adj.length)
    (h1K : y₁.regs hiK = S.terminals.length) (h1PsP : y₁.regs hiPsPtr = fr)
    (h1PsL : y₁.regs hiPsLen = S.nonterminals.length)
    (h1One : y₁.regs hiOne = 1) (h1Zero : y₁.regs hiZero = 0)
    (h1PsH : Block.HoldsList fr S.nonterminals y₁.mem)
    (h1Fr : ∀ a < fr, y₁.mem a = mem₀ a)
    (h1ZeroM : ∀ a, fr + S.nonterminals.length ≤ a → y₁.mem a = 0) :
    ∃ y₂, ExecWithin w markPredCode y₁ y₂
        (11 * S.nonterminals.length + 7 * psDegSum S.adj S.nonterminals + 4) ∧
      MarkPredPost st fr S mem₀ y₂ := by
  set predPtr := fr + S.nonterminals.length
  have hse := hstate.state_end_le; have hcapE := hstate.edges_le_cap
  rw [numEdges_eq_edgeCount] at hcapE
  have hpreB : ∃ y₂₀, ExecWithin (B := .standard) w ram[hiOutPtr ← hiPsPtr + hiPsLen; hiIdx ← #0]
      y₁ y₂₀ 2 ∧
      y₂₀.regs hiSt = st ∧ y₂₀.regs hiN = S.adj.length ∧
      y₂₀.regs hiOff = offBase st S.adj.length ∧ y₂₀.regs hiEdge = edgeBase st S.adj.length ∧
      y₂₀.regs hiK = S.terminals.length ∧ y₂₀.regs hiPsPtr = fr ∧
      y₂₀.regs hiPsLen = S.nonterminals.length ∧ y₂₀.regs hiOutPtr = predPtr ∧
      y₂₀.regs hiOne = 1 ∧ y₂₀.regs hiZero = 0 ∧ y₂₀.regs hiIdx = 0 ∧ y₂₀.mem = y₁.mem := by
    have hf0 : Fits w 0 := fits_iff.mpr (by omega)
    have hfP : Fits w predPtr := fits_iff.mpr (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [h1PsP, h1PsL, hf0, hfP]
    exact ⟨by wram_simp [h1St], by wram_simp [h1N], by wram_simp [h1Off], by wram_simp [h1Edge],
      by wram_simp [h1K], by wram_simp [h1PsP], by wram_simp [h1PsL], by wram_simp [predPtr],
      by wram_simp [h1One], by wram_simp [h1Zero], by wram_simp, by wram_simp⟩
  obtain ⟨y₂₀, h2a, h20St, h20N, h20Off, h20Edge, h20K, h20PsP, h20PsL, h20OutP,
    h20One, h20Zero, h20Idx, h20Mem⟩ := hpreB
  have h1_csr : HoldsCSR y₁.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj :=
    hstate.csr.frame (fun u hu => h1Fr _ (by dsimp only [offBase, stateEnd] at hse ⊢; omega))
      (fun q hq => h1Fr _ (by rw [numEdges_eq_edgeCount] at hq
                              dsimp only [edgeBase, stateEnd] at hse ⊢; omega))
  obtain ⟨y₂, h2b, h2St, h2N, h2Off, h2Edge, h2K, h2PsP, h2PsL, h2OutP, h2One, h2Zero,
    h2Pred, h2Fr⟩ := markPredOuter_spec (w := w) hwf
      (by dsimp only [offBase, stateEnd, predPtr] at hse ⊢; omega)
      (by dsimp only [edgeBase, stateEnd, predPtr] at hse ⊢; omega)
      (by dsimp only [predPtr]; omega) (by dsimp only [predPtr]; omega)
      S.nonterminals.length 0 y₂₀ (zero_add _) h20St h20N h20Off h20Edge h20K h20PsP h20PsL
      h20OutP h20One h20Zero h20Idx (h20Mem ▸ h1_csr) (h20Mem ▸ h1PsH)
      (fun u _ => by
        rw [List.take_zero, h20Mem]
        have hz : y₁.mem (predPtr + u) = 0 := h1ZeroM _ (by dsimp only [predPtr]; omega)
        simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte, hz])
  have hdeg0 : psDegSum S.adj (S.nonterminals.take 0) = 0 := rfl
  rw [hdeg0, Nat.sub_zero] at h2b
  exact ⟨y₂, (h2a.seq h2b).mono (by omega), ⟨h2St, h2N, h2Off, h2Edge, h2K, h2PsP, h2PsL, h2OutP,
    h2One, h2Zero,
    h1PsH.frame (fun a _ ha2 =>
      (h2Fr a (Or.inl (by dsimp only [predPtr]; omega))).trans (congrFun h20Mem a)),
    fun u hu => by convert h2Pred u hu,
    fun a ha =>
      ((h2Fr a (Or.inl (by dsimp only [predPtr]; omega))).trans (congrFun h20Mem a)).trans
        (h1Fr a ha),
    fun a ha => by
      rw [h2Fr a (Or.inr (by dsimp only [predPtr]; omega)), h20Mem]
      exact h1ZeroM a (by omega)⟩⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
