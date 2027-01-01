/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Matching.HallOps
public import Papers.arxiv_2608_30945.RAM.Matching.Routine

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Inner loop and register layout for the Hall-deficient set routine

Defines the register layout (`hallRegs`, `HallReg`), register embeddings (`initMap`, `matchMap`,
`candMap`, `copyMap`), and inner-loop subroutines (`hallLoadMatchArgsCode`,
`hallSaveMatchResCode`, `hallInnerCallPartCode`, `hallInnerStepCode`) for
`hallDeficientSetCode` (`RAM/Matching/HallLoop.lean`), together with the shared loop invariant
`HallLoopInv` and the inner-loop specification `hallInnerLoop_spec`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Cslib.WordRAM MinCostFlow Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Register layout and embeddings -/

/-- Total registers used by `hallDeficientSetCode F`: `24` control/init registers plus the
`matchRoutineRegs F` registers of `matchingRoutineCSR F`. -/
@[expose] def hallRegs (F : FlowOracle) : ℕ :=
  24 + matchRoutineRegs F

namespace HallReg

variable (F : FlowOracle)

/-- State pointer `st` (preserved). -/
abbrev hSt : Fin (hallRegs F) := ⟨0, by unfold hallRegs; omega⟩
/-- Vertex count `n = S.adj.length`. -/
abbrev hN : Fin (hallRegs F) := ⟨1, by unfold hallRegs; omega⟩
/-- CSR offset pointer. -/
abbrev hOff : Fin (hallRegs F) := ⟨2, by unfold hallRegs; omega⟩
/-- CSR edge pointer. -/
abbrev hEdge : Fin (hallRegs F) := ⟨3, by unfold hallRegs; omega⟩
/-- Terminal count `k = S.terminals.length`. -/
abbrev hK : Fin (hallRegs F) := ⟨4, by unfold hallRegs; omega⟩
/-- Pre-terminal list `ps = S.nonterminals` base pointer. -/
abbrev hPsPtr : Fin (hallRegs F) := ⟨5, by unfold hallRegs; omega⟩
/-- Pre-terminal count `S.nonterminals.length`. -/
abbrev hPsLen : Fin (hallRegs F) := ⟨6, by unfold hallRegs; omega⟩
/-- Current candidate set `curD` base pointer. -/
abbrev hCurPtr : Fin (hallRegs F) := ⟨7, by unfold hallRegs; omega⟩
/-- Current candidate set length `curD.length`. -/
abbrev hDLen : Fin (hallRegs F) := ⟨8, by unfold hallRegs; omega⟩
/-- Scratch buffer `candD` for `curD.eraseIdx i`. -/
abbrev hCandPtr : Fin (hallRegs F) := ⟨9, by unfold hallRegs; omega⟩
/-- Singleton flag from `hallInitCode` (`1` iff singleton found). -/
abbrev hFoundSingle : Fin (hallRegs F) := ⟨10, by unfold hallRegs; omega⟩
/-- Output array pointer for `D = S.hallDeficientSetWith (ramMatchingOracle F)`. -/
abbrev hOutPtr : Fin (hallRegs F) := ⟨11, by unfold hallRegs; omega⟩
/-- Output array length `D.length`. -/
abbrev hOutLen : Fin (hallRegs F) := ⟨12, by unfold hallRegs; omega⟩
/-- Frontier address (input `fr`, updated to `fr'`). -/
abbrev hFr : Fin (hallRegs F) := ⟨13, by unfold hallRegs; omega⟩
/-- Constant `1`. -/
abbrev hOne : Fin (hallRegs F) := ⟨14, by unfold hallRegs; omega⟩
/-- Constant `0`. -/
abbrev hZero : Fin (hallRegs F) := ⟨15, by unfold hallRegs; omega⟩
/-- Inner loop index `i`. -/
abbrev hIdx : Fin (hallRegs F) := ⟨16, by unfold hallRegs; omega⟩
/-- Scratch register A. -/
abbrev hA : Fin (hallRegs F) := ⟨17, by unfold hallRegs; omega⟩
/-- Scratch register B. -/
abbrev hB : Fin (hallRegs F) := ⟨18, by unfold hallRegs; omega⟩
/-- Scratch register C. -/
abbrev hC : Fin (hallRegs F) := ⟨19, by unfold hallRegs; omega⟩
/-- Outer loop round counter. -/
abbrev hRound : Fin (hallRegs F) := ⟨20, by unfold hallRegs; omega⟩
/-- Outer loop changed flag (`1` if `curD` shrank in the current round). -/
abbrev hChanged : Fin (hallRegs F) := ⟨21, by unfold hallRegs; omega⟩
/-- Candidate length `curD.length - 1`. -/
abbrev hCandLen : Fin (hallRegs F) := ⟨22, by unfold hallRegs; omega⟩
/-- Matching routine result flag (`1` iff saturating matching found). -/
abbrev hMatchFound : Fin (hallRegs F) := ⟨23, by unfold hallRegs; omega⟩

/-- Embed the `20` registers of `hallInitCode` into `0..19` of `hallRegs F`. -/
@[expose] def initMap (i : Fin 20) : Fin (hallRegs F) :=
  ⟨i.val, by unfold hallRegs; omega⟩

/-- Embed the `matchRoutineRegs F` registers of `matchingRoutineCSR F` into `24..`. -/
@[expose] def matchMap (i : Fin (matchRoutineRegs F)) : Fin (hallRegs F) :=
  ⟨24 + i.val, by unfold hallRegs; omega⟩

/-- Embed the `9` registers of `buildCandCode` into `hallRegs F`, using dead scratch registers so
all outer-loop state registers stay untouched. -/
@[expose] def candMap (i : Fin 9) : Fin (hallRegs F) :=
  match i.val with
  | 0 => hCurPtr F
  | 1 => hDLen F
  | 2 => hIdx F
  | 3 => hCandPtr F
  | 4 => hA F
  | 5 => hB F
  | 6 => hC F
  | 7 => hOutPtr F
  | _ => hOutLen F

/-- Embed the `8` registers of `copyArrayCode` into `hallRegs F`, copying `candD` into `curD`. -/
@[expose] def copyMap (i : Fin 8) : Fin (hallRegs F) :=
  match i.val with
  | 0 => hCandPtr F
  | 1 => hCurPtr F
  | 2 => hCandLen F
  | 3 => hA F
  | 4 => hB F
  | 5 => hC F
  | 6 => hOutPtr F
  | _ => hOutLen F

/-- `initMap F` is injective. -/
theorem initMap_injective : Function.Injective (initMap F) := fun _ _ h =>
  Fin.ext (by simpa only [initMap, Fin.mk.injEq] using h)

/-- `matchMap F` is injective. -/
theorem matchMap_injective : Function.Injective (matchMap F) := fun _ _ h =>
  Fin.ext (by
    have hval : 24 + _ = 24 + _ := congrArg Fin.val h
    omega)

/-- `candMap F` is injective. -/
theorem candMap_injective : Function.Injective (candMap F) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hval := congrArg Fin.val hab
  interval_cases a <;> interval_cases b <;>
    simp only [candMap, Fin.mk.injEq] at hval ⊢ <;> omega

/-- `copyMap F` is injective. -/
theorem copyMap_injective : Function.Injective (copyMap F) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hval := congrArg Fin.val hab
  interval_cases a <;> interval_cases b <;>
    simp only [copyMap, Fin.mk.injEq] at hval ⊢ <;> omega

end HallReg

open HallReg

/-! ## Inner-loop code definitions -/

/-- Copy the 8 input arguments (`n, off, edge, psPtr, psLen, candPtr, candLen, fr`) into the
register slice of `matchingRoutineCSR F`. -/
@[expose] def hallLoadMatchArgsCode (F : FlowOracle) : Code .standard (hallRegs F) :=
  .seq (.op (.copy (matchMap F (MatchRoutineReg.mrN F)) (hN F)))
    (.seq (.op (.copy (matchMap F (MatchRoutineReg.mrOff F)) (hOff F)))
      (.seq (.op (.copy (matchMap F (MatchRoutineReg.mrEdge F)) (hEdge F)))
        (.seq (.op (.copy (matchMap F (MatchRoutineReg.mrPsPtr F)) (hPsPtr F)))
          (.seq (.op (.copy (matchMap F (MatchRoutineReg.mrPsLen F)) (hPsLen F)))
            (.seq (.op (.copy (matchMap F (MatchRoutineReg.mrTsPtr F)) (hCandPtr F)))
              (.seq (.op (.copy (matchMap F (MatchRoutineReg.mrTsLen F)) (hCandLen F)))
                (.op (.copy (matchMap F (MatchRoutineReg.mrFr F)) (hFr F)))))))))

/-- Copy the updated frontier and `mrFound` result back from `matchingRoutineCSR F`. -/
@[expose] def hallSaveMatchResCode (F : FlowOracle) : Code .standard (hallRegs F) :=
  .seq (.op (.copy (hFr F) (matchMap F (MatchRoutineReg.mrFr F))))
    (.op (.copy (hMatchFound F) (matchMap F (MatchRoutineReg.mrFound F))))

/-- First half of one inner-loop iteration: build `D.eraseIdx i`, run `matchingRoutineCSR F`, and
save the updated frontier and `hMatchFound`. -/
@[expose] def hallInnerCallPartCode (F : FlowOracle) : Code .standard (hallRegs F) :=
  .seq (buildCandCode.rename (candMap F))
    (.seq (.op (.bin .sub (hCandLen F) (hDLen F) (hOne F)))
      (.seq (hallLoadMatchArgsCode F)
        (.seq ((matchingRoutineCSR F).rename (matchMap F))
          (hallSaveMatchResCode F))))

/-- One inner-loop iteration: test `D.eraseIdx i`; if deficient, replace `D` with `D.eraseIdx i`,
set `hChanged ← 1`, and exit the inner loop; otherwise advance `i`. -/
@[expose] def hallInnerStepCode (F : FlowOracle) : Code .standard (hallRegs F) :=
  .seq (hallInnerCallPartCode F)
    (.branch (.eq (hMatchFound F) (hZero F))
      (.seq (copyArrayCode.rename (copyMap F))
        (.seq (.op (.copy (hDLen F) (hCandLen F)))
          (.seq (.op (.const (hChanged F) 1))
            (.op (.copy (hIdx F) (hDLen F))))))
      (.op (.bin .add (hIdx F) (hIdx F) (hOne F))))

/-! ## Loop invariant and cost helpers -/

/-- Setting register `r₁` leaves any register `r₂` with a different index unchanged. -/
theorem hallSetRegs_of_val_ne {n : ℕ} (d : Data n) (r₁ r₂ : Fin n) (v : ℕ)
    (h : r₂.val ≠ r₁.val) : (d.set r₁ v).regs r₂ = d.regs r₂ := by
  rw [Data.set_regs, Function.update_of_ne (Fin.ne_of_val_ne h)]

/-- Flow-call cost contribution of one matching flow instance `I`. -/
noncomputable def hallFlowCost (F : FlowOracle) (I : MinCostFlow.Instance) : ℝ :=
  (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1)

/-- Defining equation for `hallFlowCost`. -/
theorem hallFlowCost_eq (F : FlowOracle) (I : MinCostFlow.Instance) :
    hallFlowCost F I = (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
  unfold hallFlowCost; rfl

/-- Loop invariant shared by the inner and outer shrinking loops once no singleton exists. -/
structure HallLoopInv (F : FlowOracle) (st fr winMax usedCalls : ℕ)
    (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ) (D : List ℕ) (d : Data (hallRegs F)) : Prop where
  /-- State pointer register holds `st`. -/
  st_eq : d.regs (hSt F) = st
  /-- Vertex count register holds `S.adj.length`. -/
  n_eq : d.regs (hN F) = S.adj.length
  /-- CSR offset register holds `offBase st S.adj.length`. -/
  off_eq : d.regs (hOff F) = offBase st S.adj.length
  /-- CSR edge register holds `edgeBase st S.adj.length`. -/
  edge_eq : d.regs (hEdge F) = edgeBase st S.adj.length
  /-- Terminal count register holds `S.terminals.length`. -/
  k_eq : d.regs (hK F) = S.terminals.length
  /-- Pre-terminal list base pointer holds `fr`. -/
  psPtr_eq : d.regs (hPsPtr F) = fr
  /-- Pre-terminal count register holds `S.nonterminals.length`. -/
  psLen_eq : d.regs (hPsLen F) = S.nonterminals.length
  /-- Current candidate list base pointer holds `fr + |ps| + n`. -/
  curPtr_eq : d.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length
  /-- Current candidate list length register holds `D.length`. -/
  dLen_eq : d.regs (hDLen F) = D.length
  /-- Scratch candidate buffer pointer holds `fr + |ps| + n + k`. -/
  candPtr_eq : d.regs (hCandPtr F) =
    fr + S.nonterminals.length + S.adj.length + S.terminals.length
  /-- Constant register `hOne` holds `1`. -/
  one_eq : d.regs (hOne F) = 1
  /-- Constant register `hZero` holds `0`. -/
  zero_eq : d.regs (hZero F) = 0
  /-- Frontier lies at or above the end of the scratch candidate buffer. -/
  fr_ge : fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length ≤ d.regs (hFr F)
  /-- Frontier has grown by at most `usedCalls * winMax` beyond the initial workspace. -/
  fr_le : d.regs (hFr F) ≤
    fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length + usedCalls * winMax
  /-- Memory at `fr` holds `S.nonterminals`. -/
  holds_ps : Block.HoldsList fr S.nonterminals d.mem
  /-- Memory at `curPtr` holds the current candidate list `D`. -/
  holds_d : Block.HoldsList (fr + S.nonterminals.length + S.adj.length) D d.mem
  /-- Memory strictly below `fr` agrees with `mem₀`. -/
  frame_below : ∀ a < fr, d.mem a = mem₀ a
  /-- Memory at or above the current frontier is `0`. -/
  zero_above : ∀ a, d.regs (hFr F) ≤ a → d.mem a = 0
  /-- The current candidate list `D` has no duplicates. -/
  d_nodup : D.Nodup
  /-- Every element of `D` belongs to `S.terminals`. -/
  d_sub : ∀ t ∈ D, t ∈ S.terminals
  /-- The length of `D` is at most `S.terminals.length`. -/
  dLen_le : D.length ≤ S.terminals.length

/-- `HallLoopInv` is preserved when memory and the invariant registers `0..9, 13..15` are
unchanged. -/
theorem HallLoopInv.of_regs_mem_eq {F : FlowOracle} {st fr winMax usedCalls : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ} {d₁ d₂ : Data (hallRegs F)}
    (h : HallLoopInv F st fr winMax usedCalls S mem₀ D d₁)
    (hregs : ∀ r : Fin (hallRegs F), (r.val ≤ 9 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15) →
      d₂.regs r = d₁.regs r)
    (hmem : d₂.mem = d₁.mem) :
    HallLoopInv F st fr winMax usedCalls S mem₀ D d₂ :=
  { st_eq := (hregs _ (by dsimp only; omega)).trans h.st_eq
    n_eq := (hregs _ (by dsimp only; omega)).trans h.n_eq
    off_eq := (hregs _ (by dsimp only; omega)).trans h.off_eq
    edge_eq := (hregs _ (by dsimp only; omega)).trans h.edge_eq
    k_eq := (hregs _ (by dsimp only; omega)).trans h.k_eq
    psPtr_eq := (hregs _ (by dsimp only; omega)).trans h.psPtr_eq
    psLen_eq := (hregs _ (by dsimp only; omega)).trans h.psLen_eq
    curPtr_eq := (hregs _ (by dsimp only; omega)).trans h.curPtr_eq
    dLen_eq := (hregs _ (by dsimp only; omega)).trans h.dLen_eq
    candPtr_eq := (hregs _ (by dsimp only; omega)).trans h.candPtr_eq
    one_eq := (hregs _ (by dsimp only; omega)).trans h.one_eq
    zero_eq := (hregs _ (by dsimp only; omega)).trans h.zero_eq
    fr_ge := (hregs (hFr F) (by dsimp only; omega)).symm ▸ h.fr_ge
    fr_le := (hregs (hFr F) (by dsimp only; omega)).symm ▸ h.fr_le
    holds_ps := hmem.symm ▸ h.holds_ps
    holds_d := hmem.symm ▸ h.holds_d
    frame_below := fun a ha => (congrFun hmem a).trans (h.frame_below a ha)
    zero_above := fun a ha => (congrFun hmem a).trans
      (h.zero_above a ((hregs (hFr F) (by dsimp only; omega)) ▸ ha))
    d_nodup := h.d_nodup
    d_sub := h.d_sub
    dLen_le := h.dLen_le }

/-! ## Inner-loop step and loop verification -/

/-- `hallLoadMatchArgsCode F` copies the 8 matching-routine arguments into `matchMap` in 8
instructions without altering memory or registers below `24`. -/
private theorem hallLoadMatchArgsCode_spec (F : FlowOracle) {W : ℕ} (x : Data (hallRegs F)) :
    ∃ y, ExecWithin W (hallLoadMatchArgsCode F) x y 8 ∧
      y.mem = x.mem ∧
      (∀ r : Fin (hallRegs F), r.val < 24 → y.regs r = x.regs r) ∧
      y.regs (matchMap F (MatchRoutineReg.mrN F)) = x.regs (hN F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrOff F)) = x.regs (hOff F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrEdge F)) = x.regs (hEdge F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrPsPtr F)) = x.regs (hPsPtr F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrPsLen F)) = x.regs (hPsLen F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrTsPtr F)) = x.regs (hCandPtr F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrTsLen F)) = x.regs (hCandLen F) ∧
      y.regs (matchMap F (MatchRoutineReg.mrFr F)) = x.regs (hFr F) := by
  let x1 := x.set (matchMap F (MatchRoutineReg.mrN F)) (x.regs (hN F))
  let x2 := x1.set (matchMap F (MatchRoutineReg.mrOff F)) (x1.regs (hOff F))
  let x3 := x2.set (matchMap F (MatchRoutineReg.mrEdge F)) (x2.regs (hEdge F))
  let x4 := x3.set (matchMap F (MatchRoutineReg.mrPsPtr F)) (x3.regs (hPsPtr F))
  let x5 := x4.set (matchMap F (MatchRoutineReg.mrPsLen F)) (x4.regs (hPsLen F))
  let x6 := x5.set (matchMap F (MatchRoutineReg.mrTsPtr F)) (x5.regs (hCandPtr F))
  let x7 := x6.set (matchMap F (MatchRoutineReg.mrTsLen F)) (x6.regs (hCandLen F))
  let x8 := x7.set (matchMap F (MatchRoutineReg.mrFr F)) (x7.regs (hFr F))
  have hex : ExecWithin (B := .standard) W (hallLoadMatchArgsCode F) x x8 8 :=
    ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq ExecWithin.copy))))))
  have hlow : ∀ (d : Data (hallRegs F)) (m : Fin (matchRoutineRegs F)) (v : ℕ)
      (r : Fin (hallRegs F)), r.val < 24 → (d.set (matchMap F m) v).regs r = d.regs r := fun _ _ _ _
    hr => hallSetRegs_of_val_ne _ _ _ _ (by dsimp only [matchMap]; omega)
  have hlow8 : ∀ r : Fin (hallRegs F), r.val < 24 → x8.regs r = x.regs r := fun r hr => by
    simp only [x8, x7, x6, x5, x4, x3, x2, x1, hlow _ _ _ r hr]
  have hstep : ∀ (d : Data (hallRegs F)) (m₁ m₂ : Fin (matchRoutineRegs F)) (v : ℕ),
      m₁.val ≠ m₂.val →
        (d.set (matchMap F m₂) v).regs (matchMap F m₁) = d.regs (matchMap F m₁) := fun _ _ _ _ h =>
    hallSetRegs_of_val_ne _ _ _ _ (by dsimp only [matchMap]; omega)
  have hself : ∀ (d : Data (hallRegs F)) (m : Fin (matchRoutineRegs F)) (v : ℕ),
      (d.set (matchMap F m) v).regs (matchMap F m) = v := fun _ _ _ => by
    simp only [Data.set_regs, Function.update_self]
  refine ⟨x8, hex, rfl, hlow8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat (first
      | rw [hself]
      | rw [hstep _ _ _ _ (by dsimp only; omega)]
      | rw [hlow _ _ _ _ (by dsimp only; omega)])

/-- `hallSaveMatchResCode F` copies `mrFr` and `mrFound` back into `hFr` and `hMatchFound`. -/
private theorem hallSaveMatchResCode_spec (F : FlowOracle) {W : ℕ} (x : Data (hallRegs F)) :
    ∃ y, ExecWithin W (hallSaveMatchResCode F) x y 2 ∧
      y.mem = x.mem ∧
      y.regs (hFr F) = x.regs (matchMap F (MatchRoutineReg.mrFr F)) ∧
      y.regs (hMatchFound F) = x.regs (matchMap F (MatchRoutineReg.mrFound F)) ∧
      (∀ r : Fin (hallRegs F), r ≠ hFr F → r ≠ hMatchFound F → y.regs r = x.regs r) := by
  let x1 := x.set (hFr F) (x.regs (matchMap F (MatchRoutineReg.mrFr F)))
  let x2 := x1.set (hMatchFound F) (x1.regs (matchMap F (MatchRoutineReg.mrFound F)))
  have hex : ExecWithin (B := .standard) W (hallSaveMatchResCode F) x x2 2 :=
    ExecWithin.copy.seq ExecWithin.copy
  refine ⟨x2, hex, rfl, ?_, ?_, ?_⟩
  · rw [Data.set_regs,
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega) : hFr F ≠ hMatchFound F),
      Data.set_regs, Function.update_self]
  · rw [Data.set_regs, Function.update_self, Data.set_regs,
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [matchMap]; omega))]
  · intro r hr1 hr2
    simp only [x2, x1, Data.set_regs, Function.update_of_ne hr2, Function.update_of_ne hr1]

/-- Steps 1–2 of `hallInnerCallPartCode`: builds `D' = D.eraseIdx i` into the candidate buffer
and stores `D'.length` into `hCandLen`. -/
private theorem hallInnerCall_build (F : FlowOracle)
    {W st fr winMax usedCalls i : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    {x : Data (hallRegs F)} (hwf : StateWellFormed S)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x)
    (hxIdx : x.regs (hIdx F) = i) (hi : i < D.length) :
    let D' := D.eraseIdx i
    ∃ y1 y2,
      ExecWithin W (buildCandCode.rename (candMap F)) x y1 (10 * D.length + 5) ∧
      ExecWithin W (.op (.bin .sub (hCandLen F) (hDLen F) (hOne F))) y1 y2 1 ∧
      y2.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length ∧
      y2.regs (hDLen F) = D.length ∧ y2.regs (hIdx F) = i ∧
      y2.regs (hCandPtr F) = fr + S.nonterminals.length + S.adj.length + S.terminals.length ∧
      y2.regs (hCandLen F) = D'.length ∧
      (∀ r' : Fin (hallRegs F),
        (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20 ∨ r'.val = 21) →
          y2.regs r' = x.regs r') ∧
      Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length) D' y2.mem ∧
      (∀ a, a < fr + S.nonterminals.length + S.adj.length + S.terminals.length ∨
        fr + S.nonterminals.length + S.adj.length + S.terminals.length + (D.length - 1) ≤ a →
          y2.mem a = x.mem a) := by
  intro D'
  have hps_le : S.nonterminals.length ≤ S.adj.length := nonterminals_length_le hwf
  have hk_le_n : S.terminals.length ≤ S.adj.length := hwf.terminals_length_le
  have hD'_len : D'.length = D.length - 1 := List.length_eraseIdx_of_lt hi
  have hbc_fit : max ((fr + S.nonterminals.length + S.adj.length) + D.length)
      ((fr + S.nonterminals.length + S.adj.length + S.terminals.length) + D.length) + 1 <
      2 ^ W := by have := hinv.dLen_le; omega
  obtain ⟨y1, h1, h1mem, h1regs⟩ := ExecWithin.rename_post (candMap_injective F)
    (Q := BuildCandPost (fr + S.nonterminals.length + S.adj.length)
      (fr + S.nonterminals.length + S.adj.length + S.terminals.length) i D x.mem)
    (buildCandCode_spec (w := W) (x := x.comap (candMap F))
      (by simp only [Data.comap_regs, candMap]; exact hinv.curPtr_eq)
      (by simp only [Data.comap_regs, candMap]; exact hinv.dLen_eq)
      (by simp only [Data.comap_regs, candMap]; exact hxIdx)
      (by simp only [Data.comap_regs, candMap]; exact hinv.candPtr_eq)
      hi hinv.holds_d (Or.inl (by have := hinv.dLen_le; omega)) hbc_fit)
  obtain ⟨h1Cur, h1DLen, h1Skip, h1Cand, h1CandH, h1Fr⟩ := h1mem
  simp only [Data.comap_mem] at h1CandH h1Fr
  have h1keep : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20 ∨ r'.val = 21) →
      y1.regs r' = x.regs r' := fun r' hr' => h1regs r' fun j hj => by
    have hval := congrArg Fin.val hj; fin_cases j <;> simp only [candMap] at hval <;> omega
  have h1DLen' : y1.regs (hDLen F) = D.length := h1DLen
  have h1One' : y1.regs (hOne F) = 1 := (h1keep _ (by dsimp only; omega)).trans hinv.one_eq
  let y2 := y1.set (hCandLen F) (D.length - 1)
  have h2 : ExecWithin (B := .standard) W (.op (.bin .sub (hCandLen F) (hDLen F) (hOne F)))
      y1 y2 1 := by
    have hf : Fits W (D.length - 1) := fits_iff.mpr (by have := hinv.dLen_le; omega)
    simpa only [y2, BinOp.eval, h1DLen', h1One'] using
      ExecWithin.bin (w := W) (f := .sub) (d := hCandLen F) (i := hDLen F) (j := hOne F)
        (x := y1) (by simpa only [BinOp.eval, h1DLen', h1One'] using hf)
  have h2ne : ∀ r' : Fin (hallRegs F), r'.val ≠ 22 → y2.regs r' = y1.regs r' := fun r' hr' =>
    hallSetRegs_of_val_ne y1 (hCandLen F) r' _ hr'
  exact ⟨y1, y2, h1, h2, (h2ne _ (by dsimp only; omega)).trans h1Cur,
    (h2ne _ (by dsimp only; omega)).trans h1DLen, (h2ne _ (by dsimp only; omega)).trans h1Skip,
    (h2ne _ (by dsimp only; omega)).trans h1Cand,
    by simp only [y2, Data.set_regs, Function.update_self, hD'_len],
    fun r' hr' => (h2ne r' (by omega)).trans (h1keep r' hr'), h1CandH, h1Fr⟩

/-- Builds `HallLoopInv` after `matchingRoutineCSR` and `hallSaveMatchResCode` finish. -/
private theorem hallInnerCall_inv {F : FlowOracle} {st fr winMax usedCalls : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D D' : List ℕ} {x y2 y3 y4 y5 : Data (hallRegs F)}
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x)
    (hwin_le : matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (h2Cur : y2.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length)
    (h2DLen : y2.regs (hDLen F) = D.length)
    (h2Cand : y2.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (h2keep : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20 ∨ r'.val = 21) →
        y2.regs r' = x.regs r')
    (h3_below_cand : ∀ a < fr + S.nonterminals.length + S.adj.length + S.terminals.length,
      y3.mem a = x.mem a)
    (h3_ps : Block.HoldsList fr S.nonterminals y3.mem)
    (h4post : MatchRoutinePost F S.adj S.nonterminals D' (offBase st S.adj.length)
      (edgeBase st S.adj.length) fr
      (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
      (x.regs (hFr F)) y3.mem (y4.comap (matchMap F)))
    (h5Mem : y5.mem = y4.mem)
    (h5Fr : y5.regs (hFr F) = y4.regs (matchMap F (MatchRoutineReg.mrFr F)))
    (h5keep : ∀ r' : Fin (hallRegs F), r'.val < 24 → r'.val ≠ 13 → r'.val ≠ 23 →
      y5.regs r' = y2.regs r') :
    HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y5 := by
  have h5_below : ∀ a < x.regs (hFr F), y5.mem a = y3.mem a := fun a ha =>
    (congrFun h5Mem a).trans (h4post.frame_below a ha)
  have h5x : ∀ r' : Fin (hallRegs F), (r'.val ≤ 6 ∨ r'.val = 14 ∨ r'.val = 15) →
      y5.regs r' = x.regs r' := fun r' hr' =>
    (h5keep r' (by omega) (by omega) (by omega)).trans (h2keep r' (by omega))
  have h5_fr_le : y5.regs (hFr F) ≤
      fr + S.nonterminals.length + S.adj.length + 2 * S.terminals.length +
        (usedCalls + 1) * winMax := by
    have h1' := hinv.fr_le
    have h2' : y5.regs (hFr F) ≤ x.regs (hFr F) + matchingFrontierDelta F S.adj S.nonterminals D' :=
      h5Fr ▸ h4post.fr_le
    have hadd : usedCalls * winMax + winMax = (usedCalls + 1) * winMax := by ring
    omega
  exact
    { st_eq := (h5x _ (by dsimp only; omega)).trans hinv.st_eq
      n_eq := (h5x _ (by dsimp only; omega)).trans hinv.n_eq
      off_eq := (h5x _ (by dsimp only; omega)).trans hinv.off_eq
      edge_eq := (h5x _ (by dsimp only; omega)).trans hinv.edge_eq
      k_eq := (h5x _ (by dsimp only; omega)).trans hinv.k_eq
      psPtr_eq := (h5x _ (by dsimp only; omega)).trans hinv.psPtr_eq
      psLen_eq := (h5x _ (by dsimp only; omega)).trans hinv.psLen_eq
      curPtr_eq := (h5keep _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans h2Cur
      dLen_eq := (h5keep _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans h2DLen
      candPtr_eq := (h5keep _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans h2Cand
      one_eq := (h5x _ (by dsimp only; omega)).trans hinv.one_eq
      zero_eq := (h5x _ (by dsimp only; omega)).trans hinv.zero_eq
      fr_ge := le_trans hinv.fr_ge (h5Fr ▸ h4post.fr_ge)
      fr_le := h5_fr_le
      holds_ps := h3_ps.frame fun a _ ha2 => h5_below a (by have := hinv.fr_ge; omega)
      holds_d := hinv.holds_d.frame fun a _ ha2 => by
        rw [h5_below a (by have := hinv.fr_ge; have := hinv.dLen_le; omega)]
        exact h3_below_cand a (by have := hinv.dLen_le; omega)
      frame_below := fun a ha => by
        rw [h5_below a (by have := hinv.fr_ge; omega), h3_below_cand a (by omega)]
        exact hinv.frame_below a ha
      zero_above := fun a ha => by
        rw [h5Mem]; exact h4post.zero_above a (by rw [Data.comap_regs, ← h5Fr]; exact ha)
      d_nodup := hinv.d_nodup
      d_sub := hinv.d_sub
      dLen_le := hinv.dLen_le }

/-- Helper: invokes `matchingRoutineCSR F` renamed via `matchMap F` on state `y3`. -/
private theorem hallInnerCall_run_match (F : FlowOracle)
    {W st ℓ capE fr winMax usedCalls i : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    {x y2 y3 : Data (hallRegs F)} (hwf : StateWellFormed S)
    (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin_le : matchingFrontierDelta F S.adj S.nonterminals (D.eraseIdx i) ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : (matchingFlowInstance S.adj S.nonterminals (D.eraseIdx i)).bitLength < 2 ^ W)
    (hcalls_lt : usedCalls + 1 ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hi : i < D.length)
    (h2Cand : y2.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (h2CandLen : y2.regs (hCandLen F) = (D.eraseIdx i).length)
    (h2keep : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20 ∨ r'.val = 21) →
        y2.regs r' = x.regs r')
    (h3_below : ∀ a < fr + S.nonterminals.length + S.adj.length + S.terminals.length,
      y3.mem a = x.mem a)
    (h3_above : ∀ a, x.regs (hFr F) ≤ a → y3.mem a = 0)
    (h3_ps : Block.HoldsList fr S.nonterminals y3.mem)
    (h3_cand : Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
      (D.eraseIdx i) y3.mem)
    (h3_regs : y3.regs (matchMap F (MatchRoutineReg.mrN F)) = y2.regs (hN F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrOff F)) = y2.regs (hOff F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrEdge F)) = y2.regs (hEdge F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrPsPtr F)) = y2.regs (hPsPtr F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrPsLen F)) = y2.regs (hPsLen F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrTsPtr F)) = y2.regs (hCandPtr F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrTsLen F)) = y2.regs (hCandLen F) ∧
      y3.regs (matchMap F (MatchRoutineReg.mrFr F)) = y2.regs (hFr F)) :
    let D' := D.eraseIdx i
    ∃ y4 T4, ExecWithin W ((matchingRoutineCSR F).rename (matchMap F)) y3 y4 T4 ∧
      MatchRoutinePost F S.adj S.nonterminals D' (offBase st S.adj.length)
        (edgeBase st S.adj.length) fr
        (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
        (x.regs (hFr F)) y3.mem (y4.comap (matchMap F)) ∧
      (∀ r' : Fin (hallRegs F), r'.val < 24 → y4.regs r' = y3.regs r') ∧
      (T4 : ℝ) ≤ (21 * S.adj.length + 87 * S.nonterminals.length +
        90 * psDegSum S.adj S.nonterminals + 85 * D'.length + 275 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') := by
  intro D'
  obtain ⟨h3N, h3Off, h3Edge, h3PsP, h3PsL, h3TsP, h3TsL, h3Fr⟩ := h3_regs
  have hps_le : S.nonterminals.length ≤ S.adj.length := nonterminals_length_le hwf
  have hk_le_n : S.terminals.length ≤ S.adj.length := hwf.terminals_length_le
  have hse := hstate.state_end_le; have hcapE := hstate.edges_le_cap
  rw [numEdges_eq_edgeCount] at hcapE
  have h3_csr : HoldsCSR y3.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj :=
    hstate.csr.frame
      (fun u hu => (h3_below _ (by dsimp only [offBase, stateEnd] at hse ⊢; omega)).trans
        (hinv.frame_below _ (by dsimp only [offBase, stateEnd] at hse ⊢; omega)))
      (fun q hq => (h3_below _ (by
          rw [numEdges_eq_edgeCount] at hq; dsimp only [edgeBase, stateEnd] at hse ⊢; omega)).trans
        (hinv.frame_below _ (by
          rw [numEdges_eq_edgeCount] at hq; dsimp only [edgeBase, stateEnd] at hse ⊢; omega)))
  have hfit_m : x.regs (hFr F) + matchingFrontierDelta F S.adj S.nonterminals D' < 2 ^ W := by
    have h1' := hinv.fr_le; have hmul := Nat.mul_le_mul_right winMax hcalls_lt
    have hadd : usedCalls * winMax + winMax = (usedCalls + 1) * winMax := by ring
    dsimp only [D']; omega
  obtain ⟨y4_sub, T4, h4_sub, h4_post, h4_time⟩ := matchingRoutineCSR_spec F (W := W)
    (x := y3.comap (matchMap F))
    ⟨by rw [Data.comap_regs, h3N, h2keep _ (by dsimp only; omega), hinv.n_eq],
     by rw [Data.comap_regs, h3Off, h2keep _ (by dsimp only; omega), hinv.off_eq],
     by rw [Data.comap_regs, h3Edge, h2keep _ (by dsimp only; omega), hinv.edge_eq],
     by rw [Data.comap_regs, h3PsP, h2keep _ (by dsimp only; omega), hinv.psPtr_eq],
     by rw [Data.comap_regs, h3PsL, h2keep _ (by dsimp only; omega), hinv.psLen_eq],
     by rw [Data.comap_regs, h3TsP, h2Cand],
     by rw [Data.comap_regs, h3TsL, h2CandLen],
     by rw [Data.comap_regs, h3Fr, h2keep _ (by dsimp only; omega)]⟩
    h3_csr h3_ps h3_cand (nonterminals_nodup hwf) (nonterminals_lt hwf)
    (fun t ht => hwf.terminals_lt t (hinv.d_sub t (List.mem_of_mem_eraseIdx ht))) hwf.adj_lt
    ⟨by have := hinv.fr_ge; dsimp only [offBase, stateEnd] at hse ⊢; omega,
     by have := hinv.fr_ge; dsimp only [edgeBase, stateEnd] at hse ⊢; omega,
     by have := hinv.fr_ge; omega,
     by have := hinv.fr_ge; have := hinv.dLen_le; rw [List.length_eraseIdx_of_lt hi]; omega⟩
    h3_above hfit_m hfit_bits
  obtain ⟨y4, h4, h4post, h4regs⟩ := ExecWithin.rename_post (matchMap_injective F)
    (Q := fun d => MatchRoutinePost F S.adj S.nonterminals D' (offBase st S.adj.length)
      (edgeBase st S.adj.length) fr
      (fr + S.nonterminals.length + S.adj.length + S.terminals.length) (x.regs (hFr F)) y3.mem d)
    ⟨y4_sub, h4_sub, h4_post⟩
  exact ⟨y4, T4, h4, h4post,
    fun r' hr' => h4regs r' fun j hj => by
      have := congrArg Fin.val hj; dsimp only [matchMap] at this; omega,
    by rw [hallFlowCost_eq]; exact h4_time⟩

/-- Steps 3–5 of `hallInnerCallPartCode`: loads matching arguments, invokes `matchingRoutineCSR F`,
and saves `hFr` and `hMatchFound`. -/
private theorem hallInnerCall_match (F : FlowOracle)
    {W st ℓ capE fr winMax usedCalls i : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    {x y2 : Data (hallRegs F)} (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (hcalls_lt : usedCalls + 1 ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hi : i < D.length)
    (h2Cur : y2.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length)
    (h2DLen : y2.regs (hDLen F) = D.length)
    (h2Cand : y2.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (h2CandLen : y2.regs (hCandLen F) = (D.eraseIdx i).length)
    (h2keep : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20 ∨ r'.val = 21) →
        y2.regs r' = x.regs r')
    (h2CandH : Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
      (D.eraseIdx i) y2.mem)
    (h2Fr : ∀ a, a < fr + S.nonterminals.length + S.adj.length + S.terminals.length ∨
      fr + S.nonterminals.length + S.adj.length + S.terminals.length + (D.length - 1) ≤ a →
        y2.mem a = x.mem a) :
    let D' := D.eraseIdx i
    ∃ y5 T4,
      ExecWithin W
        (.seq (hallLoadMatchArgsCode F)
          (.seq ((matchingRoutineCSR F).rename (matchMap F)) (hallSaveMatchResCode F)))
        y2 y5 (8 + (T4 + 2)) ∧
      HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y5 ∧
      (∀ r' : Fin (hallRegs F), r'.val < 24 → r'.val ≠ 13 → r'.val ≠ 23 →
        y5.regs r' = y2.regs r') ∧
      y5.regs (hMatchFound F) =
        (if (ramMatchingOracle F S.adj S.nonterminals D').isSome then 1 else 0) ∧
      Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length) D' y5.mem ∧
      (T4 : ℝ) ≤ (21 * S.adj.length + 87 * S.nonterminals.length +
        90 * psDegSum S.adj S.nonterminals + 85 * D'.length + 275 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') := by
  intro D'
  have hD'_nd : D'.Nodup := hinv.d_nodup.sublist (List.eraseIdx_sublist _ _)
  have hD'_sub : ∀ t ∈ D', t ∈ S.terminals := fun t ht =>
    hinv.d_sub t (List.mem_of_mem_eraseIdx ht)
  obtain ⟨y3, h3, h3Mem, h3Low, h3N, h3Off, h3Edge, h3PsP, h3PsL, h3TsP, h3TsL, h3Fr⟩ :=
    hallLoadMatchArgsCode_spec F (W := W) y2
  have h3_below : ∀ a < fr + S.nonterminals.length + S.adj.length + S.terminals.length,
      y3.mem a = x.mem a := fun a ha => (congrFun h3Mem a).trans (h2Fr a (Or.inl ha))
  have h3_above : ∀ a, x.regs (hFr F) ≤ a → y3.mem a = 0 := fun a ha => by
    rw [h3Mem, h2Fr a (Or.inr (by have := hinv.fr_ge; have := hinv.dLen_le; omega))]
    exact hinv.zero_above a ha
  have h3_ps : Block.HoldsList fr S.nonterminals y3.mem :=
    hinv.holds_ps.frame fun a _ ha2 => h3_below a (by omega)
  have h3_cand : Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
      D' y3.mem := h3Mem.symm ▸ h2CandH
  have hwin_le := hwin D' hD'_nd hD'_sub
  obtain ⟨y4, T4, h4, h4post, h4low, h4_time⟩ :=
    hallInnerCall_run_match F hwf hstate hwin_le hfit_mem (hfit_bits D' hD'_nd hD'_sub) hcalls_lt
      hinv hi h2Cand h2CandLen h2keep h3_below h3_above h3_ps h3_cand
      ⟨h3N, h3Off, h3Edge, h3PsP, h3PsL, h3TsP, h3TsL, h3Fr⟩
  obtain ⟨y5, h5, h5Mem, h5Fr, h5Found, h5Other⟩ := hallSaveMatchResCode_spec F (W := W) y4
  have h5keep : ∀ r' : Fin (hallRegs F), r'.val < 24 → r'.val ≠ 13 → r'.val ≠ 23 →
      y5.regs r' = y2.regs r' := fun r' h24 h13 h23 => by
    rw [h5Other r' (Fin.ne_of_val_ne h13) (Fin.ne_of_val_ne h23), h4low r' h24, h3Low r' h24]
  exact ⟨y5, T4, h3.seq (h4.seq h5),
    hallInnerCall_inv hinv hwin_le h2Cur h2DLen h2Cand h2keep h3_below h3_ps h4post h5Mem h5Fr
      h5keep,
    h5keep, h5Found.trans h4post.found_eq,
    h3_cand.frame fun a _ ha2 => (congrFun h5Mem a).trans
      (h4post.frame_below a (by
        have := hinv.fr_ge; have := hinv.dLen_le
        rw [List.length_eraseIdx_of_lt hi] at ha2; omega)),
    h4_time⟩

/-- First half of `hallInnerStepCode`: builds `D.eraseIdx i`, calls `matchingRoutineCSR F`, and
saves the updated frontier and `hMatchFound`. -/
private theorem hallInnerCallPart_spec (F : FlowOracle)
    {W st ℓ capE fr winMax usedCalls i r : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ} {x : Data (hallRegs F)}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (hcalls_lt : usedCalls + 1 ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x)
    (hxIdx : x.regs (hIdx F) = i) (hi : i < D.length)
    (hxRound : x.regs (hRound F) = r) (hCh : x.regs (hChanged F) = 0) :
    let D' := D.eraseIdx i
    ∃ y T, ExecWithin W (hallInnerCallPartCode F) x y T ∧
      HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y ∧
      y.regs (hIdx F) = i ∧ y.regs (hRound F) = r ∧ y.regs (hChanged F) = 0 ∧
      y.regs (hCandLen F) = D'.length ∧
      y.regs (hMatchFound F) =
        (if (ramMatchingOracle F S.adj S.nonterminals D').isSome then 1 else 0) ∧
      Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length) D' y.mem ∧
      (T : ℝ) ≤ (203 * S.adj.length + 90 * edgeCount S.adj + 291 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') := by
  intro D'
  have hps_le : S.nonterminals.length ≤ S.adj.length := nonterminals_length_le hwf
  have hk_le_n : S.terminals.length ≤ S.adj.length := hwf.terminals_length_le
  have hdeg_le : psDegSum S.adj S.nonterminals ≤ edgeCount S.adj := psDegSum_nonterminals_le hwf
  have hD'_len : D'.length = D.length - 1 := List.length_eraseIdx_of_lt hi
  obtain ⟨y1, y2, h1, h2, h2Cur, h2DLen, h2Idx, h2Cand, h2CandLen, h2keep, h2CandH, h2Fr⟩ :=
    hallInnerCall_build F hwf hfit_mem hinv hxIdx hi
  obtain ⟨y5, T4, h345, h5_inv, h5keep, h5Found, h5CandH, h4_time⟩ :=
    hallInnerCall_match F hwf hstate hwin hfit_mem hfit_bits hcalls_lt hinv hi
      h2Cur h2DLen h2Cand h2CandLen h2keep h2CandH h2Fr
  have htime : ((10 * D.length + 5 + (1 + (8 + (T4 + 2))) : ℕ) : ℝ) ≤
      (203 * S.adj.length + 90 * edgeCount S.adj + 291 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') := by
    have hnat : (10 * D.length + 5) + (1 + (8 + 2)) +
        (21 * S.adj.length + 87 * S.nonterminals.length + 90 * psDegSum S.adj S.nonterminals +
          85 * D'.length + 275) ≤ 203 * S.adj.length + 90 * edgeCount S.adj + 291 := by
      have := hinv.dLen_le; omega
    have hnatR : ((10 * D.length + 5 + (1 + (8 + 2)) +
        (21 * S.adj.length + 87 * S.nonterminals.length + 90 * psDegSum S.adj S.nonterminals +
          85 * D'.length + 275) : ℕ) : ℝ) ≤
        (203 * S.adj.length + 90 * edgeCount S.adj + 291 : ℕ) := by exact_mod_cast hnat
    push_cast at hnatR h4_time ⊢; linarith
  exact ⟨y5, 10 * D.length + 5 + (1 + (8 + (T4 + 2))), h1.seq (h2.seq h345), h5_inv,
    (h5keep _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans h2Idx,
    (h5keep _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
      ((h2keep _ (by dsimp only; omega)).trans hxRound),
    (h5keep _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans
      ((h2keep _ (by dsimp only; omega)).trans hCh),
    (h5keep _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).trans h2CandLen,
    h5Found, h5CandH, htime⟩

/-- Helper: builds `HallLoopInv` on `D.eraseIdx i` after copying `candD` into `curD`. -/
private theorem hallInnerStep_none_inv {F : FlowOracle} {st fr winMax usedCalls i : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ} {x y5 y6 y9 : Data (hallRegs F)}
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hi : i < D.length)
    (h5inv : HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y5)
    (h6Cand : y6.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (h6Cur : y6.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length)
    (h6DH : Block.HoldsList (fr + S.nonterminals.length + S.adj.length) (D.eraseIdx i) y6.mem)
    (h6Fr : ∀ a, a < fr + S.nonterminals.length + S.adj.length ∨
      fr + S.nonterminals.length + S.adj.length + (D.eraseIdx i).length ≤ a →
        y6.mem a = y5.mem a)
    (h9Mem : y9.mem = y6.mem) (h9DLen : y9.regs (hDLen F) = (D.eraseIdx i).length)
    (h9ne : ∀ r' : Fin (hallRegs F), r'.val ≠ 8 → r'.val ≠ 21 → r'.val ≠ 16 →
      y9.regs r' = y6.regs r')
    (h9k : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20) →
        y9.regs r' = y5.regs r') :
    HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ (D.eraseIdx i) y9 := by
  have hD'_len : (D.eraseIdx i).length = D.length - 1 := List.length_eraseIdx_of_lt hi
  have h9Fr : y9.regs (hFr F) = y5.regs (hFr F) := h9k _ (by dsimp only; omega)
  exact
    { st_eq := (h9k _ (by dsimp only; omega)).trans h5inv.st_eq
      n_eq := (h9k _ (by dsimp only; omega)).trans h5inv.n_eq
      off_eq := (h9k _ (by dsimp only; omega)).trans h5inv.off_eq
      edge_eq := (h9k _ (by dsimp only; omega)).trans h5inv.edge_eq
      k_eq := (h9k _ (by dsimp only; omega)).trans h5inv.k_eq
      psPtr_eq := (h9k _ (by dsimp only; omega)).trans h5inv.psPtr_eq
      psLen_eq := (h9k _ (by dsimp only; omega)).trans h5inv.psLen_eq
      curPtr_eq := (h9ne _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans h6Cur
      dLen_eq := h9DLen
      candPtr_eq := (h9ne _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)).trans h6Cand
      one_eq := (h9k _ (by dsimp only; omega)).trans h5inv.one_eq
      zero_eq := (h9k _ (by dsimp only; omega)).trans h5inv.zero_eq
      fr_ge := h9Fr ▸ h5inv.fr_ge
      fr_le := h9Fr ▸ h5inv.fr_le
      holds_ps := h9Mem.symm ▸ h5inv.holds_ps.frame fun a _ ha2 => h6Fr a (Or.inl (by omega))
      holds_d := h9Mem.symm ▸ h6DH
      frame_below := fun a ha =>
        (congrFun h9Mem a).trans ((h6Fr a (Or.inl (by omega))).trans (h5inv.frame_below a ha))
      zero_above := fun a ha => (congrFun h9Mem a).trans <|
        (h6Fr a (Or.inr (by have := h5inv.fr_ge; have := hinv.dLen_le; omega))).trans
          (h5inv.zero_above a (h9Fr ▸ ha))
      d_nodup := hinv.d_nodup.sublist (List.eraseIdx_sublist _ _)
      d_sub := fun t ht => hinv.d_sub t (List.mem_of_mem_eraseIdx ht)
      dLen_le := by have := hinv.dLen_le; omega }

/-- Helper: executes the 3-instruction register update after `copyArrayCode` in `none`. -/
private theorem hallInnerStep_none_tail (F : FlowOracle)
    {W st fr winMax usedCalls i r : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    {x y5 y6 : Data (hallRegs F)} (hf1 : Fits W 1)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hi : i < D.length)
    (h5inv : HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y5)
    (h5Round : y5.regs (hRound F) = r)
    (h6Cand : y6.regs (hCandPtr F) =
      fr + S.nonterminals.length + S.adj.length + S.terminals.length)
    (h6Cur : y6.regs (hCurPtr F) = fr + S.nonterminals.length + S.adj.length)
    (h6CLen : y6.regs (hCandLen F) = (D.eraseIdx i).length)
    (h6DH : Block.HoldsList (fr + S.nonterminals.length + S.adj.length) (D.eraseIdx i) y6.mem)
    (h6Fr : ∀ a, a < fr + S.nonterminals.length + S.adj.length ∨
      fr + S.nonterminals.length + S.adj.length + (D.eraseIdx i).length ≤ a →
        y6.mem a = y5.mem a)
    (h6keep : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20) →
        y6.regs r' = y5.regs r') :
    ∃ y9, ExecWithin (B := .standard) W
        (.seq (.op (.copy (hDLen F) (hCandLen F)))
          (.seq (.op (.const (hChanged F) 1)) (.op (.copy (hIdx F) (hDLen F)))))
        y6 y9 3 ∧
      y9.regs (hRound F) = r ∧
      HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ (D.eraseIdx i) y9 ∧
      y9.regs (hChanged F) = 1 ∧ y9.regs (hIdx F) = (D.eraseIdx i).length := by
  let y7 := y6.set (hDLen F) (y6.regs (hCandLen F))
  let y8 := y7.set (hChanged F) 1
  let y9 := y8.set (hIdx F) (y8.regs (hDLen F))
  have h9ne : ∀ r' : Fin (hallRegs F), r'.val ≠ 8 → r'.val ≠ 21 → r'.val ≠ 16 →
      y9.regs r' = y6.regs r' := fun r' h8 h21 h16 =>
    (hallSetRegs_of_val_ne y8 (hIdx F) r' _ h16).trans
      ((hallSetRegs_of_val_ne y7 (hChanged F) r' _ h21).trans
        (hallSetRegs_of_val_ne y6 (hDLen F) r' _ h8))
  have h9k : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20) →
      y9.regs r' = y5.regs r' := fun r' hr' =>
    (h9ne r' (by omega) (by omega) (by omega)).trans (h6keep r' hr')
  have h9DLen : y9.regs (hDLen F) = (D.eraseIdx i).length := by
    rw [hallSetRegs_of_val_ne y8 (hIdx F) (hDLen F) _ (by dsimp only; omega),
      hallSetRegs_of_val_ne y7 (hChanged F) (hDLen F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self]; exact h6CLen
  exact ⟨y9, ExecWithin.copy.seq ((ExecWithin.const hf1).seq ExecWithin.copy),
    (h9k _ (by dsimp only; omega)).trans h5Round,
    hallInnerStep_none_inv hinv hi h5inv h6Cand h6Cur h6DH h6Fr rfl h9DLen h9ne h9k,
    by rw [hallSetRegs_of_val_ne y8 (hIdx F) (hChanged F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self],
    by rw [Data.set_regs, Function.update_self,
      hallSetRegs_of_val_ne y7 (hChanged F) (hDLen F) _ (by dsimp only; omega),
      Data.set_regs, Function.update_self]; exact h6CLen⟩

/-- Branch of `hallInnerStepCode` when `D' = D.eraseIdx i` has no saturating matching: copies
`candD` into `curD`, updates `hDLen`, sets `hChanged ← 1`, and sets `hIdx ← hDLen`. -/
private theorem hallInnerStep_none (F : FlowOracle)
    {W st fr winMax usedCalls i r T5 : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    {x y5 : Data (hallRegs F)} (hwf : StateWellFormed S)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hi : i < D.length)
    (h5 : ExecWithin W (hallInnerCallPartCode F) x y5 T5)
    (h5inv : HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y5)
    (h5Round : y5.regs (hRound F) = r) (h5CandLen : y5.regs (hCandLen F) = (D.eraseIdx i).length)
    (h5Found : y5.regs (hMatchFound F) = 0)
    (h5CandH : Block.HoldsList (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
      (D.eraseIdx i) y5.mem)
    (h5Time : (T5 : ℝ) ≤ (203 * S.adj.length + 90 * edgeCount S.adj + 291 : ℕ) +
      hallFlowCost F (matchingFlowInstance S.adj S.nonterminals (D.eraseIdx i))) :
    let D' := D.eraseIdx i
    ∃ y T, ExecWithin W (hallInnerStepCode F) x y T ∧
      y.regs (hRound F) = r ∧
      (T : ℝ) ≤ (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') ∧
      HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D' y ∧
      y.regs (hChanged F) = 1 ∧ y.regs (hIdx F) = D'.length := by
  intro D'
  have hps_le : S.nonterminals.length ≤ S.adj.length := nonterminals_length_le hwf
  have hk_le_n : S.terminals.length ≤ S.adj.length := hwf.terminals_length_le
  have hD'_len : D'.length = D.length - 1 := List.length_eraseIdx_of_lt hi
  have hbr : (Cond.eq (hMatchFound F) (hZero F)).Holds y5 := by
    simp only [Cond.holds_eq, h5Found, h5inv.zero_eq]
  have hcp_fit : max ((fr + S.nonterminals.length + S.adj.length + S.terminals.length) + D'.length)
      ((fr + S.nonterminals.length + S.adj.length) + D'.length) + 1 < 2 ^ W := by
    have := hinv.dLen_le; omega
  obtain ⟨y6, h6, h6mem, h6regs⟩ := ExecWithin.rename_post (copyMap_injective F)
    (Q := CopyArrayPost (fr + S.nonterminals.length + S.adj.length + S.terminals.length)
      (fr + S.nonterminals.length + S.adj.length) D' y5.mem)
    (copyArrayCode_spec (w := W) (x := y5.comap (copyMap F))
      (by simp only [Data.comap_regs, copyMap]; exact h5inv.candPtr_eq)
      (by simp only [Data.comap_regs, copyMap]; exact h5inv.curPtr_eq)
      (by simp only [Data.comap_regs, copyMap]; exact h5CandLen)
      h5CandH (Or.inr (by have := hinv.dLen_le; omega)) hcp_fit)
  obtain ⟨h6Cand, h6Cur, h6CLen, h6DH, h6Fr⟩ := h6mem
  simp only [Data.comap_mem] at h6DH h6Fr
  have h6keep : ∀ r' : Fin (hallRegs F),
      (r'.val ≤ 6 ∨ r'.val = 13 ∨ r'.val = 14 ∨ r'.val = 15 ∨ r'.val = 20) →
      y6.regs r' = y5.regs r' := fun r' hr' => h6regs r' fun j hj => by
    have hval := congrArg Fin.val hj; fin_cases j <;> simp only [copyMap] at hval <;> omega
  obtain ⟨y9, h789, h9Round, h9inv, h9Ch, h9Idx⟩ := hallInnerStep_none_tail F
    (fits_iff.mpr (by omega) : Fits W 1) hinv hi h5inv h5Round h6Cand h6Cur h6CLen h6DH h6Fr h6keep
  have htime : ((T5 + (7 * D'.length + 4 + 3 + 1) : ℕ) : ℝ) ≤
      (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') := by
    have hlin : (203 * S.adj.length + 90 * edgeCount S.adj + 291) +
        (7 * D'.length + 4 + 3 + 1) ≤ 210 * S.adj.length + 90 * edgeCount S.adj + 305 := by
      have := hinv.dLen_le; omega
    have hlinR : (((203 * S.adj.length + 90 * edgeCount S.adj + 291) +
        (7 * D'.length + 4 + 3 + 1) : ℕ) : ℝ) ≤
        (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) := by exact_mod_cast hlin
    push_cast at hlinR h5Time ⊢; linarith
  exact ⟨y9, T5 + (7 * D'.length + 4 + 3 + 1), h5.seq (ExecWithin.branch_pos hbr (h6.seq h789)),
    h9Round, htime, h9inv, h9Ch, h9Idx⟩

/-- Branch of `hallInnerStepCode` when `D' = D.eraseIdx i` has a saturating matching: increments
`hIdx` and preserves `HallLoopInv` on `D`. -/
private theorem hallInnerStep_some (F : FlowOracle)
    {W st fr winMax usedCalls i r T5 : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    {x y5 : Data (hallRegs F)} (hwf : StateWellFormed S)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x) (hi : i < D.length)
    (h5 : ExecWithin W (hallInnerCallPartCode F) x y5 T5)
    (h5inv : HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y5)
    (h5Idx : y5.regs (hIdx F) = i) (h5Round : y5.regs (hRound F) = r)
    (h5Ch : y5.regs (hChanged F) = 0) (h5Found : y5.regs (hMatchFound F) = 1)
    (h5Time : (T5 : ℝ) ≤ (203 * S.adj.length + 90 * edgeCount S.adj + 291 : ℕ) +
      hallFlowCost F (matchingFlowInstance S.adj S.nonterminals (D.eraseIdx i))) :
    let D' := D.eraseIdx i
    ∃ y T, ExecWithin W (hallInnerStepCode F) x y T ∧
      y.regs (hRound F) = r ∧
      (T : ℝ) ≤ (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') ∧
      HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y ∧
      y.regs (hChanged F) = 0 ∧ y.regs (hIdx F) = i + 1 := by
  intro D'
  have hk_le_n : S.terminals.length ≤ S.adj.length := hwf.terminals_length_le
  have hbr : ¬(Cond.eq (hMatchFound F) (hZero F)).Holds y5 := by
    simp only [Cond.holds_eq, h5Found, h5inv.zero_eq]; exact Nat.one_ne_zero
  let y6 := y5.set (hIdx F) (i + 1)
  have h6 : ExecWithin (B := .standard) W (.op (.bin .add (hIdx F) (hIdx F) (hOne F)))
      y5 y6 1 := by
    have hf : Fits W (i + 1) := fits_iff.mpr (by have := hinv.dLen_le; omega)
    simpa only [y6, BinOp.eval, h5Idx, h5inv.one_eq] using
      ExecWithin.bin (w := W) (f := .add) (d := hIdx F) (i := hIdx F) (j := hOne F)
        (x := y5) (by simpa only [BinOp.eval, h5Idx, h5inv.one_eq] using hf)
  have h6ne : ∀ r' : Fin (hallRegs F), r'.val ≠ 16 → y6.regs r' = y5.regs r' := fun r' hr' =>
    hallSetRegs_of_val_ne y5 (hIdx F) r' _ hr'
  have htime : ((T5 + (1 + 2) : ℕ) : ℝ) ≤
      (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') := by
    have hlin : (203 * S.adj.length + 90 * edgeCount S.adj + 291) + (1 + 2) ≤
        210 * S.adj.length + 90 * edgeCount S.adj + 305 := by omega
    have hlinR : (((203 * S.adj.length + 90 * edgeCount S.adj + 291) + (1 + 2) : ℕ) : ℝ) ≤
        (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) := by exact_mod_cast hlin
    push_cast at hlinR h5Time ⊢; linarith
  exact ⟨y6, T5 + (1 + 2), h5.seq (ExecWithin.branch_neg hbr h6),
    (h6ne _ (by dsimp only; omega)).trans h5Round, htime,
    h5inv.of_regs_mem_eq (fun r' hr' => h6ne r' (by omega)) rfl,
    (h6ne _ (by dsimp only; omega)).trans h5Ch,
    by simp only [y6, Data.set_regs, Function.update_self]⟩

/-- Full specification of one inner-loop iteration (`hallInnerStepCode F`). -/
private theorem hallInnerStepCode_spec (F : FlowOracle)
    {W st ℓ capE fr winMax usedCalls i r : ℕ}
    {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ} {x : Data (hallRegs F)}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (hcalls_lt : usedCalls + 1 ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2)
    (hinv : HallLoopInv F st fr winMax usedCalls S mem₀ D x)
    (hxIdx : x.regs (hIdx F) = i) (hi : i < D.length)
    (hxRound : x.regs (hRound F) = r) (hCh : x.regs (hChanged F) = 0) :
    let D' := D.eraseIdx i
    ∃ y T, ExecWithin W (hallInnerStepCode F) x y T ∧
      y.regs (hRound F) = r ∧
      (T : ℝ) ≤ (210 * S.adj.length + 90 * edgeCount S.adj + 305 : ℕ) +
        hallFlowCost F (matchingFlowInstance S.adj S.nonterminals D') ∧
      (((ramMatchingOracle F S.adj S.nonterminals D').isNone = true ∧
          HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D' y ∧
          y.regs (hChanged F) = 1 ∧ y.regs (hIdx F) = D'.length) ∨
        ((ramMatchingOracle F S.adj S.nonterminals D').isSome = true ∧
          HallLoopInv F st fr winMax (usedCalls + 1) S mem₀ D y ∧
          y.regs (hChanged F) = 0 ∧ y.regs (hIdx F) = i + 1)) := by
  intro D'
  obtain ⟨y5, T5, h5, h5inv, h5Idx, h5Round, h5Ch, h5CandLen, h5Found, h5CandH, h5Time⟩ :=
    hallInnerCallPart_spec F hwf hstate hwin hfit_mem hfit_bits hcalls_lt hinv hxIdx hi hxRound hCh
  cases hM : ramMatchingOracle F S.adj S.nonterminals D' with
  | none =>
    have hM' : ramMatchingOracle F S.adj S.nonterminals (D.eraseIdx i) = none := hM
    simp only [hM', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h5Found
    obtain ⟨y, T, hex, hR, hT, hyInv, hyCh, hyIdx⟩ :=
      hallInnerStep_none F hwf hfit_mem hinv hi h5 h5inv h5Round h5CandLen h5Found h5CandH h5Time
    exact ⟨y, T, hex, hR, hT, Or.inl ⟨by simp only [Option.isNone_none], hyInv, hyCh, hyIdx⟩⟩
  | some M =>
    have hM' : ramMatchingOracle F S.adj S.nonterminals (D.eraseIdx i) = some M := hM
    simp only [hM', Option.isSome_some, ↓reduceIte] at h5Found
    obtain ⟨y, T, hex, hR, hT, hyInv, hyCh, hyIdx⟩ :=
      hallInnerStep_some F hwf hfit_mem hinv hi h5 h5inv h5Idx h5Round h5Ch h5Found h5Time
    exact ⟨y, T, hex, hR, hT, Or.inr ⟨by simp only [Option.isSome_some], hyInv, hyCh, hyIdx⟩⟩

/-- Postcondition of the Hall shrinking inner loop: `HallLoopInv` holds for `hallShrink ... D`,
`hRound` is preserved, `hChanged` records whether `D` shrank, and the oracle call list `calls`
satisfies the length and shape bounds. -/
structure HallInnerLoopPost (F : FlowOracle) (st fr winMax r rem usedCalls : ℕ)
    (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ) (D : List ℕ) (calls : List MinCostFlow.Instance)
    (y : Data (hallRegs F)) : Prop where
  /-- Loop invariant holds for `hallShrink S (ramMatchingOracle F) D` with updated call count. -/
  loop_inv : HallLoopInv F st fr winMax (usedCalls + calls.length) S mem₀
    (hallShrink S (ramMatchingOracle F) D) y
  /-- Outer round counter register `hRound` is preserved. -/
  round_eq : y.regs (hRound F) = r
  /-- Either `hChanged = 0` and `D` did not shrink, or `hChanged = 1`. -/
  changed_status : y.regs (hChanged F) = 0 ∧ hallShrink S (ramMatchingOracle F) D = D ∨
    y.regs (hChanged F) = 1
  /-- At most `rem` flow oracle calls were made. -/
  calls_length_le : calls.length ≤ rem
  /-- If `hChanged = 1`, at least one flow oracle call was made. -/
  calls_pos_of_changed : y.regs (hChanged F) = 1 → 0 < calls.length
  /-- Every instance in `calls` is a valid matching flow instance on a terminal subset `D'`. -/
  calls_shape : ∀ I ∈ calls, ∃ D' : List ℕ, D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
    D'.length ≤ edgeCount S.adj ∧ I = matchingFlowInstance S.adj S.nonterminals D'

/-- Inner loop specification: executes `hallShrink S (ramMatchingOracle F) D` from index `i`
onwards, collecting the exact list `calls` of matching flow instances solved. -/
theorem hallInnerLoop_spec (F : FlowOracle)
    {W st ℓ capE fr winMax r : ℕ} {S : Algorithm.GLWState} {mem₀ : ℕ → ℕ} {D : List ℕ}
    (hwf : StateWellFormed S) (hstate : HoldsState mem₀ st ℓ capE fr S)
    (hwin : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      matchingFrontierDelta F S.adj S.nonterminals D' ≤ winMax)
    (hfit_mem : fr + 4 * S.adj.length + 2 +
      (min S.terminals.length (edgeCount S.adj)) ^ 2 * winMax < 2 ^ W)
    (hfit_bits : ∀ D' : List ℕ, D'.Nodup → (∀ t ∈ D', t ∈ S.terminals) →
      (matchingFlowInstance S.adj S.nonterminals D').bitLength < 2 ^ W)
    (hk_le_m : S.terminals.length ≤ edgeCount S.adj) :
    ∀ rem i usedCalls (x : Data (hallRegs F)),
      i + rem = D.length →
      usedCalls + rem ≤ (min S.terminals.length (edgeCount S.adj)) ^ 2 →
      HallLoopInv F st fr winMax usedCalls S mem₀ D x →
      x.regs (hIdx F) = i → x.regs (hRound F) = r → x.regs (hChanged F) = 0 →
      (∀ j < i, (ramMatchingOracle F S.adj S.nonterminals (D.eraseIdx j)).isSome = true) →
      ∃ (y : Data (hallRegs F)) (T : ℕ) (calls : List MinCostFlow.Instance),
        ExecWithin W (.loop (.lt (hIdx F) (hDLen F)) (hallInnerStepCode F)) x y T ∧
        HallInnerLoopPost F st fr winMax r rem usedCalls S mem₀ D calls y ∧
        (T : ℝ) ≤ (2 : ℕ) +
          (calls.length : ℝ) * (210 * S.adj.length + 90 * edgeCount S.adj + 307 : ℕ) +
          (calls.map (hallFlowCost F)).sum := by
  intro rem; induction rem with
  | zero =>
    intro i usedCalls x hirem _ hinv hxIdx hxRound hCh hprev
    have hnc : ¬(Cond.lt (hIdx F) (hDLen F)).Holds x := by
      simp only [Cond.holds_lt, hxIdx, hinv.dLen_eq]; omega
    have hfix := hallShrink_eq_self_of_all_some hinv.d_nodup (fun j hj => hprev j (by omega))
    refine ⟨x, 2, [], ExecWithin.loop_exit hnc,
      ⟨by simpa only [List.length_nil, add_zero, hfix], hxRound, Or.inl ⟨hCh, hfix⟩, le_refl 0,
        fun h => by omega, (fun _ h => nomatch h)⟩,
      by simp only [List.length_nil, Nat.cast_zero, zero_mul, List.map_nil, List.sum_nil,
        add_zero, le_refl]⟩
  | succ rem ih =>
    intro i usedCalls x hirem hbud hinv hxIdx hxRound hCh hprev
    have hi : i < D.length := by omega
    have hc : (Cond.lt (hIdx F) (hDLen F)).Holds x := by
      simp only [Cond.holds_lt, hxIdx, hinv.dLen_eq]; exact hi
    set D' := D.eraseIdx i
    have hD'_nd : D'.Nodup := hinv.d_nodup.sublist (List.eraseIdx_sublist _ _)
    have hD'_sub : ∀ t ∈ D', t ∈ S.terminals := fun t ht =>
      hinv.d_sub t (List.mem_of_mem_eraseIdx ht)
    have hD'_le_e : D'.length ≤ edgeCount S.adj := by
      rw [List.length_eraseIdx_of_lt hi]; have := hinv.dLen_le; omega
    obtain ⟨y1, T1, h1, h1Round, h1Time, h1out⟩ :=
      hallInnerStepCode_spec F hwf hstate hwin hfit_mem hfit_bits (by omega)
        hinv hxIdx hi hxRound hCh
    rcases h1out with ⟨hnone, h1inv, h1Ch, h1Idx⟩ | ⟨hsome, h1inv, h1Ch, h1Idx⟩
    · have hsh := hallShrink_eq_eraseIdx_of_first_none hinv.d_nodup hi hprev hnone
      have hnc : ¬(Cond.lt (hIdx F) (hDLen F)).Holds y1 := by
        simp only [Cond.holds_lt, h1Idx, h1inv.dLen_eq, lt_irrefl, not_false_eq_true]
      refine ⟨y1, T1 + 2 + 2, [matchingFlowInstance S.adj S.nonterminals D'],
        ExecWithin.loop_iter hc h1 (ExecWithin.loop_exit hnc),
        ⟨by simpa only [List.length_singleton, hsh] using h1inv, h1Round, Or.inr h1Ch,
          by simp only [List.length_singleton]; omega,
          fun _ => by simp only [List.length_singleton]; omega,
          fun J hJ => ⟨D', hD'_nd, hD'_sub, hD'_le_e, List.mem_singleton.mp hJ⟩⟩,
        by simp only [List.length_singleton, Nat.cast_one, one_mul, List.map_singleton,
          List.sum_singleton]; push_cast at h1Time ⊢; linarith⟩
    · obtain ⟨y, T2, calls2, h2, ⟨h2inv, h2Round, h2ch, h2len, _, h2shape⟩, h2Time⟩ :=
        ih (i + 1) (usedCalls + 1) y1 (by omega) (by omega) h1inv h1Idx h1Round h1Ch
          (fun j hj => if hji : j = i then hji ▸ hsome else hprev j (by omega))
      let I := matchingFlowInstance S.adj S.nonterminals D'
      have hadd : usedCalls + (I :: calls2).length = usedCalls + 1 + calls2.length := by
        simp only [List.length_cons]; omega
      refine ⟨y, T1 + T2 + 2, I :: calls2, ExecWithin.loop_iter hc h1 h2,
        ⟨hadd.symm ▸ h2inv, h2Round, h2ch, by simp only [List.length_cons]; omega,
          fun _ => by simp only [List.length_cons]; omega,
          fun J hJ => (List.mem_cons.mp hJ).elim
            (fun h => ⟨D', hD'_nd, hD'_sub, hD'_le_e, h⟩) (h2shape J)⟩,
        by simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
           push_cast at h1Time h2Time ⊢; linarith⟩

end Papers.arxiv_2608_30945.RAM.Matching

end
