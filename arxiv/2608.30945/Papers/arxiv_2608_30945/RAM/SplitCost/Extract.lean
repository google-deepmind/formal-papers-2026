/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.IO.Answer
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.SplitCost.DecodeCosts
import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath

/-!
# Extracting split-assignment matrices from flow answers on the word RAM

This file implements `ExtractMatrices`: given a valid `splitCostFlowInstance` answer at `outAddr`
(`outputList x.mem outAddr = out` with `I.IsCorrectAnswer out`) and a held essential-terminal CSR
table `HoldsEssCSR` plus `HoldsTermIdx`, it:

1. calls `RAM.IO.IndexAnswer` to decide feasibility and index the `I.m` encoded flow values;
2. if `out = [0]`, sets `feasible = 0` without touching memory;
3. if `out` is feasible (`decodeFlowAnswer I out = some vals`), allocates two zero-initialized
   `n × k` matrices `posAddr` and `ptrAddr` at the frontier and populates all essential entries
   `(v, ts.idxOf t)` in `O(I.m + n * k + n + 1)` instructions, establishing `HoldsPosMatrix` (for
   `splitMatrixOfFlow`) and `HoldsFlowPtrMatrix` (for `edgeFlowOn I.edges vals`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.IO

/-! ## Pure helpers for `splitMatrixOfFlow` and nonnegative `HoldsInt` -/

/-- Entry `(v, t)` of `splitMatrixOfFlow` equals `edgeFlowOn I.edges vals v t` when `v, t < n`. -/
theorem entry_splitMatrixOfFlow {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {vals : List ℤ} {v t : ℕ} (hv : v < n) (ht : t < n) :
    MaxFlow.entry (splitMatrixOfFlow n ps ts caps weight crt ess vals) v t =
      edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v t := by
  simp only [MaxFlow.entry, splitMatrixOfFlow, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hv, List.getElem?_range ht, Option.map_some,
    Option.getD_some]

/-- Every arc of `splitCostFlowInstance` has lower capacity `0`. -/
theorem splitCost_edge_lower_eq_zero {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {e : MinCostFlow.Edge} (he : e ∈ (splitCostFlowInstance n ps ts caps weight crt ess).edges) :
    e.lower = 0 := by
  unfold splitCostFlowInstance at he; dsimp only at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl

/-- On `splitCostFlowInstance`, every feasible integral flow is nonnegative on every arc. -/
theorem splitCost_feasible_nonneg {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    (j : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m) : 0 ≤ f j := by
  have hlo : 0 ≤ ((splitCostFlowInstance n ps ts caps weight crt ess).edge j).lower := by
    have hmem : ((splitCostFlowInstance n ps ts caps weight crt ess).edge j) ∈
        (splitCostFlowInstance n ps ts caps weight crt ess).edges := List.getElem_mem j.2
    rw [splitCost_edge_lower_eq_zero hmem]
  exact (nonneg_and_natAbs_le_of_isFeasible hf hlo).left

/-- A held nonnegative integer `z ≥ 0` satisfies `HoldsNum mem a ℓ' z.toNat`. -/
theorem holdsNum_toNat_of_holdsInt {mem : ℕ → ℕ} {a ℓ' : ℕ} {z : ℤ} (hz : 0 ≤ z)
    (h : HoldsInt mem a ℓ' z) : HoldsNum mem a ℓ' z.toNat := by
  rw [holdsNum_iff_holdsInt]
  rwa [Int.toNat_of_nonneg hz]

/-- On a nonnegative held integer `z ≥ 0`, `0 < mem (a + 1)` iff `0 < z.toNat`. -/
theorem len_pos_iff_toNat_pos {mem : ℕ → ℕ} {a ℓ' : ℕ} {z : ℤ} (hz : 0 ≤ z)
    (h : HoldsInt mem a ℓ' z) : 0 < mem (a + 1) ↔ 0 < z.toNat := by
  have hnum := holdsNum_toNat_of_holdsInt hz h
  rw [hnum.len]
  constructor
  · intro hpos
    by_contra h0
    have hzeq : z.toNat = 0 := by omega
    rw [hzeq, numDigits_zero] at hpos
    omega
  · intro hpos
    exact Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp (by omega))

/-- A feasible encoded flow answer `out` for a split-cost instance `I` with decoded flow `vals`. -/
structure SplitCostFeasibleAnswer (I : MinCostFlow.Instance) (out : List ℕ) (vals : List ℤ) :
    Prop where
  /-- `out` is `1` followed by the `I.limbWidth`-encoded entries of `vals`. -/
  out_eq : out = 1 :: vals.flatMap (MinCostFlow.encodeInt I.limbWidth)
  /-- Decoding `out` recovers `some vals`. -/
  decode_eq : decodeFlowAnswer I out = some vals
  /-- There is one flow value per arc of `I`. -/
  length_eq : vals.length = I.edges.length
  /-- Every decoded flow value is non-negative. -/
  nonneg : ∀ j (hj : j < vals.length), 0 ≤ vals[j]

/-- For a `splitCostFlowInstance`, any `IsCorrectAnswer out` is either `[0]` (with
`decodeFlowAnswer = none`) or a feasible encoded answer satisfying `SplitCostFeasibleAnswer`. -/
theorem splitCost_answer_cases {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {out : List ℕ}
    (hout : (splitCostFlowInstance n ps ts caps weight crt ess).IsCorrectAnswer out) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    (out = [0] ∧ decodeFlowAnswer I out = none) ∨
      ∃ vals : List ℤ, SplitCostFeasibleAnswer I out vals := by
  intro I
  rcases hout with ⟨rfl, _⟩ | ⟨f, hmin, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨(List.finRange I.m).map f,
      { out_eq := by simp only [List.flatMap_map]; rfl
        decode_eq := decodeFlowAnswer_encoded (I := I) f
        length_eq := by rw [List.length_map, List.length_finRange]; rfl
        nonneg := fun j hj => ?_ }⟩
    have hj' : j < I.m := by rwa [List.length_map, List.length_finRange] at hj
    have hget : ((List.finRange I.m).map f)[j]'hj = f ⟨j, hj'⟩ := by
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hget]
    exact splitCost_feasible_nonneg hmin.left ⟨j, hj'⟩

/-! ## `ExtractMatrices`: index answer and build `posMat` and `ptrMat` -/

namespace ExtractMatrices

/-- Number of vertices `n` (preserved). -/
abbrev nReg : Fin 33 := 0
/-- Number of terminals `k` (preserved). -/
abbrev kReg : Fin 33 := 1
/-- Number of non-terminals `|ps|` (preserved). -/
abbrev psLen : Fin 33 := 2
/-- Base address of `ps` (preserved). -/
abbrev psAddr : Fin 33 := 3
/-- CSR offset array for `ess` (preserved). -/
abbrev essOff : Fin 33 := 4
/-- CSR target array for `ess` (preserved). -/
abbrev essTgt : Fin 33 := 5
/-- Terminal index table `termIdx` (preserved). -/
abbrev termIdx : Fin 33 := 6
/-- Address of flow answer `out` (preserved). -/
abbrev outAddr : Fin 33 := 7
/-- Frontier address (advanced on feasible answers). -/
abbrev fr : Fin 33 := 8
/-- Output: `1` if feasible, `0` if infeasible. -/
abbrev feasible : Fin 33 := 9
/-- Output: base of `n * k` `0/1` positivity matrix. -/
abbrev posAddr : Fin 33 := 10
/-- Output: base of `n * k` flow-pointer matrix. -/
abbrev ptrAddr : Fin 33 := 11
/-- Base of indexed edge-flow address array from `IndexAnswer`. -/
abbrev addrArr : Fin 33 := 12
/-- Constant `0`. -/
abbrev zero : Fin 33 := 13
/-- Constant `1`. -/
abbrev one : Fin 33 := 14
/-- Outer loop index over `0 .. psLen - 1`. -/
abbrev iReg : Fin 33 := 15
/-- Row offset `ps[i] * k`. -/
abbrev vkReg : Fin 33 := 16
/-- Inner loop index over `[essOff[i], essOff[i+1])`. -/
abbrev eReg : Fin 33 := 17
/-- Inner loop limit `essOff[i+1]`. -/
abbrev eEnd : Fin 33 := 18
/-- Scratch register 1. -/
abbrev tmp1 : Fin 33 := 19
/-- Scratch register 2. -/
abbrev tmp2 : Fin 33 := 20
/-- Scratch register 3. -/
abbrev tmp3 : Fin 33 := 21

/-- Register bank for `IndexAnswer` (`22..32`). -/
@[expose] def iaBank : Fin 11 → Fin 33 := fun r => ⟨22 + r.1, by omega⟩

private theorem iaBank_injective : Function.Injective iaBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [iaBank] at this; omega)

/-- `IndexAnswer.outAddr` in the caller register file. -/
abbrev iaOut : Fin 33 := iaBank IndexAnswer.outAddr
/-- `IndexAnswer.fr` in the caller register file. -/
abbrev iaFr : Fin 33 := iaBank IndexAnswer.fr
/-- `IndexAnswer.feasible` in the caller register file. -/
abbrev iaFeas : Fin 33 := iaBank IndexAnswer.feasible
/-- `IndexAnswer.addrArr` in the caller register file. -/
abbrev iaAddrArr : Fin 33 := iaBank IndexAnswer.addrArr

/-- Inner loop body: populate `ptrMat[v * k + ti]` and `posMat[v * k + ti]` for edge `e`. -/
@[expose] def innerBody : Code .standard 33 := ram[
  tmp1 ← psLen + eReg;
  tmp1 ← addrArr + tmp1;
  tmp1 ← *tmp1;
  tmp2 ← essTgt + eReg;
  tmp2 ← *tmp2;
  tmp2 ← termIdx + tmp2;
  tmp2 ← *tmp2;
  tmp3 ← ptrAddr + vkReg;
  tmp3 ← tmp3 + tmp2;
  *tmp3 ← tmp1;
  tmp3 ← tmp1 + one;
  tmp3 ← *tmp3;
  if zero < tmp3 then [
    tmp3 ← posAddr + vkReg;
    tmp3 ← tmp3 + tmp2;
    *tmp3 ← one
  ] else [
    tmp3 ← zero
  ];
  eReg ← eReg + one ]

/-- Outer loop body: scan all essential terminals of `ps[i]`. -/
@[expose] def outerBody : Code .standard 33 := ram[
  ⟪ram[ tmp1 ← psAddr + iReg; vkReg ← *tmp1; vkReg ← vkReg * kReg;
        tmp1 ← essOff + iReg; eReg ← *tmp1; tmp1 ← tmp1 + one; eEnd ← *tmp1 ]⟫;
  while eReg < eEnd do [ ⟪innerBody⟫ ];
  iReg ← iReg + one ]

/-- Phase 1: run `IndexAnswer` on `(outAddr, fr)`. -/
@[expose] def indexPhase : Code .standard 33 := ram[
  ⟪ram[ zero ← #0; one ← #1; iaOut ← outAddr; iaFr ← fr ]⟫;
  ⟪IndexAnswer.program.rename iaBank⟫;
  ⟪ram[ feasible ← iaFeas; addrArr ← iaAddrArr; fr ← iaFr ]⟫ ]

/-- Phase 2 (feasible branch): allocate `posAddr` and `ptrAddr` and fill essential entries. -/
@[expose] def fillPhase : Code .standard 33 := ram[
  posAddr ← fr;
  tmp1 ← nReg * kReg;
  ptrAddr ← fr + tmp1;
  fr ← ptrAddr + tmp1;
  iReg ← #0;
  while iReg < psLen do [ ⟪outerBody⟫ ] ]

/-- Complete `ExtractMatrices` program. -/
@[expose] def program : Code .standard 33 := ram[
  ⟪indexPhase⟫;
  if zero < feasible then [ ⟪fillPhase⟫ ] else [ posAddr ← fr; ptrAddr ← fr ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ExtractMatrices.program` for a valid `splitCostFlowInstance` answer `out`. -/
structure Spec (x y : Data 33) (n k : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) (out : List ℕ) : Prop where
  /-- `nReg` is preserved. -/
  n_eq : y.regs nReg = x.regs nReg
  /-- `kReg` is preserved. -/
  k_eq : y.regs kReg = x.regs kReg
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- Frontier does not decrease. -/
  fr_ge : x.regs fr ≤ y.regs fr
  /-- Frontier growth bound. -/
  fr_le : y.regs fr ≤ x.regs fr +
    (splitCostFlowInstance n ps ts caps weight crt ess).m + 2 * (n * k)
  /-- Memory outside `[x.regs fr, y.regs fr)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (y.regs fr)
  /-- Either infeasible (`feasible = 0`) or feasible (`feasible = 1`) with held matrices. -/
  outcome :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    (y.regs feasible = 0 ∧ decodeFlowAnswer I out = none) ∨
      (y.regs feasible = 1 ∧ ∃ vals, decodeFlowAnswer I out = some vals ∧
        HoldsPosMatrix y.mem (y.regs posAddr) n k ts
          (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
        HoldsFlowPtrMatrix y.mem (y.regs ptrAddr) n k I.limbWidth (y.regs fr) ts I.edges vals ∧
        y.regs posAddr + n * k ≤ y.regs fr ∧
        y.regs ptrAddr + n * k ≤ y.regs fr)

/-- Fixed caller registers preserved across `fillPhase`. -/
private structure Fixed (n k pAddr eOff eTgt tIdx oAddr f₀ f₁ : ℕ) (ps : List ℕ)
    (s : Data 33) : Prop where
  n_eq : s.regs nReg = n
  k_eq : s.regs kReg = k
  psLen_eq : s.regs psLen = ps.length
  psAddr_eq : s.regs psAddr = pAddr
  essOff_eq : s.regs essOff = eOff
  essTgt_eq : s.regs essTgt = eTgt
  termIdx_eq : s.regs termIdx = tIdx
  outAddr_eq : s.regs outAddr = oAddr
  feasible_eq : s.regs feasible = 1
  addrArr_eq : s.regs addrArr = f₀
  posAddr_eq : s.regs posAddr = f₁
  ptrAddr_eq : s.regs ptrAddr = f₁ + n * k
  fr_eq : s.regs fr = f₁ + 2 * (n * k)
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1

/-- Whether entry `(v, ts[j])` has been visited by the loops up to `(i, e)`. -/
private def Visited (ps ts : List ℕ) (ess : ℕ → List ℕ) (i e v j : ℕ) : Prop :=
  ∃ (p : ℕ) (hp : p < ps.length), ps[p] = v ∧
    ∃ (r : ℕ) (hr : r < (ess ps[p]).length), (ess ps[p])[r] = ts.getD j 0 ∧
      (p < i ∨ (p = i ∧ essOffset ps ess i + r < e))

/-- Matrix invariant at loop state `(i, e)`, tracking that every stored flow pointer lies below
`f₁` (the start of the output matrices). -/
private structure MatInv (n k f₁ ℓ' : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) (vals : List ℤ) (i e : ℕ) (mem : ℕ → ℕ) : Prop where
  pos_at : ∀ v < n, ∀ j (hj : j < ts.length),
    (Visited ps ts ess i e v j ∧
      0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v ts[j] ∧
      mem (f₁ + v * k + j) = 1) ∨
    (¬ (Visited ps ts ess i e v j ∧
      0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v ts[j]) ∧
      mem (f₁ + v * k + j) = 0)
  ptr_at : ∀ v < n, ∀ j (hj : j < ts.length),
    let a := mem (f₁ + n * k + v * k + j)
    (¬ Visited ps ts ess i e v j ∧ a = 0) ∨
      (Visited ps ts ess i e v j ∧ 0 < a ∧
        HoldsNum mem a ℓ'
          (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v ts[j]) ∧
        a + (encodeNum ℓ'
          (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v
            ts[j])).length ≤ f₁)

/-- Outer loop invariant for `fillPhase`. -/
private structure OuterInv (n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' : ℕ)
    (ps ts caps : List ℕ) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ)
    (vals : List ℤ) (m₁ : ℕ → ℕ) (i : ℕ) (s : Data 33) : Prop where
  fixed : Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps s
  mat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i (essOffset ps ess i) s.mem
  frame : MemUnchangedOutside m₁ s.mem f₁ (f₁ + 2 * (n * k))

/-- Inner loop invariant for `fillPhase` at outer index `i` and CSR index `e`. -/
private structure InnerInv (n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i : ℕ)
    (ps ts caps : List ℕ) (hi : i < ps.length) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ)
    (ess : ℕ → List ℕ) (vals : List ℤ) (m₁ : ℕ → ℕ) (e : ℕ) (s : Data 33) : Prop where
  fixed : Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps s
  i_eq : s.regs iReg = i
  vk_eq : s.regs vkReg = ps[i]'hi * k
  eEnd_eq : s.regs eEnd = essOffset ps ess (i + 1)
  e_ge : essOffset ps ess i ≤ e
  e_le : e ≤ essOffset ps ess (i + 1)
  mat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i e s.mem
  frame : MemUnchangedOutside m₁ s.mem f₁ (f₁ + 2 * (n * k))

/-- Helper: `Visited` at `(i, e + 1)` splits into `Visited` at `(i, e)` or the current pair. -/
private theorem visited_succ_iff {ps ts : List ℕ} {ess : ℕ → List ℕ} {i e r v j : ℕ}
    (hts : ts.Nodup) (hi : i < ps.length) (hr : r < (ess ps[i]).length)
    (he : e = essOffset ps ess i + r) (hj : j < ts.length) (ht_mem : (ess ps[i])[r] ∈ ts) :
    Visited ps ts ess i (e + 1) v j ↔
      Visited ps ts ess i e v j ∨ (v = ps[i] ∧ j = ts.idxOf (ess ps[i])[r]) := by
  have hts_d : ts.getD j 0 = ts[j] := List.getD_eq_getElem _ _ hj
  have hti_lt : ts.idxOf (ess ps[i])[r] < ts.length := List.idxOf_lt_length_of_mem ht_mem
  have hts_ti : ts[ts.idxOf (ess ps[i])[r]]'hti_lt = (ess ps[i])[r] := List.getElem_idxOf hti_lt
  constructor
  · rintro ⟨p, hp, rfl, r', hr', hget, hord⟩
    rcases hord with hlt | ⟨rfl, hlt⟩
    · exact Or.inl ⟨p, hp, rfl, r', hr', hget, Or.inl hlt⟩
    · by_cases hcur : r' = r
      · subst hcur
        refine Or.inr ⟨rfl, ?_⟩
        rw [hts_d] at hget
        exact (hts.getElem_inj_iff (i := j) (j := ts.idxOf (ess ps[p])[r'])
          (hi := hj) (hj := hti_lt)).mp (hget.symm.trans hts_ti.symm)
      · exact Or.inl ⟨p, hp, rfl, r', hr', hget, Or.inr ⟨rfl, by omega⟩⟩
  · rintro (⟨p, hp, hpeq, r', hr', hget, hord⟩ | ⟨rfl, rfl⟩)
    · refine ⟨p, hp, hpeq, r', hr', hget, ?_⟩
      rcases hord with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, by omega⟩
    · exact ⟨i, hi, rfl, r, hr, by rw [hts_d, hts_ti], Or.inr ⟨rfl, by omega⟩⟩

/-- Helper: `Visited` at `(i, essOffset (i + 1))` equals `Visited` at `(i + 1, essOffset (i + 1))`.
-/
private theorem visited_end_iff_succ {ps ts : List ℕ} {ess : ℕ → List ℕ} {i v j : ℕ}
    (hi : i < ps.length) :
    Visited ps ts ess i (essOffset ps ess (i + 1)) v j ↔
      Visited ps ts ess (i + 1) (essOffset ps ess (i + 1)) v j := by
  have hsucc := essOffset_succ (ess := ess) hi
  constructor <;> rintro ⟨p, hp, hpeq, r, hr, hget, hord⟩
  · refine ⟨p, hp, hpeq, r, hr, hget, ?_⟩
    rcases hord with hlt | ⟨rfl, _⟩ <;> exact Or.inl (by omega)
  · refine ⟨p, hp, hpeq, r, hr, hget, ?_⟩
    rcases hord with hlt | ⟨rfl, hlt⟩
    · by_cases hpi : p < i
      · exact Or.inl hpi
      · have hpeq' : p = i := by omega
        subst hpeq'
        exact Or.inr ⟨rfl, by omega⟩
    · omega

/-- Helper: `pos_at` invariant of `MatInv` advances from `e` to `e + 1` after updating `ptrMat`
and (when `0 < flow`) `posMat`. -/
private theorem matInv_step_pos {n k f₁ ℓ' i e r a : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {mem : ℕ → ℕ}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hi : i < ps.length) (hr : r < (ess ps[i]).length) (he : e = essOffset ps ess i + r)
    (ht_mem : (ess ps[i])[r] ∈ ts)
    (hmat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i e mem) :
    let ti := ts.idxOf (ess ps[i])[r]
    let mem₁ := Function.update mem (f₁ + n * k + ps[i] * k + ti) a
    let flow := edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
      ps[i] (ess ps[i])[r]
    let mem₂ := if 0 < flow then Function.update mem₁ (f₁ + ps[i] * k + ti) 1 else mem₁
    ∀ v < n, ∀ j (hj : j < ts.length),
      (Visited ps ts ess i (e + 1) v j ∧
        0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v ts[j] ∧
        mem₂ (f₁ + v * k + j) = 1) ∨
      (¬ (Visited ps ts ess i (e + 1) v j ∧
        0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v ts[j]) ∧
        mem₂ (f₁ + v * k + j) = 0) := by
  intro ti mem₁ flow mem₂ v hv j hj
  have hti_lt : ti < k := hk_eq ▸ List.idxOf_lt_length_of_mem ht_mem
  have hts_ti : ts[ti]'(hk_eq.symm ▸ hti_lt) = (ess ps[i])[r] :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem ht_mem)
  have hvis := visited_succ_iff (v := v) hvalid.ts_nodup hi hr he hj ht_mem
  have hpos_ne_ptr : f₁ + v * k + j ≠ f₁ + n * k + ps[i] * k + ti := by
    have := mul_add_lt_mul hv (hk_eq ▸ hj); omega
  by_cases hcur : v = ps[i] ∧ j = ti
  · rcases hcur with ⟨rfl, rfl⟩
    have hflow_eq : edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
        ps[i] ts[ti] = flow := by rw [hts_ti]
    have hvis_cur : Visited ps ts ess i (e + 1) ps[i] ti := hvis.mpr (Or.inr ⟨rfl, rfl⟩)
    by_cases hfl : 0 < flow
    · refine Or.inl ⟨hvis_cur, hflow_eq.symm ▸ hfl, ?_⟩
      simp only [mem₂, hfl, ↓reduceIte, Function.update_self]
    · refine Or.inr ⟨fun h => hfl (hflow_eq ▸ h.right), ?_⟩
      simp only [mem₂, hfl, ↓reduceIte, mem₁, Function.update_of_ne hpos_ne_ptr]
      rcases hmat.pos_at ps[i] hv ti hj with ⟨_, hpos, _⟩ | ⟨_, h0⟩
      · exact absurd (hflow_eq ▸ hpos) hfl
      · exact h0
  · have hne_pos : f₁ + v * k + j ≠ f₁ + ps[i] * k + ti := fun heq =>
      hcur (eq_of_mul_add_eq (hk_eq ▸ hj) hti_lt (by omega))
    have hm_eq : mem₂ (f₁ + v * k + j) = mem (f₁ + v * k + j) := by
      by_cases hfl : 0 < flow
      · simp only [mem₂, hfl, ↓reduceIte, Function.update_of_ne hne_pos, mem₁,
          Function.update_of_ne hpos_ne_ptr]
      · simp only [mem₂, hfl, ↓reduceIte, mem₁, Function.update_of_ne hpos_ne_ptr]
    have hvis_iff : Visited ps ts ess i (e + 1) v j ↔ Visited ps ts ess i e v j := by
      rw [hvis]; exact ⟨fun h => h.resolve_right hcur, Or.inl⟩
    rw [hm_eq]
    rcases hmat.pos_at v hv j hj with ⟨hv', hfl', hm1⟩ | ⟨hnot', hm0⟩
    · exact Or.inl ⟨hvis_iff.mpr hv', hfl', hm1⟩
    · exact Or.inr ⟨fun h => hnot' ⟨hvis_iff.mp h.left, h.right⟩, hm0⟩

/-- Helper: `ptr_at` invariant of `MatInv` advances from `e` to `e + 1`. -/
private theorem matInv_step_ptr {n k f₁ ℓ' i e r a : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {mem : ℕ → ℕ}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hi : i < ps.length) (hr : r < (ess ps[i]).length) (he : e = essOffset ps ess i + r)
    (ht_mem : (ess ps[i])[r] ∈ ts) (ha_pos : 0 < a)
    (ha_end : a + (encodeNum ℓ'
      (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
        ps[i] (ess ps[i])[r])).length ≤ f₁)
    (ha_holds : HoldsNum mem a ℓ'
      (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
        ps[i] (ess ps[i])[r]))
    (hmat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i e mem) :
    let ti := ts.idxOf (ess ps[i])[r]
    let mem₁ := Function.update mem (f₁ + n * k + ps[i] * k + ti) a
    let flow := edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
      ps[i] (ess ps[i])[r]
    let mem₂ := if 0 < flow then Function.update mem₁ (f₁ + ps[i] * k + ti) 1 else mem₁
    ∀ v < n, ∀ j (hj : j < ts.length),
      let b := mem₂ (f₁ + n * k + v * k + j)
      (¬ Visited ps ts ess i (e + 1) v j ∧ b = 0) ∨
        (Visited ps ts ess i (e + 1) v j ∧ 0 < b ∧
          HoldsNum mem₂ b ℓ'
            (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v ts[j]) ∧
          b + (encodeNum ℓ'
            (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v
              ts[j])).length ≤ f₁) := by
  intro ti mem₁ flow mem₂ v hv j hj
  have hti_lt : ti < k := hk_eq ▸ List.idxOf_lt_length_of_mem ht_mem
  have hv_lt : ps[i] < n := hvalid.ps_lt ps[i] (List.getElem_mem hi)
  have hvk_lt : ps[i] * k + ti < n * k := mul_add_lt_mul hv_lt hti_lt
  have hts_ti : ts[ti]'(hk_eq.symm ▸ hti_lt) = (ess ps[i])[r] :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem ht_mem)
  have hframe_mem₂ : MemUnchangedOutside mem mem₂ f₁ (f₁ + 2 * (n * k)) := by
    have h1 : MemUnchangedOutside mem mem₁ f₁ (f₁ + 2 * (n * k)) :=
      (MemUnchangedOutside.refl mem _ _).update (by omega) (by omega)
    by_cases hfl : 0 < flow
    · simp only [mem₂, hfl, ↓reduceIte]; exact h1.update (by omega) (by omega)
    · simp only [mem₂, hfl, ↓reduceIte]; exact h1
  have hvis := visited_succ_iff (v := v) hvalid.ts_nodup hi hr he hj ht_mem
  have hptr_ne_pos : f₁ + n * k + v * k + j ≠ f₁ + ps[i] * k + ti := by omega
  have hm2_ptr : mem₂ (f₁ + n * k + v * k + j) = mem₁ (f₁ + n * k + v * k + j) := by
    by_cases hfl : 0 < flow
    · simp only [mem₂, hfl, ↓reduceIte, Function.update_of_ne hptr_ne_pos]
    · simp only [mem₂, hfl, ↓reduceIte]
  dsimp only; rw [hm2_ptr]
  by_cases hcur : v = ps[i] ∧ j = ti
  · rcases hcur with ⟨rfl, rfl⟩
    rw [show mem₁ (f₁ + n * k + ps[i] * k + ti) = a from Function.update_self _ _ _]
    refine Or.inr ⟨hvis.mpr (Or.inr ⟨rfl, rfl⟩), ha_pos, ?_, by rw [hts_ti]; exact ha_end⟩
    rw [hts_ti]
    exact ha_holds.of_memUnchangedOutside_left hframe_mem₂
      (by rw [encodeNum_length] at ha_end; omega)
  · have hne_ptr : f₁ + n * k + v * k + j ≠ f₁ + n * k + ps[i] * k + ti := fun heq =>
      hcur (eq_of_mul_add_eq (hk_eq ▸ hj) hti_lt (by omega))
    rw [show mem₁ (f₁ + n * k + v * k + j) = mem (f₁ + n * k + v * k + j) from
      Function.update_of_ne hne_ptr _ _]
    have hvis_iff : Visited ps ts ess i (e + 1) v j ↔ Visited ps ts ess i e v j := by
      rw [hvis]; exact ⟨fun h => h.resolve_right hcur, Or.inl⟩
    rcases hmat.ptr_at v hv j hj with ⟨hnv, ha0⟩ | ⟨hv', hpos', hnum', hle'⟩
    · exact Or.inl ⟨fun h => hnv (hvis_iff.mp h), ha0⟩
    · exact Or.inr ⟨hvis_iff.mpr hv', hpos',
        hnum'.of_memUnchangedOutside_left hframe_mem₂ (by rw [encodeNum_length] at hle'; omega),
        hle'⟩

/-- Helper: updating `ptrMat[v * k + ti]` and (when `0 < flow`) `posMat[v * k + ti]` advances
`MatInv` from `e` to `e + 1`. -/
private theorem matInv_step {n k f₁ ℓ' i e r a : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {mem : ℕ → ℕ}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hi : i < ps.length) (hr : r < (ess ps[i]).length) (he : e = essOffset ps ess i + r)
    (ht_mem : (ess ps[i])[r] ∈ ts) (ha_pos : 0 < a)
    (ha_end : a + (encodeNum ℓ'
      (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
        ps[i] (ess ps[i])[r])).length ≤ f₁)
    (ha_holds : HoldsNum mem a ℓ'
      (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
        ps[i] (ess ps[i])[r]))
    (hmat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i e mem) :
    let ti := ts.idxOf (ess ps[i])[r]
    let mem₁ := Function.update mem (f₁ + n * k + ps[i] * k + ti) a
    let flow := edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
      ps[i] (ess ps[i])[r]
    let mem₂ := if 0 < flow then Function.update mem₁ (f₁ + ps[i] * k + ti) 1 else mem₁
    MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i (e + 1) mem₂ :=
  ⟨matInv_step_pos hvalid hk_eq hi hr he ht_mem hmat,
   matInv_step_ptr hvalid hk_eq hi hr he ht_mem ha_pos ha_end ha_holds hmat⟩

/-- Helper: `MatInv` at `i = ps.length` implies `HoldsPosMatrix` and `HoldsFlowPtrMatrix`. -/
private theorem holdsMatrices_of_matInv_end {n k f₁ ℓ' : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {mem : ℕ → ℕ}
    (hmat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals ps.length
      (essOffset ps ess ps.length) mem)
    (hts_lt : ∀ t ∈ ts, t < n) :
    HoldsPosMatrix mem f₁ n k ts (splitMatrixOfFlow n ps ts caps weight crt ess vals) ∧
      HoldsFlowPtrMatrix mem (f₁ + n * k) n k ℓ' (f₁ + 2 * (n * k)) ts
        (splitCostFlowInstance n ps ts caps weight crt ess).edges vals := by
  have hvis_iff : ∀ v j (hj : j < ts.length),
      Visited ps ts ess ps.length (essOffset ps ess ps.length) v j ↔ v ∈ ps ∧ ts[j] ∈ ess v := by
    intro v j hj
    constructor
    · rintro ⟨p, hp, rfl, r, hr, hget, _⟩
      rw [List.getD_eq_getElem _ _ hj] at hget
      exact ⟨List.getElem_mem hp, hget ▸ List.getElem_mem hr⟩
    · rintro ⟨hv, ht⟩
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem ht
      exact ⟨p, hp, rfl, r, hr, by rw [List.getD_eq_getElem _ _ hj, hget], Or.inl hp⟩
  refine ⟨⟨fun v hv j hj _ => ?_⟩, ⟨fun v hv j hj _ => ?_⟩⟩
  · rw [entry_splitMatrixOfFlow hv (hts_lt ts[j] (List.getElem_mem hj))]
    rcases hmat.pos_at v hv j hj with ⟨_, hpos, hm1⟩ | ⟨hnot, hm0⟩
    · simp only [hpos, ↓reduceIte, hm1]
    · by_cases hpos : 0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
          vals v ts[j]
      · exfalso
        have hnot_mem : ¬ (v ∈ ps ∧ ts[j] ∈ ess v) := fun h =>
          hnot ⟨(hvis_iff v j hj).mpr h, hpos⟩
        have hzero := edgeFlowOn_splitCost_eq_zero (n := n) (ps := ps) (ts := ts) (caps := caps)
          (weight := weight) (crt := crt) (ess := ess) (vals := vals) hv
          (hts_lt ts[j] (List.getElem_mem hj)) hnot_mem
        omega
      · simp only [hpos, ↓reduceIte, hm0]
  · rcases hmat.ptr_at v hv j hj with ⟨hnv, ha0⟩ | ⟨_, hpos, hnum, hle⟩
    · have hnot : ¬ (v ∈ ps ∧ ts[j] ∈ ess v) := fun h => hnv ((hvis_iff v j hj).mpr h)
      have hzero := edgeFlowOn_splitCost_eq_zero (n := n) (ps := ps) (ts := ts) (caps := caps)
        (weight := weight) (crt := crt) (ess := ess) (vals := vals) hv
        (hts_lt ts[j] (List.getElem_mem hj)) hnot
      exact Or.inl ⟨ha0, hzero⟩
    · exact Or.inr ⟨hpos, hnum, by omega⟩

/-- Bundled facts about the current edge `e = essOffset i + r` in `inner_body_spec`. -/
private structure EdgeLookup (n eTgt tIdx f₀ f₁ ℓ' i : ℕ)
    (ps ts caps : List ℕ) (hi : i < ps.length) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ)
    (ess : ℕ → List ℕ) (vals : List ℤ) (e r a : ℕ) (s : Data 33) : Prop where
  r_lt : r < (ess ps[i]).length
  e_eq : e = essOffset ps ess i + r
  t_mem : (ess ps[i])[r]'r_lt ∈ ts
  a_pos : 0 < a
  a_end_le : a + (encodeNum ℓ' (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
    vals ps[i] ((ess ps[i])[r]'r_lt))).length ≤ f₁
  a_num : HoldsNum s.mem a ℓ' (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
    vals ps[i] ((ess ps[i])[r]'r_lt))
  read_a : s.mem (f₀ + (ps.length + e)) = a
  read_t : s.mem (eTgt + e) = (ess ps[i])[r]'r_lt
  read_ti : s.mem (tIdx + (ess ps[i])[r]'r_lt) = ts.idxOf ((ess ps[i])[r]'r_lt)
  len_iff : 0 < s.mem (a + 1) ↔
    0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
      ps[i] ((ess ps[i])[r]'r_lt)
  a_lt_f1 : a + 1 < f₁
  e_lt_m : ps.length + e < (splitCostFlowInstance n ps ts caps weight crt ess).m
  e_lt_tot : e < essTotal ps ess

/-- Helper deriving `EdgeLookup` from `InnerInv` and the answer-indexing invariants. -/
private theorem mk_edgeLookup {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i : ℕ}
    {ps ts caps : List ℕ} {hi : i < ps.length} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {vals : List ℤ} {m₀ m₁ : ℕ → ℕ} {e : ℕ} {s : Data 33}
    (hvalid : SplitCostNetValid n ps ts caps ess)
    (hvals_len : vals.length = (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (hvals_nn : ∀ j (hj : j < vals.length), 0 ≤ vals[j])
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hm1_frame : MemUnchangedOutside m₀ m₁ f₀ f₁)
    (hf0_le : f₀ + (splitCostFlowInstance n ps ts caps weight crt ess).m = f₁)
    (haddr_eq : ∀ j, j < vals.length → m₁ (f₀ + j) = oAddr + 2 + encodeIntOffset ℓ' vals j)
    (haddr_holds : ∀ j (hj : j < vals.length), HoldsInt m₁ (m₁ (f₀ + j)) ℓ' vals[j])
    (haddr_end : ∀ j (hj : j < vals.length), m₁ (f₀ + j) + 2 + intDigits ℓ' vals[j] ≤ f₀)
    (hs : InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
      e s)
    (hlt : e < essOffset ps ess (i + 1)) :
    EdgeLookup n eTgt tIdx f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals e
      (e - essOffset ps ess i) (m₁ (f₀ + (ps.length + e))) s := by
  have hsucc := essOffset_succ (ess := ess) hi
  have hr : e - essOffset ps ess i < (ess ps[i]).length := by have := hs.e_ge; omega
  have he_eq : e = essOffset ps ess i + (e - essOffset ps ess i) := by have := hs.e_ge; omega
  have he_tot : e < essTotal ps ess := lt_of_lt_of_le hlt (essOffset_le_essTotal ps ess (i + 1))
  have hm_eq := splitCostFlowInstance_m (n := n) (ps := ps) (ts := ts) (caps := caps)
    (weight := weight) (crt := crt) (ess := ess) hvalid.caps_length
  have he_m : ps.length + e < (splitCostFlowInstance n ps ts caps weight crt ess).m := by
    have : essTotal ps ess = (ps.map fun v => (ess v).length).sum := rfl; omega
  have he_vals : ps.length + e < vals.length := hvals_len ▸ he_m
  have hflow_eq : edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
      ps[i] (ess ps[i])[e - essOffset ps ess i] = (vals[ps.length + e]'he_vals).toNat := by
    have h1 := edgeFlowOn_splitCost_eq_getElem (n := n) (ps := ps) (ts := ts) (caps := caps)
      (weight := weight) (crt := crt) (ess := ess) (vals := vals) hvalid hvals_len hi hr
    have hidx : ps.length + essOffset ps ess i + (e - essOffset ps ess i) = ps.length + e := by
      omega
    simpa only [hidx] using h1
  have ha_val := haddr_eq (ps.length + e) he_vals
  have ha_end0 := haddr_end (ps.length + e) he_vals
  have ha_holds_s : HoldsInt s.mem (m₁ (f₀ + (ps.length + e))) ℓ' (vals[ps.length + e]'he_vals) :=
    (haddr_holds (ps.length + e) he_vals).of_memUnchangedOutside_left hs.frame (by omega)
  have hval_nn := hvals_nn (ps.length + e) he_vals
  have ht_ts : (ess ps[i])[e - essOffset ps ess i] ∈ ts :=
    hvalid.ess_subset ps[i] (List.getElem_mem hi) _ (List.getElem_mem hr)
  have ht_lt : (ess ps[i])[e - essOffset ps ess i] < n := hvalid.ts_lt _ ht_ts
  refine ⟨hr, he_eq, ht_ts, by omega, ?_,
    hflow_eq ▸ holdsNum_toNat_of_holdsInt hval_nn ha_holds_s, hs.frame.eq_of_lt (by omega),
    by rw [hs.frame.eq_of_lt (by omega), hm1_frame.eq_of_lt (by omega)]
       conv_lhs => rw [he_eq]
       exact hess.target_at hi hr,
    by rw [hs.frame.eq_of_lt (by omega), hm1_frame.eq_of_lt (by omega)]
       exact htidx.at_mem hvalid.ts_lt ht_ts,
    by rw [hflow_eq]; exact len_pos_iff_toNat_pos hval_nn ha_holds_s, by omega, he_m, he_tot⟩
  rw [encodeNum_length, hflow_eq]
  have : numDigits ℓ' (vals[ps.length + e]'he_vals).toNat =
      intDigits ℓ' (vals[ps.length + e]'he_vals) := by
    rw [← intDigits_natCast, Int.toNat_of_nonneg hval_nn]
  omega

/-- Helper: `Fixed` is preserved by setting any scratch register `r ≥ 15`. -/
private theorem Fixed.of_set_ge {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ : ℕ} {ps : List ℕ}
    {s : Data 33} (h : Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps s) {r : Fin 33} {v : ℕ}
    (hr : 15 ≤ r.1) : Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps (s.set r v) :=
  have hne : ∀ q : Fin 33, q.1 < 15 → q ≠ r := fun q hq heq => by subst heq; omega
  ⟨by rw [Data.set_regs, Function.update_of_ne (hne nReg (by decide))]; exact h.n_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne kReg (by decide))]; exact h.k_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne psLen (by decide))]; exact h.psLen_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne psAddr (by decide))]; exact h.psAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne essOff (by decide))]; exact h.essOff_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne essTgt (by decide))]; exact h.essTgt_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne termIdx (by decide))]; exact h.termIdx_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne outAddr (by decide))]; exact h.outAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne feasible (by decide))]; exact h.feasible_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne addrArr (by decide))]; exact h.addrArr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne posAddr (by decide))]; exact h.posAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne ptrAddr (by decide))]; exact h.ptrAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne fr (by decide))]; exact h.fr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne zero (by decide))]; exact h.zero_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne one (by decide))]; exact h.one_eq⟩

/-- Helper: `Fixed` is preserved by writing to memory. -/
private theorem Fixed.of_write {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ : ℕ} {ps : List ℕ}
    {s : Data 33} (h : Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps s) (a v : ℕ) :
    Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps (s.write a v) :=
  ⟨by rw [Data.write_regs]; exact h.n_eq, by rw [Data.write_regs]; exact h.k_eq,
   by rw [Data.write_regs]; exact h.psLen_eq, by rw [Data.write_regs]; exact h.psAddr_eq,
   by rw [Data.write_regs]; exact h.essOff_eq, by rw [Data.write_regs]; exact h.essTgt_eq,
   by rw [Data.write_regs]; exact h.termIdx_eq, by rw [Data.write_regs]; exact h.outAddr_eq,
   by rw [Data.write_regs]; exact h.feasible_eq, by rw [Data.write_regs]; exact h.addrArr_eq,
   by rw [Data.write_regs]; exact h.posAddr_eq, by rw [Data.write_regs]; exact h.ptrAddr_eq,
   by rw [Data.write_regs]; exact h.fr_eq, by rw [Data.write_regs]; exact h.zero_eq,
   by rw [Data.write_regs]; exact h.one_eq⟩

/-- Helper: `InnerInv` update for both branches of `inner_body_spec`. -/
private theorem inner_body_inv_step {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i : ℕ}
    {ps ts caps : List ℕ} {hi : i < ps.length} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {vals : List ℤ} {m₁ : ℕ → ℕ} {s z : Data 33}
    (hs : InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
      (s.regs eReg) s)
    (hlt : s.regs eReg < essOffset ps ess (i + 1))
    (hfix : Fixed n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ps z)
    (hi_eq : z.regs iReg = i) (hvk_eq : z.regs vkReg = ps[i]'hi * k)
    (heEnd : z.regs eEnd = essOffset ps ess (i + 1))
    (hmat : MatInv n k f₁ ℓ' ps ts caps weight crt ess vals i (s.regs eReg + 1) z.mem)
    (hfrm : MemUnchangedOutside m₁ z.mem f₁ (f₁ + 2 * (n * k)))
    (he_eq : z.regs eReg = s.regs eReg + 1) :
    InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
      (s.regs eReg + 1) z ∧ z.regs eReg = s.regs eReg + 1 :=
  ⟨⟨hfix, hi_eq, hvk_eq, heEnd, by have := hs.e_ge; omega, by omega, hmat, hfrm⟩, he_eq⟩

/-- Helper: word-size fit bounds for one iteration of `ExtractMatrices.innerBody`. -/
private theorem inner_body_fits {n k eTgt tIdx f₀ f₁ w pLen tot m e vk t ti a : ℕ}
    (ht_lt : t < n) (hvk_lt : vk + ti < n * k)
    (hess_tgt_le : eTgt + tot ≤ f₀) (htidx_le : tIdx + n ≤ f₀)
    (hf0_le : f₀ + m = f₁) (he_tot : e < tot) (he_m : pLen + e < m) (ha_lt_f1 : a + 1 < f₁)
    (hfit : Fits w (f₁ + 2 * (n * k))) :
    Fits w (pLen + e) ∧ Fits w (f₀ + (pLen + e)) ∧ Fits w (eTgt + e) ∧ Fits w (tIdx + t) ∧
      Fits w (f₁ + n * k + vk) ∧ Fits w (f₁ + n * k + vk + ti) ∧ Fits w (a + 1) ∧
      Fits w (f₁ + vk) ∧ Fits w (f₁ + vk + ti) ∧ Fits w (e + 1) :=
  ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
   hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
   hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- One iteration of `ExtractMatrices.innerBody` takes at most `18` instructions. -/
private theorem inner_body_spec {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i w : ℕ}
    {ps ts caps : List ℕ} {hi : i < ps.length} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {vals : List ℤ} {m₀ m₁ : ℕ → ℕ}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hvals_len : vals.length = (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (hvals_nn : ∀ j (hj : j < vals.length), 0 ≤ vals[j])
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hm1_frame : MemUnchangedOutside m₀ m₁ f₀ f₁)
    (hf0_le : f₀ + (splitCostFlowInstance n ps ts caps weight crt ess).m = f₁)
    (haddr_eq : ∀ j, j < vals.length → m₁ (f₀ + j) = oAddr + 2 + encodeIntOffset ℓ' vals j)
    (haddr_holds : ∀ j (hj : j < vals.length), HoldsInt m₁ (m₁ (f₀ + j)) ℓ' vals[j])
    (haddr_end : ∀ j (hj : j < vals.length), m₁ (f₀ + j) + 2 + intDigits ℓ' vals[j] ≤ f₀)
    (hfit : Fits w (f₁ + 2 * (n * k)))
    {s : Data 33}
    (hs : InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
      (s.regs eReg) s)
    (hlt : s.regs eReg < essOffset ps ess (i + 1)) :
    ∃ z, ExecWithin w innerBody s z 18 ∧
      InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
        (s.regs eReg + 1) z ∧
      z.regs eReg = s.regs eReg + 1 := by
  have lk := mk_edgeLookup hvalid hvals_len hvals_nn hess hess_tgt_le htidx htidx_le hm1_frame
    hf0_le haddr_eq haddr_holds haddr_end hs hlt
  have hv_lt : ps[i] < n := hvalid.ps_lt ps[i] (List.getElem_mem hi)
  have ht_lt : (ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt < n := hvalid.ts_lt _ lk.t_mem
  have hti_lt : ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt) < k :=
    hk_eq ▸ List.idxOf_lt_length_of_mem lk.t_mem
  have hvk_lt : ps[i] * k + ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt) <
      n * k := mul_add_lt_mul hv_lt hti_lt
  have hlen_read : Function.update s.mem
      (f₁ + n * k + ps[i] * k + ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt))
      (m₁ (f₀ + (ps.length + s.regs eReg))) (m₁ (f₀ + (ps.length + s.regs eReg)) + 1) =
      s.mem (m₁ (f₀ + (ps.length + s.regs eReg)) + 1) :=
    Function.update_of_ne (by have := lk.a_lt_f1; omega) _ _
  have hmat' := matInv_step hvalid hk_eq hi lk.r_lt lk.e_eq lk.t_mem lk.a_pos lk.a_end_le lk.a_num
    hs.mat
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10⟩ := inner_body_fits
    ht_lt hvk_lt hess_tgt_le htidx_le hf0_le lk.e_lt_tot lk.e_lt_m lk.a_lt_f1 hfit
  refine WP.exists_execWithin ?_
  unfold innerBody
  wram_exec [hs.fixed.psLen_eq, hs.fixed.addrArr_eq, hs.fixed.essTgt_eq, hs.fixed.termIdx_eq,
    hs.fixed.ptrAddr_eq, hs.fixed.posAddr_eq, hs.fixed.zero_eq, hs.fixed.one_eq, hs.vk_eq,
    lk.read_a, lk.read_t, lk.read_ti, hlen_read,
    hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
  · simp only [Data.set_mem, Data.write_mem, hlen_read] at hc
    have hpos_fl := lk.len_iff.mp hc; simp only [hpos_fl, ↓reduceIte] at hmat'
    exact inner_body_inv_step hs hlt
      (by repeat (first | exact hs.fixed | refine Fixed.of_set_ge ?_ (by decide) |
          refine Fixed.of_write ?_ _ _))
      (by wram_simp [hs.i_eq]) (by wram_simp [hs.vk_eq]) (by wram_simp [hs.eEnd_eq])
      (by simpa only [Data.set_mem, Data.write_mem] using hmat')
      (by wram_simp; exact (hs.frame.update (by omega) (by omega)).update (by omega) (by omega))
      (by wram_simp)
  · simp only [Data.set_mem, Data.write_mem, hlen_read] at hc
    have hnot_fl : ¬ 0 < edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals
        ps[i] ((ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt) :=
      fun h => hc (lk.len_iff.mpr h)
    simp only [hnot_fl, ↓reduceIte] at hmat'
    exact inner_body_inv_step hs hlt
      (by repeat (first | exact hs.fixed | refine Fixed.of_set_ge ?_ (by decide) |
          refine Fixed.of_write ?_ _ _))
      (by wram_simp [hs.i_eq]) (by wram_simp [hs.vk_eq]) (by wram_simp [hs.eEnd_eq])
      (by simpa only [Data.set_mem, Data.write_mem] using hmat')
      (by wram_simp; exact hs.frame.update (by omega) (by omega)) (by wram_simp)

/-- Setup step of `ExtractMatrices.outerBody`: load `vk`, `e`, and `eEnd` and enter `InnerInv`. -/
private theorem outer_setup {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i w : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {m₁ : ℕ → ℕ} {s : Data 33} (hi : i < ps.length)
    (hs : OuterInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' ps ts caps weight crt ess vals m₁ i s)
    (hi_eq : s.regs iReg = i) (hv_read : s.mem (pAddr + i) = ps[i])
    (he0_read : s.mem (eOff + i) = essOffset ps ess i)
    (he1_read : s.mem (eOff + i + 1) = essOffset ps ess (i + 1))
    (hf1 : Fits w (pAddr + i)) (hf2 : Fits w (ps[i] * k)) (hf3 : Fits w (eOff + i + 1)) :
    ∃ s₁, ExecWithin w
      (ram[ tmp1 ← psAddr + iReg; vkReg ← *tmp1; vkReg ← vkReg * kReg;
            tmp1 ← essOff + iReg; eReg ← *tmp1; tmp1 ← tmp1 + one; eEnd ← *tmp1 ] :
        Code .standard 33) s s₁ 7 ∧
      InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
        (essOffset ps ess i) s₁ ∧ s₁.regs eReg = essOffset ps ess i := by
  have hsucc := essOffset_succ (ess := ess) hi
  have hf_e0 : Fits w (eOff + i) := hf3.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hs.fixed.psAddr_eq, hs.fixed.k_eq, hs.fixed.essOff_eq, hs.fixed.one_eq, hi_eq,
    hv_read, he0_read, he1_read, hf1, hf2, hf_e0, hf3]
  refine ⟨⟨((((((hs.fixed.of_set_ge (by decide)).of_set_ge (by decide)).of_set_ge
      (by decide)).of_set_ge (by decide)).of_set_ge (by decide)).of_set_ge
      (by decide)).of_set_ge (by decide),
    by wram_simp [hi_eq], by wram_simp, by wram_simp, le_rfl, by omega, hs.mat, hs.frame⟩,
    by wram_simp⟩

/-- Finish step of `ExtractMatrices.outerBody`: increment `iReg` and lift `InnerInv` to
`OuterInv (i + 1)`. -/
private theorem outer_finish {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i w : ℕ}
    {ps ts caps : List ℕ} {hi : i < ps.length} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {vals : List ℤ} {m₁ : ℕ → ℕ} {s₂ : Data 33} (hf_i1 : Fits w (i + 1))
    (hinv2 : InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hi weight crt ess vals m₁
      (essOffset ps ess (i + 1)) s₂) :
    ∃ z, ExecWithin w (ram[ iReg ← iReg + one ] : Code .standard 33) s₂ z 1 ∧
      OuterInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' ps ts caps weight crt ess vals m₁ (i + 1) z ∧
      z.regs iReg = i + 1 := by
  refine WP.exists_execWithin ?_
  wram_exec [hinv2.i_eq, hinv2.fixed.one_eq, hf_i1]
  refine ⟨⟨hinv2.fixed.of_set_ge (by decide), ?_, hinv2.frame⟩, by wram_simp⟩
  refine ⟨fun v hv j hj => ?_, fun v hv j hj => ?_⟩
  · simpa only [Data.set_mem, visited_end_iff_succ hi] using hinv2.mat.pos_at v hv j hj
  · simpa only [Data.set_mem, visited_end_iff_succ hi] using hinv2.mat.ptr_at v hv j hj

/-- One iteration of `ExtractMatrices.outerBody` takes at most `20 * k + 10` instructions. -/
private theorem outer_body_spec {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' w : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {m₀ m₁ : ℕ → ℕ}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hvals_len : vals.length = (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (hvals_nn : ∀ j (hj : j < vals.length), 0 ≤ vals[j])
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hps_le : pAddr + ps.length ≤ f₀)
    (hess_off_le : eOff + (ps.length + 1) ≤ f₀) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hm1_frame : MemUnchangedOutside m₀ m₁ f₀ f₁)
    (hf0_le : f₀ + (splitCostFlowInstance n ps ts caps weight crt ess).m = f₁)
    (haddr_eq : ∀ j, j < vals.length → m₁ (f₀ + j) = oAddr + 2 + encodeIntOffset ℓ' vals j)
    (haddr_holds : ∀ j (hj : j < vals.length), HoldsInt m₁ (m₁ (f₀ + j)) ℓ' vals[j])
    (haddr_end : ∀ j (hj : j < vals.length), m₁ (f₀ + j) + 2 + intDigits ℓ' vals[j] ≤ f₀)
    (hfit : Fits w (f₁ + 2 * (n * k)))
    {s : Data 33}
    (hs : OuterInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' ps ts caps weight crt ess vals m₁
      (s.regs iReg) s)
    (hlt : s.regs iReg < ps.length) :
    ∃ z, ExecWithin w outerBody s z (20 * k + 10) ∧
      OuterInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' ps ts caps weight crt ess vals m₁
        (s.regs iReg + 1) z ∧
      z.regs iReg = s.regs iReg + 1 := by
  set i := s.regs iReg with hi_def
  have hv_lt : ps[i] < n := hvalid.ps_lt ps[i] (List.getElem_mem hlt)
  have hv_read : s.mem (pAddr + i) = ps[i] := by
    rw [hs.frame.eq_of_lt (by omega), hm1_frame.eq_of_lt (by omega)]; exact hess.ps_holds.get i hlt
  have he0_read : s.mem (eOff + i) = essOffset ps ess i := by
    rw [hs.frame.eq_of_lt (by omega), hm1_frame.eq_of_lt (by omega)]; exact hess.offs i (by omega)
  have he1_read : s.mem (eOff + i + 1) = essOffset ps ess (i + 1) := by
    rw [hs.frame.eq_of_lt (by omega), hm1_frame.eq_of_lt (by omega), Nat.add_assoc]
    exact hess.offs (i + 1) (by omega)
  have hvk_le : ps[i] * k ≤ n * k := Nat.mul_le_mul_right k hv_lt.le
  have hsucc := essOffset_succ (ess := ess) hlt
  obtain ⟨s₁, hs1, hinv1, he1⟩ := outer_setup hlt hs hi_def.symm hv_read he0_read he1_read
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  obtain ⟨s₂, hs2, hinv2, _⟩ := ExecWithin.loop_count (w := w) (N := essOffset ps ess (i + 1))
    (T := 18) (x := s₁) (index := eReg) (limit := eEnd) (body := innerBody)
    (InnerInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁ ℓ' i ps ts caps hlt weight crt ess vals m₁)
    (fun _ ht => ht.eEnd_eq)
    (fun _ ht hlt' => inner_body_spec hvalid hk_eq hvals_len hvals_nn hess hess_tgt_le htidx
      htidx_le hm1_frame hf0_le haddr_eq haddr_holds haddr_end hfit ht hlt')
    (by rw [he1]; omega) (he1 ▸ hinv1)
  obtain ⟨z, hz, hout, hi_next⟩ := outer_finish (hfit.of_le (by omega)) hinv2
  have hess_le_k : (ess ps[i]).length ≤ k := by
    rw [← hk_eq]
    have hcard : (ess ps[i]).toFinset.card ≤ ts.toFinset.card :=
      Finset.card_le_card fun t ht =>
        List.mem_toFinset.mpr (hvalid.ess_subset ps[i] (List.getElem_mem hlt) t
          (List.mem_toFinset.mp ht))
    rwa [List.toFinset_card_of_nodup (hvalid.ess_nodup ps[i] (List.getElem_mem hlt)),
      List.toFinset_card_of_nodup hvalid.ts_nodup] at hcard
  have hdiff : essOffset ps ess (i + 1) - s₁.regs eReg ≤ k := by rw [he1]; omega
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono (by omega), hout, hi_next⟩

/-- Helper: `ZeroAbove mem f₁` implies the initial matrix invariant `MatInv` at `(0, 0)`. -/
private theorem matInv_zero {n k f₁ ℓ' : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {vals : List ℤ} {mem : ℕ → ℕ}
    (hzero : ZeroAbove mem f₁) :
    MatInv n k f₁ ℓ' ps ts caps weight crt ess vals 0 (essOffset ps ess 0) mem := by
  have hnv : ∀ v j, ¬ Visited ps ts ess 0 (essOffset ps ess 0) v j := by
    rintro v j ⟨p, _, _, r, _, _, hlt | ⟨rfl, hlt⟩⟩
    · omega
    · rw [essOffset_zero] at hlt; omega
  exact ⟨fun v _ j _ => Or.inr ⟨fun h => hnv v j h.left, hzero _ (by omega)⟩,
    fun v _ j _ => Or.inl ⟨hnv v j, hzero _ (by omega)⟩⟩

/-- Execute `fillPhase` in `(20 * k + 12) * ps.length + 7` instructions. -/
private theorem fill_spec {n k pAddr eOff eTgt tIdx oAddr f₀ f₁ w : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {vals : List ℤ} {m₀ : ℕ → ℕ} {x s : Data 33}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hvals_len : vals.length = (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (hvals_nn : ∀ j (hj : j < vals.length), 0 ≤ vals[j])
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hps_le : pAddr + ps.length ≤ f₀)
    (hess_off_le : eOff + (ps.length + 1) ≤ f₀) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hm1_frame : MemUnchangedOutside m₀ s.mem f₀ f₁)
    (hzero : ZeroAbove s.mem f₁)
    (hf0_le : f₀ + (splitCostFlowInstance n ps ts caps weight crt ess).m = f₁)
    (haddr_eq : ∀ j, j < vals.length → s.mem (f₀ + j) = oAddr + 2 +
      encodeIntOffset (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth vals j)
    (haddr_holds : ∀ j (hj : j < vals.length), HoldsInt s.mem (s.mem (f₀ + j))
      (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth vals[j])
    (haddr_end : ∀ j (hj : j < vals.length), s.mem (f₀ + j) + 2 +
      intDigits (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth vals[j] ≤ f₀)
    (hfit : Fits w (f₁ + 2 * (n * k)))
    (hs_n : s.regs nReg = n) (hs_k : s.regs kReg = k) (hs_pl : s.regs psLen = ps.length)
    (hs_pa : s.regs psAddr = pAddr) (hs_eo : s.regs essOff = eOff) (hs_et : s.regs essTgt = eTgt)
    (hs_ti : s.regs termIdx = tIdx) (hs_oa : s.regs outAddr = oAddr)
    (hs_feas : s.regs feasible = 1) (hs_aa : s.regs addrArr = f₀) (hs_fr : s.regs fr = f₁)
    (hs_z : s.regs zero = 0) (hs_1 : s.regs one = 1)
    (hx_n : x.regs nReg = n) (hx_k : x.regs kReg = k) (hx_oa : x.regs outAddr = oAddr)
    (hx_fr : x.regs fr = f₀) (hx_mem : x.mem = m₀)
    {out : List ℕ}
    (hdec : decodeFlowAnswer (splitCostFlowInstance n ps ts caps weight crt ess) out =
      some vals) :
    ∃ y, ExecWithin w fillPhase s y ((20 * k + 12) * ps.length + 7) ∧
      Spec x y n k ps ts caps weight crt ess out := by
  have hf_nk : Fits w (n * k) := hfit.of_le (by omega)
  have hf_ptr : Fits w (f₁ + n * k) := hfit.of_le (by omega)
  have hf_end : Fits w (f₁ + n * k + n * k) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold fillPhase
  wram_exec [hs_n, hs_k, hs_fr, hf_nk, hf_ptr, hf_end]
  refine WP.name fun s₀ hs₀ => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := ps.length) (T := 20 * k + 10)
    (x := s₀) (index := iReg) (limit := psLen) (body := outerBody)
    (OuterInv n k pAddr eOff eTgt tIdx oAddr f₀ f₁
      (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth
      ps ts caps weight crt ess vals s.mem)
    (fun _ ht => ht.fixed.psLen_eq)
    (fun _ ht hlt => outer_body_spec hvalid hk_eq hvals_len hvals_nn hess hps_le hess_off_le
      hess_tgt_le htidx htidx_le hm1_frame hf0_le haddr_eq haddr_holds haddr_end hfit ht hlt)
    (by rw [hs₀]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs₀]
      refine ⟨⟨by wram_simp [hs_n], by wram_simp [hs_k], by wram_simp [hs_pl],
        by wram_simp [hs_pa], by wram_simp [hs_eo], by wram_simp [hs_et], by wram_simp [hs_ti],
        by wram_simp [hs_oa], by wram_simp [hs_feas], by wram_simp [hs_aa], by wram_simp [hs_fr],
        by wram_simp [hs_fr, hs_n, hs_k], by wram_simp [hs_fr, hs_n, hs_k]; omega,
        by wram_simp [hs_z], by wram_simp [hs_1]⟩, matInv_zero hzero,
        MemUnchangedOutside.refl s.mem f₁ (f₁ + 2 * (n * k))⟩)
  refine WP.of_spec hloop fun y ⟨hy, _⟩ => ?_
  have hs0 : s₀.regs iReg = 0 := by rw [hs₀]; wram_simp
  have hT : (ps.length - s₀.regs iReg) * (20 * k + 10 + 2) + 2 + 1 + 1 + 1 + 1 + 1 ≤
      (20 * k + 12) * ps.length + 7 := by
    have h12 : 20 * k + 10 + 2 = 20 * k + 12 := by omega
    rw [hs0, Nat.sub_zero, h12, Nat.mul_comm ps.length]
  obtain ⟨hposM, hptrM⟩ := holdsMatrices_of_matInv_end hy.mat hvalid.ts_lt
  refine ⟨hT, hy.fixed.n_eq.trans hx_n.symm, hy.fixed.k_eq.trans hx_k.symm,
    hy.fixed.outAddr_eq.trans hx_oa.symm, by rw [hy.fixed.fr_eq, hx_fr]; omega,
    by rw [hy.fixed.fr_eq, hx_fr]; omega,
    by rw [hx_mem, hx_fr, hy.fixed.fr_eq]; exact hm1_frame.trans_adj hy.frame (by omega) (by omega),
    Or.inr ⟨hy.fixed.feasible_eq, vals, hdec, by rwa [hy.fixed.posAddr_eq],
      by rwa [hy.fixed.ptrAddr_eq, hy.fixed.fr_eq],
      by rw [hy.fixed.posAddr_eq, hy.fixed.fr_eq]; omega,
      by rw [hy.fixed.ptrAddr_eq, hy.fixed.fr_eq]; omega⟩⟩

/-- Helper: infeasible branch of `ExtractMatrices.exec` after the 4-instruction prologue `s₁`. -/
private theorem exec_infeasible_branch {w n k : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {out : List ℕ} {x s₁ : Data 33}
    (hout_mem : outputList x.mem (x.regs outAddr) = out)
    (hout_le : x.regs outAddr + 1 + out.length ≤ x.regs fr)
    (hout_eq : out = [0])
    (hdec : decodeFlowAnswer (splitCostFlowInstance n ps ts caps weight crt ess) out = none)
    (hfit : Fits w (x.regs fr + (splitCostFlowInstance n ps ts caps weight crt ess).m +
      2 * (n * k)))
    (hs1_mem : s₁.mem = x.mem) (hs1_out : s₁.regs iaOut = x.regs outAddr)
    (hs1_fr : s₁.regs iaFr = x.regs fr) (hs1_z : s₁.regs zero = 0)
    (hs1_low : ∀ r : Fin 33, r.1 < 13 → s₁.regs r = x.regs r) :
    ∃ s₂ s₃ y,
      ExecWithin w (IndexAnswer.program.rename iaBank) s₁ s₂ 9 ∧
      ExecWithin w (ram[ feasible ← iaFeas; addrArr ← iaAddrArr; fr ← iaFr ] :
        Code .standard 33) s₂ s₃ 3 ∧
      ExecWithin w (ram[ if zero < feasible then [ ⟪fillPhase⟫ ] else
        [ posAddr ← fr; ptrAddr ← fr ] ] : Code .standard 33) s₃ y 4 ∧
      Spec x y n k ps ts caps weight crt ess out := by
  have hia := IndexAnswer.exec_infeasible (w := w) (s₁.comap iaBank)
    (by rw [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_out, hout_mem, hout_eq])
    (by rw [Data.comap_regs, hs1_out]; exact hfit.of_le (by omega))
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post iaBank_injective hia
  have hlow2 : ∀ r : Fin 33, r.1 < 22 → s₂.regs r = s₁.regs r := fun r hr =>
    hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [iaBank] at this; omega
  have hs2_mem : s₂.mem = x.mem := hs2_spec.mem.trans hs1_mem
  have hs2_feas : s₂.regs iaFeas = 0 := hs2_spec.feasible_eq
  have hs2_aa : s₂.regs iaAddrArr = x.regs fr := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.addrArr_eq
  have hs2_fr : s₂.regs iaFr = x.regs fr := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.fr_eq
  have hp3 : ∃ s₃, ExecWithin w
      (ram[ feasible ← iaFeas; addrArr ← iaAddrArr; fr ← iaFr ] : Code .standard 33) s₂ s₃ 3 ∧
      s₃.mem = x.mem ∧ s₃.regs feasible = 0 ∧ s₃.regs zero = 0 ∧
      s₃.regs nReg = x.regs nReg ∧ s₃.regs kReg = x.regs kReg ∧
      s₃.regs outAddr = x.regs outAddr ∧ s₃.regs fr = x.regs fr := by
    refine WP.exists_execWithin ?_
    wram_exec [hs2_feas, hs2_aa, hs2_fr]
    exact ⟨hs2_mem, by wram_simp, by wram_simp [hlow2 zero (by decide), hs1_z],
      by wram_simp [hlow2 nReg (by decide), hs1_low nReg (by decide)],
      by wram_simp [hlow2 kReg (by decide), hs1_low kReg (by decide)],
      by wram_simp [hlow2 outAddr (by decide), hs1_low outAddr (by decide)], by wram_simp⟩
  obtain ⟨s₃, hs3, hs3_mem, hs3_feas, hs3_z, hs3_n, hs3_k, hs3_oa, hs3_fr⟩ := hp3
  have hbr : ∃ y, ExecWithin w
      (ram[ if zero < feasible then [ ⟪fillPhase⟫ ] else [ posAddr ← fr; ptrAddr ← fr ] ] :
        Code .standard 33) s₃ y 4 ∧ Spec x y n k ps ts caps weight crt ess out := by
    refine WP.exists_execWithin ?_
    wram_exec [hs3_z, hs3_feas]
    refine ⟨by wram_simp [hs3_n], by wram_simp [hs3_k], by wram_simp [hs3_oa],
      by wram_simp [hs3_fr]; omega, by wram_simp [hs3_fr]; omega, ?_,
      Or.inl ⟨by wram_simp [hs3_feas], hdec⟩⟩
    wram_simp [hs3_mem, hs3_fr]; exact MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr)
  obtain ⟨y, hy, hspec⟩ := hbr
  exact ⟨s₂, s₃, y, hs2, hs3, hy, hspec⟩

/-- Helper: copy `IndexAnswer` output registers back to caller registers. -/
private theorem exec_feasible_copyOut {w n k m : ℕ} {ps : List ℕ} {x s₁ s₂ : Data 33}
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hpsLen : x.regs psLen = ps.length)
    (hs1_z : s₁.regs zero = 0) (hs1_1 : s₁.regs one = 1)
    (hs1_low : ∀ r : Fin 33, r.1 < 13 → s₁.regs r = x.regs r)
    (hlow2 : ∀ r : Fin 33, r.1 < 22 → s₂.regs r = s₁.regs r)
    (hs2_feas : s₂.regs iaFeas = 1) (hs2_aa : s₂.regs iaAddrArr = x.regs fr)
    (hs2_fr : s₂.regs iaFr = x.regs fr + m) :
    ∃ s₃, ExecWithin w
      (ram[ feasible ← iaFeas; addrArr ← iaAddrArr; fr ← iaFr ] : Code .standard 33) s₂ s₃ 3 ∧
      s₃.mem = s₂.mem ∧ s₃.regs nReg = n ∧ s₃.regs kReg = k ∧ s₃.regs psLen = ps.length ∧
      s₃.regs psAddr = x.regs psAddr ∧ s₃.regs essOff = x.regs essOff ∧
      s₃.regs essTgt = x.regs essTgt ∧ s₃.regs termIdx = x.regs termIdx ∧
      s₃.regs outAddr = x.regs outAddr ∧ s₃.regs feasible = 1 ∧ s₃.regs addrArr = x.regs fr ∧
      s₃.regs fr = x.regs fr + m ∧ s₃.regs zero = 0 ∧ s₃.regs one = 1 := by
  refine WP.exists_execWithin ?_
  wram_exec [hs2_feas, hs2_aa, hs2_fr]
  exact ⟨rfl,
    by wram_simp [hlow2 nReg (by decide), hs1_low nReg (by decide), hn],
    by wram_simp [hlow2 kReg (by decide), hs1_low kReg (by decide), hk],
    by wram_simp [hlow2 psLen (by decide), hs1_low psLen (by decide), hpsLen],
    by wram_simp [hlow2 psAddr (by decide), hs1_low psAddr (by decide)],
    by wram_simp [hlow2 essOff (by decide), hs1_low essOff (by decide)],
    by wram_simp [hlow2 essTgt (by decide), hs1_low essTgt (by decide)],
    by wram_simp [hlow2 termIdx (by decide), hs1_low termIdx (by decide)],
    by wram_simp [hlow2 outAddr (by decide), hs1_low outAddr (by decide)],
    by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [hlow2 zero (by decide), hs1_z], by wram_simp [hlow2 one (by decide), hs1_1]⟩

/-- Helper: feasible branch of `ExtractMatrices.exec` after indexing `s₁` into `s₃`. -/
private theorem exec_feasible_index {w n k : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {out : List ℕ} {vals : List ℤ} {x s₁ : Data 33}
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hpsLen : x.regs psLen = ps.length)
    (hout_mem : outputList x.mem (x.regs outAddr) = out)
    (hout_le : x.regs outAddr + 1 + out.length ≤ x.regs fr)
    (hout_eq : out = 1 :: vals.flatMap (MinCostFlow.encodeInt
      (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth))
    (hvals_len : vals.length = (splitCostFlowInstance n ps ts caps weight crt ess).m)
    (hfit : Fits w (x.regs fr + (splitCostFlowInstance n ps ts caps weight crt ess).m +
      2 * (n * k)))
    (hs1_mem : s₁.mem = x.mem) (hs1_out : s₁.regs iaOut = x.regs outAddr)
    (hs1_fr : s₁.regs iaFr = x.regs fr) (hs1_z : s₁.regs zero = 0) (hs1_1 : s₁.regs one = 1)
    (hs1_low : ∀ r : Fin 33, r.1 < 13 → s₁.regs r = x.regs r) :
    ∃ s₂ s₃,
      ExecWithin w (IndexAnswer.program.rename iaBank) s₁ s₂
        (9 * (splitCostFlowInstance n ps ts caps weight crt ess).m + 12) ∧
      ExecWithin w (ram[ feasible ← iaFeas; addrArr ← iaAddrArr; fr ← iaFr ] :
        Code .standard 33) s₂ s₃ 3 ∧
      MemUnchangedOutside x.mem s₃.mem (x.regs fr)
        (x.regs fr + (splitCostFlowInstance n ps ts caps weight crt ess).m) ∧
      (∀ j, j < vals.length → s₃.mem (x.regs fr + j) = x.regs outAddr + 2 +
        encodeIntOffset (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth vals j) ∧
      (∀ j (hj : j < vals.length), HoldsInt s₃.mem (s₃.mem (x.regs fr + j))
        (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth vals[j]) ∧
      (∀ j (hj : j < vals.length), s₃.mem (x.regs fr + j) + 2 +
        intDigits (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth vals[j] ≤
        x.regs fr) ∧
      s₃.regs nReg = n ∧ s₃.regs kReg = k ∧ s₃.regs psLen = ps.length ∧
      s₃.regs psAddr = x.regs psAddr ∧ s₃.regs essOff = x.regs essOff ∧
      s₃.regs essTgt = x.regs essTgt ∧ s₃.regs termIdx = x.regs termIdx ∧
      s₃.regs outAddr = x.regs outAddr ∧ s₃.regs feasible = 1 ∧ s₃.regs addrArr = x.regs fr ∧
      s₃.regs fr = x.regs fr + (splitCostFlowInstance n ps ts caps weight crt ess).m ∧
      s₃.regs zero = 0 ∧ s₃.regs one = 1 := by
  have hlen_out : out.length = 1 + (vals.flatMap (MinCostFlow.encodeInt
      (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth)).length := by
    rw [hout_eq, List.length_cons, Nat.add_comm]
  have hia := IndexAnswer.exec_feasible (w := w)
    (ℓ' := (splitCostFlowInstance n ps ts caps weight crt ess).limbWidth) (zs := vals)
    (s₁.comap iaBank)
    (by rw [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_out, hout_mem, hout_eq])
    (by rw [Data.comap_regs, Data.comap_regs, hs1_out, hs1_fr]; omega)
    (by rw [Data.comap_regs, hs1_fr, hvals_len]; exact hfit.of_le (by omega))
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post iaBank_injective hia
  have hlow2 : ∀ r : Fin 33, r.1 < 22 → s₂.regs r = s₁.regs r := fun r hr =>
    hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [iaBank] at this; omega
  have hs2_aa : s₂.regs iaAddrArr = x.regs fr := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.addrArr_eq
  have hs2_fr : s₂.regs iaFr = x.regs fr +
      (splitCostFlowInstance n ps ts caps weight crt ess).m := by
    have h := hs2_spec.fr_eq; simpa only [Data.comap_regs, hs1_fr, hvals_len] using h
  obtain ⟨s₃, hs3, hs3_mem, hrest⟩ :=
    exec_feasible_copyOut hn hk hpsLen hs1_z hs1_1 hs1_low hlow2 hs2_spec.feasible_eq hs2_aa hs2_fr
  have hs2' : ExecWithin w (IndexAnswer.program.rename iaBank) s₁ s₂
      (9 * (splitCostFlowInstance n ps ts caps weight crt ess).m + 12) := by
    simpa only [hvals_len] using hs2
  refine ⟨s₂, s₃, hs2', hs3, ?_, ?_, ?_, ?_, hrest⟩
  · rw [hs3_mem]; have h := hs2_spec.frame
    simpa only [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr, hvals_len] using h
  · intro j hj; rw [hs3_mem]
    simpa only [Data.comap_mem, Data.comap_regs, hs1_fr, hs1_out] using hs2_spec.entry_eq j hj
  · intro j hj; rw [hs3_mem]
    simpa only [Data.comap_mem, Data.comap_regs, hs1_fr] using hs2_spec.holds_entry j hj
  · intro j hj; rw [hs3_mem]; have h := hs2_spec.entry_end_le j hj
    simp only [Data.comap_mem, Data.comap_regs, hs1_fr, hs1_out] at h; omega

/-- `ExtractMatrices.program` indexes a valid `splitCostFlowInstance` flow answer and extracts
`posMat` and `ptrMat` in `9 * I.m + (20 * k + 12) * ps.length + 30` instructions. -/
theorem exec {w n k : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {out : List ℕ} (x : Data 33)
    (hvalid : SplitCostNetValid n ps ts caps ess)
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hk_eq : ts.length = k)
    (hpsLen : x.regs psLen = ps.length)
    (hess : HoldsEssCSR x.mem (x.regs psAddr) (x.regs essOff) (x.regs essTgt) ps ess)
    (hps_le : x.regs psAddr + ps.length ≤ x.regs fr)
    (hess_off_le : x.regs essOff + (ps.length + 1) ≤ x.regs fr)
    (hess_tgt_le : x.regs essTgt + essTotal ps ess ≤ x.regs fr)
    (htidx : HoldsTermIdx x.mem (x.regs termIdx) n ts)
    (htidx_le : x.regs termIdx + n ≤ x.regs fr)
    (hout_mem : outputList x.mem (x.regs outAddr) = out)
    (hout_ok : (splitCostFlowInstance n ps ts caps weight crt ess).IsCorrectAnswer out)
    (hout_le : x.regs outAddr + 1 + out.length ≤ x.regs fr)
    (hzero : ZeroAbove x.mem (x.regs fr))
    (hfit : Fits w (x.regs fr + (splitCostFlowInstance n ps ts caps weight crt ess).m +
      2 * (n * k))) :
    ∃ y, ExecWithin w program x y
        (9 * (splitCostFlowInstance n ps ts caps weight crt ess).m +
          (20 * k + 12) * ps.length + 30) ∧
      Spec x y n k ps ts caps weight crt ess out := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hp1 : ∃ s₁, ExecWithin w (ram[ zero ← #0; one ← #1; iaOut ← outAddr; iaFr ← fr ] :
      Code .standard 33) x s₁ 4 ∧ s₁.mem = x.mem ∧ s₁.regs iaOut = x.regs outAddr ∧
      s₁.regs iaFr = x.regs fr ∧ s₁.regs zero = 0 ∧ s₁.regs one = 1 ∧
      (∀ r : Fin 33, r.1 < 13 → s₁.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec [hfit1]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
    have h1 : r ≠ zero := fun h => by subst h; simp only [zero] at hr; omega
    have h2 : r ≠ one := fun h => by subst h; simp only [one] at hr; omega
    have h3 : r ≠ iaOut := fun h => by
      subst h; simp only [iaOut, iaBank, IndexAnswer.outAddr] at hr; omega
    have h4 : r ≠ iaFr := fun h => by
      subst h; simp only [iaFr, iaBank, IndexAnswer.fr] at hr; omega
    wram_simp [h1, h2, h3, h4]
  obtain ⟨s₁, hs1, hs1_mem, hs1_out, hs1_fr, hs1_z, hs1_1, hs1_low⟩ := hp1
  rcases splitCost_answer_cases (weight := weight) (crt := crt) hout_ok with
    ⟨hout_eq, hdec⟩ | ⟨vals, hfeas⟩
  · obtain ⟨s₂, s₃, y, hs2, hs3, hy, hspec⟩ := exec_infeasible_branch hout_mem hout_le hout_eq hdec
      hfit hs1_mem hs1_out hs1_fr hs1_z hs1_low
    exact ⟨y, ((hs1.seq (hs2.seq hs3)).seq hy).mono (by omega), hspec⟩
  · obtain ⟨s₂, s₃, hs2, hs3, hs3_frame, haddr_eq, haddr_holds, haddr_end, hs3_n, hs3_k, hs3_pl,
      hs3_pa, hs3_eo, hs3_et, hs3_ti, hs3_oa, hs3_feas, hs3_aa, hs3_fr, hs3_z, hs3_1⟩ :=
      exec_feasible_index hn hk hpsLen hout_mem hout_le hfeas.out_eq hfeas.length_eq hfit hs1_mem
        hs1_out hs1_fr hs1_z hs1_1 hs1_low
    have hfill := fill_spec (x := x) (s := s₃) hvalid hk_eq hfeas.length_eq hfeas.nonneg hess
      hps_le hess_off_le hess_tgt_le htidx htidx_le hs3_frame
      (hzero.of_frontier_step hs3_frame (by omega)) rfl haddr_eq haddr_holds haddr_end
      hfit hs3_n hs3_k hs3_pl hs3_pa hs3_eo hs3_et hs3_ti hs3_oa hs3_feas hs3_aa hs3_fr hs3_z hs3_1
      hn hk rfl rfl rfl hfeas.decode_eq
    have hbr_ex : ∃ y, ExecWithin w
        (ram[ if zero < feasible then [ ⟪fillPhase⟫ ] else [ posAddr ← fr; ptrAddr ← fr ] ] :
          Code .standard 33) s₃ y ((20 * k + 12) * ps.length + 9) ∧
        Spec x y n k ps ts caps weight crt ess out := by
      refine WP.exists_execWithin ?_
      wram_exec [hs3_z, hs3_feas]
      exact WP.of_spec hfill fun y hy => ⟨by omega, hy⟩
    obtain ⟨y, hbr, hspec⟩ := hbr_ex
    exact ⟨y, ((hs1.seq (hs2.seq hs3)).seq hbr).mono (by omega), hspec⟩

end ExtractMatrices

end Papers.arxiv_2608_30945.RAM.SplitCost
