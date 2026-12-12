/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# The condition tests of Algorithm 4 on the word RAM

Implements the three flow-free tests at the start of each step of `GLWeightedPartition`
(`Algorithm.GLWState.stepWith`):

* `isAliveEmptyCode`: tests `S.alive = []` in `O(1)` instructions without modifying memory.
* `findZeroCapCode`: computes `S.capacities.findIdx? (· = 0)` in `O(k + 1)` instructions using the
  `O(1)` multiword zero test `HoldsNum.len_eq_zero_iff`, without modifying memory.
* `findLeafCode`: computes `Algorithm.findLeaf S.adj S.terminals S.nonterminals` (and the unique
  out-neighbour `(S.adj.getD p []).headD 0` when found) in `O(|S.alive| + 1)` instructions without
  modifying memory.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Ops

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Pure helper lemmas for `findIdx?` and `findLeaf` -/

/-- Helper: `findIdx? p l = some i` iff `i < l.length`, `p l[i] = true`, and `p l[j] = false` for
all `j < i`. -/
private theorem findIdx?_eq_some_of_first {α : Type*} {p : α → Bool} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      p l[i] = true → (∀ j (hj : j < l.length), j < i → p l[j] = false) → l.findIdx? p = some i
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, 0, _, hp, _ => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.findIdx?_cons, hp, ↓reduceIte]
  | a :: rest, i + 1, hi, hp, hprev => by
    have ha : p a = false := hprev 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ i)
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hrec : rest.findIdx? p = some i :=
      findIdx?_eq_some_of_first rest i hi' hp
        fun j hj hji => hprev (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hji)
    simp only [List.findIdx?_cons, ha, Bool.false_eq_true, ↓reduceIte, hrec, Option.map_some]

/-- Helper: `findIdx? p l = none` iff `p l[j] = false` for every `j < l.length`. -/
private theorem findIdx?_eq_none_of_all_false {α : Type*} {p : α → Bool} :
    ∀ (l : List α), (∀ j (hj : j < l.length), p l[j] = false) → l.findIdx? p = none
  | [], _ => rfl
  | a :: rest, hall => by
    have ha : p a = false := hall 0 (Nat.zero_lt_succ _)
    have hrest : rest.findIdx? p = none :=
      findIdx?_eq_none_of_all_false rest fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
    simp only [List.findIdx?_cons, ha, Bool.false_eq_true, ↓reduceIte, hrest, Option.map_none]

/-- Helper: `(l.filter q).find? p = l.find? (fun x => q x && p x)`. -/
private theorem find?_filter_eq {α : Type*} (q p : α → Bool) :
    ∀ (l : List α), (l.filter q).find? p = l.find? (fun x => q x && p x)
  | [] => rfl
  | a :: rest => by
    simp only [List.filter_cons, List.find?_cons]
    cases hq : q a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, find?_filter_eq q p rest]
    · simp only [↓reduceIte, List.find?_cons, Bool.true_and, find?_filter_eq q p rest]

/-- Helper: `l.find? p = some l[i]` when `i` is the first index where `p l[i] = true`. -/
private theorem find?_eq_some_of_first {α : Type*} {p : α → Bool} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      p l[i] = true → (∀ j (hj : j < l.length), j < i → p l[j] = false) → l.find? p = some l[i]
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, 0, _, hp, _ => by
    simp only [List.getElem_cons_zero] at hp ⊢
    simp only [List.find?_cons, hp]
  | a :: rest, i + 1, hi, hp, hprev => by
    have ha : p a = false := hprev 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ i)
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hrec := find?_eq_some_of_first rest i hi' hp
      fun j hj hji => hprev (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hji)
    simp only [List.find?_cons, ha, List.getElem_cons_succ, hrec]

/-- Helper: `l.find? p = none` when `p l[j] = false` for every `j < l.length`. -/
private theorem find?_eq_none_of_all_false {α : Type*} {p : α → Bool} :
    ∀ (l : List α), (∀ j (hj : j < l.length), p l[j] = false) → l.find? p = none
  | [], _ => rfl
  | a :: rest, hall => by
    have ha : p a = false := hall 0 (Nat.zero_lt_succ _)
    have hrest := find?_eq_none_of_all_false rest fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
    simp only [List.find?_cons, ha, hrest]

/-! ## Test 1: `isAliveEmptyCode` (`S.alive = []`) -/

namespace AliveEmptyReg
/-- State header address `st`. -/
abbrev rSt : Fin 5 := ⟨0, by decide⟩
/-- Output: `1` if `S.alive = []`, `0` otherwise. -/
abbrev rOut : Fin 5 := ⟨1, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 5 := ⟨2, by decide⟩
/-- Scratch constant / address. -/
abbrev rAddr : Fin 5 := ⟨3, by decide⟩
/-- Loaded `alive.length`. -/
abbrev rLen : Fin 5 := ⟨4, by decide⟩
end AliveEmptyReg

section AliveEmpty
open AliveEmptyReg

/-- Tests whether `S.alive = []`, setting `rOut := 1` if empty and `0` otherwise. Preserves
memory and `rSt`. -/
@[expose] def isAliveEmptyCode : Code .standard 5 :=
  ram[
    rZero ← #0;
    rAddr ← #2;
    rAddr ← rSt + rAddr;
    rLen ← *rAddr;
    if rZero < rLen then [
      rOut ← #0
    ] else [
      rOut ← #1
    ]
  ]

/-- `isAliveEmptyCode` is `rand`-free. -/
theorem isRandFree_isAliveEmptyCode : isAliveEmptyCode.IsRandFree := by decide +kernel

/-- Postcondition of `isAliveEmptyCode`: memory and `rSt` are unchanged, and `rOut` is `1` iff
`S.alive = []`. -/
structure IsAliveEmptyPost (st : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ) (y : Data 5) :
    Prop where
  /-- Memory is unchanged. -/
  mem_eq : y.mem = mem₀
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- Output register `rOut` is `1` if `S.alive = []` and `0` otherwise. -/
  regs_rOut_eq : y.regs rOut = (if S.alive = [] then 1 else 0)

/-- Specification of `isAliveEmptyCode`: `7` instructions, memory unchanged. -/
theorem isAliveEmptyCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {s : Data 5}
    (hS : HoldsState s.mem st ℓ capE fr S) (hfit : Fits w fr) (hrSt : s.regs rSt = st) :
    ∃ y, ExecWithin w isAliveEmptyCode s y 7 ∧ IsAliveEmptyPost st S s.mem y := by
  have hstEnd : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hf2 : Fits w 2 := hfit.of_le (by dsimp only [stateEnd] at hstEnd; omega)
  have hfa2 : Fits w (st + 2) := hfit.of_le (by dsimp only [stateEnd] at hstEnd; omega)
  have hlen : s.mem (st + 2) = S.alive.length := hS.header.alive_len_eq
  refine WP.exists_execWithin ?_
  unfold isAliveEmptyCode
  wram_exec [hrSt, hlen, hf2, hfa2]
  · have hne : S.alive ≠ [] := fun h => by
      have : S.alive.length = 0 := by rw [h]; rfl
      omega
    exact ⟨rfl, by wram_simp [hrSt], by wram_simp [hne]⟩
  · have heq : S.alive = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨rfl, by wram_simp [hrSt], by wram_simp [heq]⟩

end AliveEmpty

/-! ## Test 2: `findZeroCapCode` (`S.capacities.findIdx? (· = 0)`) -/

namespace FindZeroCapReg
/-- State header address `st`. -/
abbrev rSt : Fin 11 := ⟨0, by decide⟩
/-- Output: `1` if a zero capacity is found, `0` otherwise. -/
abbrev rFound : Fin 11 := ⟨1, by decide⟩
/-- Output: index `i` of the first zero capacity when `rFound = 1`. -/
abbrev rIdx : Fin 11 := ⟨2, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 11 := ⟨3, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 11 := ⟨4, by decide⟩
/-- Terminal count `k`. -/
abbrev rK : Fin 11 := ⟨5, by decide⟩
/-- Base address `capPtrBase st n`. -/
abbrev rCapPtr : Fin 11 := ⟨6, by decide⟩
/-- Loop scan counter `j`. -/
abbrev rJ : Fin 11 := ⟨7, by decide⟩
/-- Scratch address register. -/
abbrev rAddr : Fin 11 := ⟨8, by decide⟩
/-- Pointer to the `j`-th capacity `HoldsNum`. -/
abbrev rNumPtr : Fin 11 := ⟨9, by decide⟩
/-- Digit count `mem (a + 1)` of the `j`-th capacity. -/
abbrev rDigLen : Fin 11 := ⟨10, by decide⟩
end FindZeroCapReg

section FindZeroCap
open FindZeroCapReg

/-- Loop body of `findZeroCapCode`: checks `mem (capPtr[j] + 1) = 0` in `O(1)`. -/
@[expose] def findZeroCapBody : Code .standard 11 :=
  ram[
    rAddr ← rCapPtr + rJ;
    rNumPtr ← *rAddr;
    rAddr ← rNumPtr + rOne;
    rDigLen ← *rAddr;
    if rZero < rDigLen then [
      rJ ← rJ + rOne
    ] else [
      rFound ← #1;
      rIdx ← rJ;
      rJ ← rK
    ]
  ]

/-- Computes `S.capacities.findIdx? (· = 0)` using the `O(1)` multiword zero test. Preserves
memory and `rSt`. -/
@[expose] def findZeroCapCode : Code .standard 11 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rAddr ← #5;
    rAddr ← rSt + rAddr;
    rK ← *rAddr;
    rAddr ← #8;
    rAddr ← rSt + rAddr;
    rCapPtr ← *rAddr;
    rFound ← #0;
    rIdx ← #0;
    rJ ← #0;
    while rJ < rK do [ ⟪findZeroCapBody⟫ ]
  ]

/-- `findZeroCapCode` is `rand`-free. -/
theorem isRandFree_findZeroCapCode : findZeroCapCode.IsRandFree := by decide +kernel

/-- Loop invariant for `findZeroCapCode`. -/
private structure FindZeroCapInv (mem0 : ℕ → ℕ) (st : ℕ) (S : Algorithm.GLWState)
    (d : Data 11) : Prop where
  mem_eq : d.mem = mem0
  rSt_eq : d.regs rSt = st
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rK_eq : d.regs rK = S.terminals.length
  rCapPtr_eq : d.regs rCapPtr = capPtrBase st S.adj.length
  rJ_le : d.regs rJ ≤ S.terminals.length
  state : (d.regs rFound = 0 ∧
      ∀ j, j < d.regs rJ → (hj : j < S.capacities.length) → S.capacities[j] ≠ 0) ∨
    (d.regs rFound = 1 ∧ d.regs rJ = S.terminals.length ∧
      ∃ hi : d.regs rIdx < S.capacities.length, S.capacities[d.regs rIdx] = 0 ∧
        ∀ j, j < d.regs rIdx → (hj : j < S.capacities.length) → S.capacities[j] ≠ 0)

/-- One iteration of `findZeroCapBody`. -/
private theorem findZeroCapBody_step {mem0 : ℕ → ℕ} {w st ℓ capE fr : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w fr) {d : Data 11} (hI : FindZeroCapInv mem0 st S d)
    (hc : (Cond.lt rJ rK).Holds d) :
    ∃ z, ExecWithin w findZeroCapBody d z 10 ∧
      FindZeroCapInv mem0 st S z ∧
      S.terminals.length - z.regs rJ < S.terminals.length - d.regs rJ := by
  have hjlt : d.regs rJ < S.terminals.length := by
    simpa only [Cond.holds_lt, hI.rK_eq] using hc
  set j := d.regs rJ with hj
  have hnotFound : d.regs rFound = 0 ∧
      ∀ q, q < j → (hq : q < S.capacities.length) → S.capacities[q] ≠ 0 := by
    rcases hI.state with h0 | ⟨_, hJk, _⟩
    · simpa only [← hj] using h0
    · omega
  have hjc : j < S.capacities.length := hwf.capacities_len ▸ hjlt
  obtain ⟨hnum, hout⟩ := hS.cap j hjc
  set a := mem0 (capPtrBase st S.adj.length + j) with ha
  have hlen_iff : mem0 (a + 1) = 0 ↔ S.capacities[j] = 0 := hnum.len_eq_zero_iff
  have hTLen := hwf.terminals_length_le
  have hse : st ≤ stateEnd st S.adj.length capE := by dsimp only [stateEnd]; omega
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have ha1_lt : a + 1 < fr := hout.lt_fr hse hfr (by rw [length_encodeNum]; omega)
  have hfCapJ : Fits w (capPtrBase st S.adj.length + j) :=
    hfit.of_le (by dsimp only [capPtrBase, stateEnd] at hfr ⊢; omega)
  have hfA1 : Fits w (a + 1) := hfit.of_le (by omega)
  have hfJ1 : Fits w (j + 1) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hf1 : Fits w 1 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  refine WP.exists_execWithin ?_
  unfold findZeroCapBody
  wram_exec [hI.mem_eq, hI.rSt_eq, hI.rZero_eq, hI.rOne_eq, hI.rK_eq, hI.rCapPtr_eq,
    hj.symm, ha.symm, hfCapJ, hfA1, hfJ1, hf1]
  · have hne0 : S.capacities[j] ≠ 0 := fun h0 => by have := hlen_iff.mpr h0; omega
    refine ⟨⟨by wram_simp [hI.mem_eq], by wram_simp [hI.rSt_eq], by wram_simp [hI.rZero_eq],
      by wram_simp [hI.rOne_eq], by wram_simp [hI.rK_eq], by wram_simp [hI.rCapPtr_eq],
      by wram_simp; omega, Or.inl ⟨by wram_simp [hnotFound.left], ?_⟩⟩, by wram_simp; omega⟩
    intro q hq hqc
    wram_simp at hq
    by_cases hqj : q = j
    · subst hqj; exact hne0
    · exact hnotFound.right q (by omega) hqc
  · have heq0 : S.capacities[j] = 0 := hlen_iff.mp (by omega)
    refine ⟨⟨by wram_simp [hI.mem_eq], by wram_simp [hI.rSt_eq], by wram_simp [hI.rZero_eq],
      by wram_simp [hI.rOne_eq], by wram_simp [hI.rK_eq], by wram_simp [hI.rCapPtr_eq],
      by wram_simp; exact le_refl _, Or.inr ⟨by wram_simp, by wram_simp, by wram_simp; exact hjc,
        by wram_simp [heq0], fun q hq hqc => hnotFound.right q (by wram_simp at hq; exact hq) hqc⟩⟩,
      by wram_simp; omega⟩

/-- Postcondition of `findZeroCapCode`: memory and `rSt` are unchanged, and `rFound`/`rIdx`
record `S.capacities.findIdx? (· = 0)`. -/
structure FindZeroCapPost (st : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ) (y : Data 11) :
    Prop where
  /-- Memory is unchanged. -/
  mem_eq : y.mem = mem₀
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- `rFound` and `rIdx` match `S.capacities.findIdx? (· = 0)`. -/
  result : match S.capacities.findIdx? (· = 0) with
    | none => y.regs rFound = 0
    | some i => y.regs rFound = 1 ∧ y.regs rIdx = i

/-- Specification of `findZeroCapCode`: computes `S.capacities.findIdx? (· = 0)` in
`12 * S.terminals.length + 13` instructions without modifying memory. -/
theorem findZeroCapCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {s : Data 11}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) :
    ∃ y, ExecWithin w findZeroCapCode s y (12 * S.terminals.length + 13) ∧
      FindZeroCapPost st S s.mem y := by
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hf8 : Fits w 8 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa5 : Fits w (st + 5) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa8 : Fits w (st + 8) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hK : s.mem (st + 5) = S.terminals.length := hS.header.k_eq
  have hCapPtr : s.mem (st + 8) = capPtrBase st S.adj.length := hS.header.cap_ptr_eq
  refine WP.exists_execWithin ?_
  unfold findZeroCapCode
  wram_exec [hrSt, hK, hCapPtr, hf8, hfa5, hfa8]
  refine WP.name fun z hz => ?_
  have hIz : FindZeroCapInv s.mem st S z := by
    rw [hz]
    refine ⟨by wram_simp, by wram_simp [hrSt], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; exact Nat.zero_le _,
      Or.inl ⟨by wram_simp, fun _ h => by wram_simp at h⟩⟩
  obtain ⟨y, hyExec, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 10)
    (FindZeroCapInv s.mem st S) (fun d => S.terminals.length - d.regs rJ)
    (fun d hI hc => findZeroCapBody_step hwf hS hfit hI hc) hIz
  have hJ_eq : y.regs rJ = S.terminals.length := by
    have hge : S.terminals.length ≤ y.regs rJ := by
      simpa only [Cond.holds_lt, hIy.rK_eq, not_lt] using hnc
    exact Nat.le_antisymm hIy.rJ_le hge
  have hzJ : z.regs rJ = 0 := by rw [hz]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hzJ])) ⟨by omega, ⟨hIy.mem_eq, hIy.rSt_eq, ?_⟩⟩
  rcases hIy.state with ⟨hf0, hall⟩ | ⟨hf1, _, hi, h0, hprev⟩
  · have hnone : S.capacities.findIdx? (· = 0) = none :=
      findIdx?_eq_none_of_all_false S.capacities fun j hj =>
        decide_eq_false (hall j (by rw [hJ_eq, ← hwf.capacities_len]; exact hj) hj)
    rw [hnone]; exact hf0
  · have hsome : S.capacities.findIdx? (· = 0) = some (y.regs rIdx) :=
      findIdx?_eq_some_of_first S.capacities (y.regs rIdx) hi (decide_eq_true h0)
        fun j hj hji => decide_eq_false (hprev j hji hj)
    rw [hsome]; exact ⟨hf1, rfl⟩

end FindZeroCap

/-! ## Test 3: `findLeafCode` (`Algorithm.findLeaf S.adj S.terminals S.nonterminals`) -/

namespace FindLeafReg
/-- State header address `st`. -/
abbrev rSt : Fin 14 := ⟨0, by decide⟩
/-- Output: `1` if a leaf pre-terminal is found, `0` otherwise. -/
abbrev rFound : Fin 14 := ⟨1, by decide⟩
/-- Output: the found pre-terminal `p` when `rFound = 1`. -/
abbrev rLeaf : Fin 14 := ⟨2, by decide⟩
/-- Output: the unique out-neighbour `t = (S.adj.getD p []).headD 0` when `rFound = 1`. -/
abbrev rTarget : Fin 14 := ⟨3, by decide⟩
/-- Constant `0`. -/
abbrev rZero : Fin 14 := ⟨4, by decide⟩
/-- Constant `1`. -/
abbrev rOne : Fin 14 := ⟨5, by decide⟩
/-- `S.alive.length`. -/
abbrev rLen : Fin 14 := ⟨6, by decide⟩
/-- Base address `aliveBase st`. -/
abbrev rAPtr : Fin 14 := ⟨7, by decide⟩
/-- Base address `isTermBase st n`. -/
abbrev rIsTPtr : Fin 14 := ⟨8, by decide⟩
/-- Base address `offBase st n`. -/
abbrev rOffPtr : Fin 14 := ⟨9, by decide⟩
/-- Base address `edgeBase st n`. -/
abbrev rEdgePtr : Fin 14 := ⟨10, by decide⟩
/-- Scan index `i` in `S.alive`. -/
abbrev rI : Fin 14 := ⟨11, by decide⟩
/-- Current vertex / scratch value. -/
abbrev rV : Fin 14 := ⟨12, by decide⟩
/-- Scratch address / offset / target. -/
abbrev rTmp : Fin 14 := ⟨13, by decide⟩
end FindLeafReg

section FindLeaf
open FindLeafReg

/-- Predicate matching a leaf pre-terminal in `S.alive`: not a terminal, out-degree `1`, and its
unique out-neighbour is a terminal. -/
private def isLeafPred (S : Algorithm.GLWState) (v : ℕ) : Bool :=
  decide (v ∉ S.terminals) &&
    match S.adj.getD v [] with
    | [t] => decide (t ∈ S.terminals)
    | _ => false

/-- `Algorithm.findLeaf S.adj S.terminals S.nonterminals` equals `S.alive.find? (isLeafPred S)`. -/
private theorem findLeaf_eq_find?_alive (S : Algorithm.GLWState) :
    Algorithm.findLeaf S.adj S.terminals S.nonterminals = S.alive.find? (isLeafPred S) := by
  unfold Algorithm.findLeaf Algorithm.GLWState.nonterminals
  exact find?_filter_eq _ _ S.alive

/-- Characterization of `isLeafPred S v = true` for `v < S.adj.length`. -/
private theorem isLeafPred_eq_true_iff {S : Algorithm.GLWState} {v : ℕ} (hv : v < S.adj.length) :
    isLeafPred S v = true ↔
      v ∉ S.terminals ∧ S.adj[v].length = 1 ∧
        ∃ h1 : 0 < S.adj[v].length, S.adj[v][0] ∈ S.terminals := by
  unfold isLeafPred
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  cases hrow : S.adj[v] with
  | nil =>
    simp only [Bool.and_false, Bool.false_eq_true, List.length_nil, zero_ne_one, false_and,
      and_false]
  | cons t rest =>
    cases rest with
    | nil =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_singleton, Nat.zero_lt_one,
        List.getElem_cons_zero, exists_true_left, true_and]
    | cons t2 rest2 =>
      simp only [Bool.and_false, Bool.false_eq_true, List.length_cons, Nat.add_eq_right,
        Nat.succ_ne_zero, false_and, and_false]

/-- Loop body of `findLeafCode`: checks whether `S.alive[rI]` is a leaf pre-terminal. -/
@[expose] def findLeafBody : Code .standard 14 :=
  ram[
    rTmp ← rAPtr + rI;
    rV ← *rTmp;
    rTmp ← rIsTPtr + rV;
    rTmp ← *rTmp;
    if rZero < rTmp then [
      rI ← rI + rOne
    ] else [
      rTmp ← rOffPtr + rV;
      rTarget ← *rTmp;
      rTmp ← rTmp + rOne;
      rTmp ← *rTmp;
      rTmp ← rTmp - rTarget;
      if rTmp = rOne then [
        rTmp ← rEdgePtr + rTarget;
        rTarget ← *rTmp;
        rTmp ← rIsTPtr + rTarget;
        rTmp ← *rTmp;
        if rZero < rTmp then [
          rFound ← #1;
          rLeaf ← rV;
          rI ← rLen
        ] else [
          rI ← rI + rOne
        ]
      ] else [
        rI ← rI + rOne
      ]
    ]
  ]

/-- Computes `Algorithm.findLeaf S.adj S.terminals S.nonterminals`, returning `rFound = 1`,
`rLeaf = p`, and `rTarget = (S.adj.getD p []).headD 0` when found, or `rFound = 0` when `none`.
Preserves memory and `rSt`. -/
@[expose] def findLeafCode : Code .standard 14 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTmp ← #2; rTmp ← rSt + rTmp; rLen ← *rTmp;
    rTmp ← #3; rTmp ← rSt + rTmp; rAPtr ← *rTmp;
    rTmp ← #7; rTmp ← rSt + rTmp; rIsTPtr ← *rTmp;
    rTmp ← #11; rTmp ← rSt + rTmp; rOffPtr ← *rTmp;
    rTmp ← #12; rTmp ← rSt + rTmp; rEdgePtr ← *rTmp;
    rFound ← #0;
    rLeaf ← #0;
    rTarget ← #0;
    rI ← #0;
    while rI < rLen do [ ⟪findLeafBody⟫ ]
  ]

/-- `findLeafCode` is `rand`-free. -/
theorem isRandFree_findLeafCode : findLeafCode.IsRandFree := by decide +kernel

/-- Loop invariant for `findLeafCode`. -/
private structure FindLeafInv (mem0 : ℕ → ℕ) (st : ℕ) (S : Algorithm.GLWState)
    (d : Data 14) : Prop where
  mem_eq : d.mem = mem0
  rSt_eq : d.regs rSt = st
  rZero_eq : d.regs rZero = 0
  rOne_eq : d.regs rOne = 1
  rLen_eq : d.regs rLen = S.alive.length
  rAPtr_eq : d.regs rAPtr = aliveBase st
  rIsTPtr_eq : d.regs rIsTPtr = isTermBase st S.adj.length
  rOffPtr_eq : d.regs rOffPtr = offBase st S.adj.length
  rEdgePtr_eq : d.regs rEdgePtr = edgeBase st S.adj.length
  rI_le : d.regs rI ≤ S.alive.length
  state : (d.regs rFound = 0 ∧
      ∀ j, j < d.regs rI → (hj : j < S.alive.length) → isLeafPred S S.alive[j] = false) ∨
    (d.regs rFound = 1 ∧ d.regs rI = S.alive.length ∧
      ∃ i, ∃ hi : i < S.alive.length, d.regs rLeaf = S.alive[i] ∧
        d.regs rTarget = (S.adj.getD S.alive[i] []).headD 0 ∧
        isLeafPred S S.alive[i] = true ∧
        ∀ j, j < i → (hj : j < S.alive.length) → isLeafPred S S.alive[j] = false)

/-- Helper: advancing `rI` to `i + 1` preserves `FindLeafInv` when `S.alive[i]` is not a leaf. -/
private theorem findLeafInv_step_false {mem0 : ℕ → ℕ} {st i : ℕ} {S : Algorithm.GLWState}
    {d z : Data 14} (hi : i = d.regs rI)
    (hilt : i < S.alive.length) (hfound0 : z.regs rFound = 0)
    (hprev : ∀ q, q < i → (hq : q < S.alive.length) → isLeafPred S S.alive[q] = false)
    (hpred : isLeafPred S S.alive[i] = false) (hmem : z.mem = mem0) (hst : z.regs rSt = st)
    (h0 : z.regs rZero = 0) (h1 : z.regs rOne = 1) (hlen : z.regs rLen = S.alive.length)
    (ha : z.regs rAPtr = aliveBase st) (hist : z.regs rIsTPtr = isTermBase st S.adj.length)
    (hoff : z.regs rOffPtr = offBase st S.adj.length)
    (hedge : z.regs rEdgePtr = edgeBase st S.adj.length) (hri : z.regs rI = i + 1) :
    FindLeafInv mem0 st S z ∧ S.alive.length - z.regs rI < S.alive.length - d.regs rI := by
  refine ⟨⟨hmem, hst, h0, h1, hlen, ha, hist, hoff, hedge, by omega, Or.inl ⟨hfound0, ?_⟩⟩,
    by omega⟩
  intro q hq hqlt
  by_cases hqi : q = i
  · subst hqi; exact hpred
  · exact hprev q (by omega) hqlt

/-- Helper: characterizing the sole out-neighbour of a degree-1 vertex `v` in CSR memory. -/
private theorem csr_deg_one_edge {mem0 : ℕ → ℕ} {st ℓ capE fr v : ℕ} {S : Algorithm.GLWState}
    (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S) (hv : v < S.adj.length)
    (hdeg1 : S.adj[v].length = 1) :
    let h0lt : 0 < S.adj[v].length := by omega
    let t := S.adj[v][0]'h0lt
    mem0 (edgeBase st S.adj.length + csrOffset S.adj v) = t ∧ t < S.adj.length ∧
      mem0 (isTermBase st S.adj.length + t) = (if t ∈ S.terminals then 1 else 0) ∧
      (S.adj.getD v []).headD 0 = t := by
  have h0lt : 0 < S.adj[v].length := by omega
  have ht_lt : S.adj[v][0] < S.adj.length :=
    hwf.adj_lt _ (List.getElem_mem hv) _ (List.getElem_mem h0lt)
  refine ⟨by simpa only [Nat.add_zero] using hS.csr.edge v hv 0 h0lt, ht_lt,
    hS.is_term _ ht_lt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some,
    List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt, Option.getD_some]

/-- Helper: preserving `FindLeafInv` when `v = S.alive[i]` is a valid leaf pre-terminal. -/
private theorem findLeafInv_step_found {mem0 : ℕ → ℕ} {st : ℕ} {S : Algorithm.GLWState}
    {d d' : Data 14} {i : ℕ} (hi : i = d.regs rI) (hilt : i < S.alive.length)
    (hv_lt : S.alive[i] < S.adj.length) (hvNT : S.alive[i] ∉ S.terminals)
    (hdeg : S.adj[S.alive[i]].length = 1)
    (htT : S.adj[S.alive[i]][0]'(by omega) ∈ S.terminals)
    (hprev : ∀ q, q < i → (hq : q < S.alive.length) → isLeafPred S S.alive[q] = false)
    (hmem : d'.mem = mem0) (hSt : d'.regs rSt = st) (hZ : d'.regs rZero = 0)
    (hO : d'.regs rOne = 1) (hLen : d'.regs rLen = S.alive.length)
    (hAP : d'.regs rAPtr = aliveBase st) (hIsT : d'.regs rIsTPtr = isTermBase st S.adj.length)
    (hOff : d'.regs rOffPtr = offBase st S.adj.length)
    (hEdge : d'.regs rEdgePtr = edgeBase st S.adj.length)
    (hI : d'.regs rI = S.alive.length) (hF : d'.regs rFound = 1)
    (hL : d'.regs rLeaf = S.alive[i])
    (hT : d'.regs rTarget = (S.adj.getD S.alive[i] []).headD 0) :
    FindLeafInv mem0 st S d' ∧ S.alive.length - d'.regs rI < S.alive.length - d.regs rI :=
  ⟨⟨hmem, hSt, hZ, hO, hLen, hAP, hIsT, hOff, hEdge, hI ▸ le_refl _,
    Or.inr ⟨hF, hI, i, hilt, hL, hT,
      (isLeafPred_eq_true_iff hv_lt).mpr ⟨hvNT, hdeg, by omega, htT⟩, hprev⟩⟩,
    by omega⟩

/-- Helper: `isLeafPred S v = false` when `v ∈ S.terminals`, when `S.adj[v].length ≠ 1`, or when
the unique out-neighbour of `v` is not in `S.terminals`. -/
private theorem isLeafPred_false_cases {S : Algorithm.GLWState} {v : ℕ} (hv_lt : v < S.adj.length) :
    (v ∈ S.terminals → isLeafPred S v = false) ∧
    (S.adj[v].length ≠ 1 → isLeafPred S v = false) ∧
    (∀ h0 : 0 < S.adj[v].length, S.adj[v][0] ∉ S.terminals → isLeafPred S v = false) := by
  refine ⟨fun hvT => by unfold isLeafPred; simp only [hvT, not_true_eq_false, decide_false,
      Bool.false_and], fun hdeg => by
      rw [Bool.eq_false_iff]; intro ht
      obtain ⟨_, h1, _⟩ := (isLeafPred_eq_true_iff hv_lt).mp ht; exact hdeg h1,
    fun h0 hn => by
      rw [Bool.eq_false_iff]; intro ht
      obtain ⟨_, _, _, htT⟩ := (isLeafPred_eq_true_iff hv_lt).mp ht; exact hn htT⟩

/-- Helper: memory-address word-width fits needed in one iteration of `findLeafBody`. -/
private theorem findLeafBody_fits {mem0 : ℕ → ℕ} {w st ℓ capE fr i : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w fr) (hilt : i < S.alive.length) :
    let v := S.alive[i]
    Fits w (aliveBase st + i) ∧ Fits w (isTermBase st S.adj.length + v) ∧
      Fits w (offBase st S.adj.length + v + 1) ∧
      Fits w (csrOffset S.adj (v + 1) - csrOffset S.adj v) ∧
      Fits w (i + 1) ∧ Fits w 1 ∧ Fits w (edgeBase st S.adj.length + csrOffset S.adj v) := by
  have hAlLen := hwf.alive_length_le; have hfr := hS.state_end_le; have hcapE := hS.edges_le_cap
  have hv_lt : S.alive[i] < S.adj.length := hwf.alive_lt _ (List.getElem_mem hilt)
  have hoff_le := csrOffset_le_numEdges (adj := S.adj) (u := S.alive[i] + 1) (by omega)
  have hoff_succ := csrOffset_succ hv_lt
  exact ⟨hfit.of_le (by dsimp only [aliveBase, stateEnd] at hfr ⊢; omega),
    hfit.of_le (by dsimp only [isTermBase, stateEnd] at hfr ⊢; omega),
    hfit.of_le (by dsimp only [offBase, stateEnd] at hfr ⊢; omega),
    hfit.of_le (by dsimp only [stateEnd] at hfr; omega),
    hfit.of_le (by dsimp only [stateEnd] at hfr; omega),
    hfit.of_le (by dsimp only [stateEnd] at hfr; omega),
    hfit.of_le (by dsimp only [edgeBase, stateEnd] at hfr ⊢; omega)⟩

/-- One iteration of `findLeafBody`. -/
private theorem findLeafBody_step {mem0 : ℕ → ℕ} {w st ℓ capE fr : ℕ}
    {S : Algorithm.GLWState} (hwf : StateWellFormed S) (hS : HoldsState mem0 st ℓ capE fr S)
    (hfit : Fits w fr) {d : Data 14} (hI : FindLeafInv mem0 st S d)
    (hc : (Cond.lt rI rLen).Holds d) :
    ∃ z, ExecWithin w findLeafBody d z 21 ∧
      FindLeafInv mem0 st S z ∧
      S.alive.length - z.regs rI < S.alive.length - d.regs rI := by
  have hilt : d.regs rI < S.alive.length := by simpa only [Cond.holds_lt, hI.rLen_eq] using hc
  set i := d.regs rI with hi
  have ⟨hfound0, hprev⟩ : d.regs rFound = 0 ∧
      ∀ q, q < i → (hq : q < S.alive.length) → isLeafPred S S.alive[q] = false := by
    rcases hI.state with h0 | ⟨_, hILen, _⟩
    · simpa only [← hi] using h0
    · omega
  set v := S.alive[i] with hv_def
  have hv_lt : v < S.adj.length := hwf.alive_lt v (List.getElem_mem hilt)
  have hmem_off1 : mem0 (offBase st S.adj.length + v + 1) = csrOffset S.adj (v + 1) := by
    rw [show offBase st S.adj.length + v + 1 = offBase st S.adj.length + (v + 1) by omega]
    exact hS.csr.off (v + 1) (by omega)
  have hoff_succ := csrOffset_succ hv_lt
  obtain ⟨hfA, hfIsT, hfOff1, hfDeg, hfI1, hf1, hfEdge⟩ := findLeafBody_fits hwf hS hfit hilt
  obtain ⟨hfTerm, hfDegNe, hfHeadNot⟩ := isLeafPred_false_cases hv_lt
  refine WP.exists_execWithin ?_
  unfold findLeafBody
  wram_exec [hI.mem_eq, hI.rSt_eq, hI.rZero_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq,
    hI.rIsTPtr_eq, hI.rOffPtr_eq, hI.rEdgePtr_eq, hi.symm, hS.alive.get i hilt, hv_def.symm,
    hS.is_term v hv_lt, hS.csr.off v (by omega), hmem_off1,
    hfA, hfIsT, hfOff1, hfDeg, hfI1, hf1, hfEdge]
  · refine findLeafInv_step_false hi hilt (by wram_simp [hfound0]) hprev
      (hfTerm (by by_contra hn; rw [ite_eq_right hn] at *; omega))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      wram_simp [hI.mem_eq, hI.rSt_eq, hI.rZero_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq,
        hI.rIsTPtr_eq, hI.rOffPtr_eq, hI.rEdgePtr_eq]
  · have hvNT : v ∉ S.terminals := by intro hm; rw [ite_eq_left hm] at *; omega
    obtain ⟨ht_eq, _, hmem_isT_t, hhead⟩ := csr_deg_one_edge hwf hS hv_lt (by omega)
    have htT : S.adj[v][0]'(by omega) ∈ S.terminals := by
      by_contra hn; rw [ht_eq, hmem_isT_t, ite_eq_right hn] at hc; exact Nat.lt_irrefl 0 hc
    refine findLeafInv_step_found hi hilt hv_lt hvNT (show S.adj[v].length = 1 by omega) htT hprev
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by wram_simp) (by wram_simp) (by wram_simp; exact hv_def)
      (by wram_simp [ht_eq, ← hv_def, hhead]) <;>
      wram_simp [hI.mem_eq, hI.rSt_eq, hI.rZero_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq,
        hI.rIsTPtr_eq, hI.rOffPtr_eq, hI.rEdgePtr_eq]
  · obtain ⟨ht_eq, _, hmem_isT_t, _⟩ := csr_deg_one_edge hwf hS hv_lt (by omega)
    refine findLeafInv_step_false hi hilt (by wram_simp [hfound0]) hprev
      (hfHeadNot (by omega) fun htT => by
        rw [ht_eq, hmem_isT_t, ite_eq_left htT] at hc; exact hc Nat.zero_lt_one)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      wram_simp [hI.mem_eq, hI.rSt_eq, hI.rZero_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq,
        hI.rIsTPtr_eq, hI.rOffPtr_eq, hI.rEdgePtr_eq]
  · refine findLeafInv_step_false hi hilt (by wram_simp [hfound0]) hprev (hfDegNe (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      wram_simp [hI.mem_eq, hI.rSt_eq, hI.rZero_eq, hI.rOne_eq, hI.rLen_eq, hI.rAPtr_eq,
        hI.rIsTPtr_eq, hI.rOffPtr_eq, hI.rEdgePtr_eq]
  · obtain ⟨ht_eq, ht_lt, _, _⟩ := csr_deg_one_edge hwf hS hv_lt (by omega)
    have hfr := hS.state_end_le
    rw [ht_eq]; exact hfit.of_le (by dsimp only [isTermBase, stateEnd] at hfr ⊢; omega)

/-- Postcondition of `findLeafCode`: memory and `rSt` are unchanged, and `rFound`/`rLeaf`/
`rTarget` record `Algorithm.findLeaf S.adj S.terminals S.nonterminals`. -/
structure FindLeafPost (st : ℕ) (S : Algorithm.GLWState) (mem₀ : ℕ → ℕ) (y : Data 14) :
    Prop where
  /-- Memory is unchanged. -/
  mem_eq : y.mem = mem₀
  /-- State pointer register `rSt` is preserved. -/
  regs_rSt_eq : y.regs rSt = st
  /-- `rFound`, `rLeaf`, and `rTarget` match `Algorithm.findLeaf`. -/
  result : match Algorithm.findLeaf S.adj S.terminals S.nonterminals with
    | none => y.regs rFound = 0
    | some p => y.regs rFound = 1 ∧ y.regs rLeaf = p ∧
        y.regs rTarget = (S.adj.getD p []).headD 0

/-- Specification of `findLeafCode`: computes `Algorithm.findLeaf S.adj S.terminals
S.nonterminals` in `23 * S.alive.length + 23` instructions without modifying memory. -/
theorem findLeafCode_spec {w st ℓ capE fr : ℕ} {S : Algorithm.GLWState} {s : Data 14}
    (hwf : StateWellFormed S) (hS : HoldsState s.mem st ℓ capE fr S) (hfit : Fits w fr)
    (hrSt : s.regs rSt = st) :
    ∃ y, ExecWithin w findLeafCode s y (23 * S.alive.length + 23) ∧
      FindLeafPost st S s.mem y := by
  have hfr : stateEnd st S.adj.length capE ≤ fr := hS.state_end_le
  have hf12 : Fits w 12 := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa2 : Fits w (st + 2) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa3 : Fits w (st + 3) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa7 : Fits w (st + 7) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa11 : Fits w (st + 11) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hfa12 : Fits w (st + 12) := hfit.of_le (by dsimp only [stateEnd] at hfr; omega)
  have hALen : s.mem (st + 2) = S.alive.length := hS.header.alive_len_eq
  have hAPtr : s.mem (st + 3) = aliveBase st := hS.header.alive_ptr_eq
  have hIsTPtr : s.mem (st + 7) = isTermBase st S.adj.length := hS.header.is_term_ptr_eq
  have hOffPtr : s.mem (st + 11) = offBase st S.adj.length := hS.header.off_ptr_eq
  have hEdgePtr : s.mem (st + 12) = edgeBase st S.adj.length := hS.header.edge_ptr_eq
  refine WP.exists_execWithin ?_
  unfold findLeafCode
  wram_exec [hrSt, hALen, hAPtr, hIsTPtr, hOffPtr, hEdgePtr, hf12, hfa2, hfa3, hfa7, hfa11, hfa12]
  refine WP.name fun z hz => ?_
  have hIz : FindLeafInv s.mem st S z := by
    rw [hz]
    refine ⟨by wram_simp, by wram_simp [hrSt], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; exact Nat.zero_le _,
      Or.inl ⟨by wram_simp, fun _ h => by wram_simp at h⟩⟩
  obtain ⟨y, hyExec, hIy, hnc⟩ := ExecWithin.loop_invariant (T := 21)
    (FindLeafInv s.mem st S) (fun d => S.alive.length - d.regs rI)
    (fun d hI hc => findLeafBody_step hwf hS hfit hI hc) hIz
  have hI_eq : y.regs rI = S.alive.length := by
    have hge : S.alive.length ≤ y.regs rI := by
      simpa only [Cond.holds_lt, hIy.rLen_eq, not_lt] using hnc
    exact Nat.le_antisymm hIy.rI_le hge
  have hzI : z.regs rI = 0 := by rw [hz]; wram_simp
  refine WP.of_execWithin (hyExec.mono (by rw [hzI])) ⟨by omega, ⟨hIy.mem_eq, hIy.rSt_eq, ?_⟩⟩
  rw [findLeaf_eq_find?_alive]
  rcases hIy.state with ⟨hf0, hall⟩ | ⟨hf1, _, i, hi, hleaf, htgt, hpred, hprev⟩
  · have hnone : S.alive.find? (isLeafPred S) = none :=
      find?_eq_none_of_all_false S.alive fun j hj => hall j (hI_eq.symm ▸ hj) hj
    rw [hnone]; exact hf0
  · have hsome : S.alive.find? (isLeafPred S) = some S.alive[i] :=
      find?_eq_some_of_first S.alive i hi hpred fun j hj hji => hprev j hji hj
    rw [hsome]; exact ⟨hf1, hleaf, htgt⟩

end FindLeaf

end Papers.arxiv_2608_30945.RAM.Ops

end
