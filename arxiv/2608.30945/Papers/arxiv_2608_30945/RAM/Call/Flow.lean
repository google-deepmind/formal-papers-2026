/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Call.Oracle
public import Papers.arxiv_2608_30945.RAM.Call.Simulate

import CslibFrontier.Algorithms.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.Notation
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Calling the minimum-cost flow oracle inside a structured word-RAM program

This file builds the structured flow-call subroutine `callFlow F : Code Basis.standard (flowRegs F)`
for an unpacked `F : FlowOracle`. Given a valid instance `I : MinCostFlow.Instance` whose length
and words `I.encode` are stored at `[b, b + I.encode.length]` with zeros on
`[b + 1 + I.encode.length, b + 2 ^ w_P)` where `w_P = wordSize F.c I.encode` and
`b + 2 ^ w_P ≤ 2 ^ W`, `callFlow F`:

1. scans `[b + 1, b + 1 + len)` to compute `max = I.encode.foldr max 0`;
2. computes `w_P = F.c * (Nat.log 2 (len + max + 2) + 1)` using `NatLog`'s right-shift loop;
3. zeroes `F.P`'s register bank;
4. runs `simulate F.P` in the window `[b, b + 2 ^ w_P)`;
5. returns `b + v` in `FlowReg.outAddr F` (with `outputList y.mem (b + v) = F.answer I`) and `w_P`
   in `FlowReg.width F`, leaving all memory outside `[b, b + 2 ^ w_P)` unchanged.

The total instruction count is at most `flowCallConst F * (timeBound F.K F.ε I + len + 1)`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Cslib.WordRAM MinCostFlow

/-! ## Flow-call register layout -/

/-- Total number of registers used by `callFlow F`: the interpreter registers plus `8` wrapper
registers. -/
@[expose] def flowRegs (F : FlowOracle) : ℕ :=
  simRegs F.P + 8

namespace FlowReg

variable (F : FlowOracle)

/-- Embed an interpreter register of `simulate F.P` into `flowRegs F`. -/
@[expose] def sim (q : Fin (simRegs F.P)) : Fin (flowRegs F) :=
  q.castAdd 8

/-- Input/preserved register holding the window base address `b`. -/
@[expose] def base : Fin (flowRegs F) :=
  sim F SimReg.base

/-- Output register holding the simulated word width `w_P = wordSize F.c I.encode`. -/
@[expose] def width : Fin (flowRegs F) :=
  sim F SimReg.width

/-- Internal register holding `P`'s raw halt address `v`. -/
@[expose] def simResult : Fin (flowRegs F) :=
  sim F SimReg.result

/-- Output register holding the shifted answer address `b + v`. -/
@[expose] def outAddr : Fin (flowRegs F) :=
  ⟨simRegs F.P, by unfold flowRegs; omega⟩

/-- Wrapper scratch register holding `I.encode.length`. -/
@[expose] def len : Fin (flowRegs F) :=
  ⟨simRegs F.P + 1, by unfold flowRegs; omega⟩

/-- Wrapper scratch register for loop counters and the computed logarithm. -/
@[expose] def idx : Fin (flowRegs F) :=
  ⟨simRegs F.P + 2, by unfold flowRegs; omega⟩

/-- Wrapper scratch register for the running maximum and `len + max + 2`. -/
@[expose] def maxVal : Fin (flowRegs F) :=
  ⟨simRegs F.P + 3, by unfold flowRegs; omega⟩

/-- Wrapper scratch register for the current word and the constant `F.c`. -/
@[expose] def cur : Fin (flowRegs F) :=
  ⟨simRegs F.P + 4, by unfold flowRegs; omega⟩

/-- Wrapper scratch register holding constant `1`. -/
@[expose] def one : Fin (flowRegs F) :=
  ⟨simRegs F.P + 5, by unfold flowRegs; omega⟩

/-- Wrapper scratch register holding constant `2`. -/
@[expose] def two : Fin (flowRegs F) :=
  ⟨simRegs F.P + 6, by unfold flowRegs; omega⟩

/-- Wrapper scratch register holding the scan address `b + 1 + i`. -/
@[expose] def addr : Fin (flowRegs F) :=
  ⟨simRegs F.P + 7, by unfold flowRegs; omega⟩

/-- `FlowReg.sim F` is injective. -/
theorem sim_injective : Function.Injective (sim F) :=
  Fin.castAdd_injective (simRegs F.P) 8

end FlowReg

/-! ## Flow-call code -/

/-- Loop body of Phase 1: read `*addr`, update `maxVal`, and advance `addr` and `idx`. -/
@[expose] def scanMaxBody (F : FlowOracle) : Code Basis.standard (flowRegs F) :=
  let rMax := FlowReg.maxVal F
  let rIdx := FlowReg.idx F
  let rOne := FlowReg.one F
  let rAddr := FlowReg.addr F
  let rCur := FlowReg.cur F
  ram[
    rCur ← *rAddr;
    if rMax < rCur then [ rMax ← rCur ] else [ rMax ← rMax ];
    rAddr ← rAddr + rOne;
    rIdx ← rIdx + rOne
  ]

/-- Phase 1: scan `[b + 1, b + 1 + len)` to compute `len` and `maxVal = I.encode.foldr max 0`. -/
@[expose] def scanMaxCode (F : FlowOracle) : Code Basis.standard (flowRegs F) :=
  let rBase := FlowReg.base F
  let rLen := FlowReg.len F
  let rMax := FlowReg.maxVal F
  let rIdx := FlowReg.idx F
  let rOne := FlowReg.one F
  let rAddr := FlowReg.addr F
  ram[
    rLen ← *rBase;
    rMax ← #0;
    rIdx ← #0;
    rOne ← #1;
    rAddr ← rBase + rOne;
    ⟪.loop (.lt rIdx rLen) (scanMaxBody F)⟫
  ]

/-- Phase 2: compute `w_P = F.c * (Nat.log 2 (len + maxVal + 2) + 1)` into `FlowReg.width F`. -/
@[expose] def computeWidthCode (F : FlowOracle) : Code Basis.standard (flowRegs F) :=
  let rLen := FlowReg.len F
  let rMax := FlowReg.maxVal F
  let rIdx := FlowReg.idx F
  let rOne := FlowReg.one F
  let rTwo := FlowReg.two F
  let rCur := FlowReg.cur F
  let rWidth := FlowReg.width F
  ram[
    rTwo ← #2;
    rMax ← rMax + rLen;
    rMax ← rMax + rTwo;
    rIdx ← #0;
    while rOne < rMax do [
      rMax ← rMax >>> rOne;
      rIdx ← rIdx + rOne
    ];
    rIdx ← rIdx + rOne;
    rCur ← #(F.c);
    rWidth ← rCur * rIdx
  ]

/-- Zero the specified registers of `F.P`'s simulated register bank. -/
@[expose] def zeroBankList (F : FlowOracle) :
    List (Fin F.r) → Code Basis.standard (flowRegs F)
  | [] => .op (.copy (FlowReg.cur F) (FlowReg.cur F))
  | i :: is =>
    .seq (.op (.const (FlowReg.sim F (SimReg.bank i)) 0)) (zeroBankList F is)

/-- Phase 3: zero all `F.r` registers of `F.P`'s simulated register bank. -/
@[expose] def zeroBankCode (F : FlowOracle) : Code Basis.standard (flowRegs F) :=
  zeroBankList F (List.finRange F.r)

/-- Full structured subroutine calling `F.P` on an encoded instance in window `[b, b + 2 ^ w_P)`.
Input: `FlowReg.base F = b`. Output: `FlowReg.outAddr F = b + v` holding `F.answer I`, and
`FlowReg.width F = wordSize F.c I.encode`. -/
@[expose] def callFlow (F : FlowOracle) : Code Basis.standard (flowRegs F) :=
  .seq (scanMaxCode F)
    (.seq (computeWidthCode F)
      (.seq (zeroBankCode F)
        (.seq ((simulate F.P).rename (FlowReg.sim F))
          (.op (.bin .add (FlowReg.outAddr F) (FlowReg.base F) (FlowReg.simResult F))))))

/-- Constant factor `C_P` (depending only on `F`) in the flow-call time bound
`C_P * (timeBound F.K F.ε I + I.encode.length + 1)`. -/
@[expose] def flowCallConst (F : FlowOracle) : ℕ :=
  simStepCost F.P + simInitCost F.P + F.r + 22

/-! ## Static properties -/

private theorem isRandFree_zeroBankList (F : FlowOracle) (is : List (Fin F.r)) :
    (zeroBankList F is).IsRandFree := by
  induction is with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

/-- `callFlow F` contains no `rand` instruction. -/
theorem isRandFree_callFlow (F : FlowOracle) : (callFlow F).IsRandFree := by
  refine ⟨?_, ?_, isRandFree_zeroBankList F _,
    isRandFree_rename (FlowReg.sim F) (isRandFree_simulate F.P), trivial⟩
  · exact ⟨trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial⟩, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩

private theorem not_readsWidth_zeroBankList (F : FlowOracle) (is : List (Fin F.r)) :
    ¬(zeroBankList F is).ReadsWidth := by
  induction is with
  | nil => exact id
  | cons _ _ ih =>
    rintro (h | h)
    · exact h
    · exact ih h

private theorem not_readsWidth_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r') (c : Code B r)
    (h : ¬c.ReadsWidth) : ¬(c.rename f).ReadsWidth := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ ih₁ ih₂ =>
    rintro (h₁ | h₂)
    · exact ih₁ (fun h' => h (.inl h')) h₁
    · exact ih₂ (fun h' => h (.inr h')) h₂
  | branch _ _ _ ihp ihn =>
    rintro (h₁ | h₂)
    · exact ihp (fun h' => h (.inl h')) h₁
    · exact ihn (fun h' => h (.inr h')) h₂
  | loop _ _ ih => exact ih h
  | rand => exact h

/-- `callFlow F` never reads the physical machine word width `W`. -/
theorem not_readsWidth_callFlow (F : FlowOracle) : ¬(callFlow F).ReadsWidth := by
  rintro (h | h | h | h | h)
  · rcases h with h | h | h | h | h | h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact StandardOp.noConfusion h
    · rcases h with h | (h | h) | h | h
      · exact h
      · exact h
      · exact h
      · exact StandardOp.noConfusion h
      · exact StandardOp.noConfusion h
  · rcases h with h | h | h | h | (h | h) | h | h | h
    · exact h
    · exact StandardOp.noConfusion h
    · exact StandardOp.noConfusion h
    · exact h
    · exact StandardOp.noConfusion h
    · exact StandardOp.noConfusion h
    · exact StandardOp.noConfusion h
    · exact h
    · exact StandardOp.noConfusion h
  · exact not_readsWidth_zeroBankList F _ h
  · exact not_readsWidth_rename (FlowReg.sim F) (simulate F.P) (not_readsWidth_simulate F.P) h
  · exact StandardOp.noConfusion h

/-! ## Precondition and postcondition structures -/

/-- Memory precondition for calling `F.P` in window `[b, b + 2 ^ w_P)`: the length `input.length`
is at `b`, the words of `input` are at `b + 1, …, b + input.length`, and every cell of
`[b + 1 + input.length, b + 2 ^ w_P)` holds `0`. -/
structure FlowWindow (mem : ℕ → ℕ) (b w_P : ℕ) (input : List ℕ) : Prop where
  /-- Cell `b` holds the length of `input`. -/
  len_eq : mem b = input.length
  /-- Cells `b + 1 + i` hold `input[i]` for `i < input.length`. -/
  word_eq : ∀ (i : ℕ) (hi : i < input.length), mem (b + 1 + i) = input[i]
  /-- All remaining cells in `[b + 1 + input.length, b + 2 ^ w_P)` are `0`. -/
  zero_tail : ∀ a, b + 1 + input.length ≤ a → a < b + 2 ^ w_P → mem a = 0

/-- Postcondition after `callFlow F` completes on a valid instance `I` in window `[b, b + 2 ^ w_P)`
starting from initial memory `mem₀`. -/
structure FlowCallPost (F : FlowOracle) (I : Instance) (b : ℕ) (mem₀ : ℕ → ℕ)
    (y : Data (flowRegs F)) : Prop where
  /-- The length-prefixed array at `FlowReg.outAddr F` equals `F.answer I`. -/
  output_eq : outputList y.mem (y.regs (FlowReg.outAddr F)) = F.answer I
  /-- `F.answer I` is a correct answer for `I`. -/
  isCorrect : I.IsCorrectAnswer (F.answer I)
  /-- The answer address lies at or above `b`. -/
  outAddr_ge : b ≤ y.regs (FlowReg.outAddr F)
  /-- The entire answer array lies strictly inside `[b, b + 2 ^ wordSize F.c I.encode)`. -/
  outAddr_end_lt : y.regs (FlowReg.outAddr F) + (F.answer I).length <
    b + 2 ^ wordSize F.c I.encode
  /-- The base register still holds `b`. -/
  base_eq : y.regs (FlowReg.base F) = b
  /-- The width register holds `wordSize F.c I.encode` for advancing the caller's frontier. -/
  width_eq : y.regs (FlowReg.width F) = wordSize F.c I.encode
  /-- Every memory cell outside `[b, b + 2 ^ wordSize F.c I.encode)` is unchanged from `mem₀`. -/
  mem_frame : ∀ a, a < b ∨ b + 2 ^ wordSize F.c I.encode ≤ a → y.mem a = mem₀ a

/-- A `FlowWindow` matches `(Data.init input).mem` on `[0, 2 ^ w_P)` shifted by `b`. -/
private theorem FlowWindow.matches_init {r : ℕ} {mem : ℕ → ℕ} {b w_P : ℕ} {input : List ℕ}
    (hw : FlowWindow mem b w_P input) :
    ∀ a < 2 ^ w_P, mem (b + a) = (Data.init input : Data r).mem a := by
  intro a ha
  rcases a with _ | k
  · simpa only [add_zero, Data.init_mem_zero] using hw.len_eq
  · rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have haddr : b + (k + 1) = b + 1 + k := by omega
    by_cases hk : k < input.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some, haddr]
      exact hw.word_eq k hk
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact hw.zero_tail (b + (k + 1)) (by omega) (by omega)

/-! ## Bounding `Nat.log 2 (len + max + 2)` by `2 * len + 1` -/

private theorem two_le_intBits (z : ℤ) : 2 ≤ intBits z := by
  unfold intBits
  omega

private theorem three_le_length_encode (I : Instance) : 3 ≤ I.encode.length := by
  simp only [Instance.encode, List.length_cons]
  omega

private theorem two_pow_limbWidth_le (I : Instance) : 2 ^ I.limbWidth ≤ 2 * I.bitLength := by
  have hz : 4 ≤ I.bitLength := four_le_bitLength I
  have hpow : 2 ^ Nat.log 2 I.bitLength ≤ I.bitLength :=
    Nat.pow_log_le_self 2 (by omega)
  unfold Instance.limbWidth
  rw [Nat.pow_succ]
  omega

private theorem n_le_bitLength {I : Instance} (hI : I.IsValid) : I.n ≤ I.bitLength := by
  have hsum : 2 * I.demand.length ≤ (I.demand.map intBits).sum := by
    induction I.demand with
    | nil => simp only [List.length_nil, mul_zero, List.map_nil, List.sum_nil, le_refl]
    | cons d ds ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hd := two_le_intBits d
      omega
  have hlen : I.demand.length = I.n := hI.right
  unfold Instance.bitLength
  omega

private theorem m_le_bitLength (I : Instance) : I.m ≤ I.bitLength := by
  have hsum : 2 * I.edges.length ≤ (I.edges.map Edge.bits).sum := by
    induction I.edges with
    | nil => simp only [List.length_nil, mul_zero, List.map_nil, List.sum_nil, le_refl]
    | cons e es ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have he : 2 ≤ Edge.bits e := by
        unfold Edge.bits
        have h := two_le_intBits e.tail
        omega
      omega
  unfold Instance.m Instance.bitLength
  omega

private theorem digits_length_le_log_add_one {k a : ℕ} (hk : 1 ≤ k) :
    (Nat.digits (2 ^ k) a).length ≤ Nat.log 2 a + 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [Nat.digits_zero, List.length_nil]
    omega
  · have hb : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      omega
    rw [Nat.length_digits (2 ^ k) a (by omega) ha]
    have hlog : Nat.log (2 ^ k) a ≤ Nat.log 2 a := by
      apply Nat.le_log_of_pow_le (by decide)
      calc
        2 ^ Nat.log (2 ^ k) a ≤ (2 ^ k) ^ Nat.log (2 ^ k) a := Nat.pow_le_pow_left hb _
        _ ≤ a := Nat.pow_log_le_self (2 ^ k) ha
    omega

private theorem encodeInt_elem_le {k : ℕ} {z : ℤ} {v : ℕ} (hk : 1 ≤ k)
    (hv : v ∈ encodeInt k z) : v ≤ max (intBits z) (2 ^ k) := by
  simp only [encodeInt, List.mem_cons] at hv
  rcases hv with rfl | rfl | hd
  · split_ifs <;> have h := two_le_intBits z <;> omega
  · have h := digits_length_le_log_add_one (a := z.natAbs) hk
    unfold intBits
    omega
  · have hb : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      omega
    have hlt := Nat.digits_lt_base (by omega : 1 < 2 ^ k) hd
    omega

private theorem mem_sum_le {α : Type*} {f : α → ℕ} {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs
      omega

private theorem encode_elem_le {I : Instance} (hI : I.IsValid) {v : ℕ} (hv : v ∈ I.encode) :
    v ≤ 2 * I.bitLength := by
  have hk1 : 1 ≤ I.limbWidth := by have := two_le_limbWidth I; omega
  have h2k : 2 ^ I.limbWidth ≤ 2 * I.bitLength := two_pow_limbWidth_le I
  have hn : I.n ≤ I.bitLength := n_le_bitLength hI
  have hm : I.m ≤ I.bitLength := m_le_bitLength I
  simp only [Instance.encode, List.mem_cons, List.mem_append, List.mem_flatMap] at hv
  rcases hv with rfl | rfl | rfl | ⟨e, he, hve⟩ | ⟨d, hd, hvd⟩
  · have := limbWidth_le_bitLength I; omega
  · omega
  · omega
  · have he_bits : Edge.bits e ≤ I.bitLength := by
      have h1 := mem_sum_le (f := Edge.bits) he
      unfold Instance.bitLength
      omega
    have hlt := hI.left e he
    simp only [Edge.encode, List.mem_cons, List.mem_append] at hve
    rcases hve with rfl | rfl | ((h | h) | h)
    · omega
    · omega
    · have := encodeInt_elem_le hk1 h
      unfold Edge.bits at he_bits
      omega
    · have := encodeInt_elem_le hk1 h
      unfold Edge.bits at he_bits
      omega
    · have := encodeInt_elem_le hk1 h
      unfold Edge.bits at he_bits
      omega
  · have hd_bits : intBits d ≤ I.bitLength := by
      have h1 := mem_sum_le (f := intBits) hd
      unfold Instance.bitLength
      omega
    have := encodeInt_elem_le hk1 hvd
    omega

private theorem intBits_le_mul_length_encodeInt {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    intBits z ≤ k * (encodeInt k z).length := by
  simp only [encodeInt, List.length_cons, intBits]
  rcases eq_or_ne z.natAbs 0 with hz | hz
  · rw [hz, Nat.digits_zero, List.length_nil, Nat.log_zero_right]
    have hmul : 1 * 2 ≤ k * 2 := Nat.mul_le_mul_right 2 hk
    omega
  · have hb : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      omega
    have hlt : z.natAbs < (2 ^ k) ^ (Nat.digits (2 ^ k) z.natAbs).length :=
      (Nat.digits_length_le_iff (by omega : 1 < 2 ^ k) z.natAbs).mp le_rfl
    rw [← Nat.pow_mul] at hlt
    have hlog : Nat.log 2 z.natAbs < k * (Nat.digits (2 ^ k) z.natAbs).length :=
      Nat.log_lt_of_lt_pow hz hlt
    nlinarith

private theorem intBits_nat_le_two_mul_limbWidth {I : Instance} {u : ℕ} (hu : u ≤ I.bitLength) :
    intBits (u : ℤ) ≤ 2 * I.limbWidth := by
  have hk : 2 ≤ I.limbWidth := two_le_limbWidth I
  have hlog : Nat.log 2 u ≤ Nat.log 2 I.bitLength := Nat.log_mono_right hu
  unfold intBits Instance.limbWidth at *
  simp only [Int.natAbs_natCast]
  omega

private theorem sum_map_le_mul_length_flatMap {α β : Type*} (f : α → ℕ) (g : α → List β) (C : ℕ)
    (l : List α) (h : ∀ a ∈ l, f a ≤ C * (g a).length) :
    (l.map f).sum ≤ C * (l.flatMap g).length := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.flatMap_nil, List.length_nil, mul_zero,
      le_refl]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [Nat.mul_add]
    omega

private theorem bitLength_le_two_mul_limbWidth_mul_length {I : Instance} (hI : I.IsValid) :
    I.bitLength ≤ 2 * I.limbWidth * I.encode.length := by
  have hk1 : 1 ≤ I.limbWidth := by have := two_le_limbWidth I; omega
  have hn_bits := intBits_nat_le_two_mul_limbWidth (n_le_bitLength hI)
  have hm_bits := intBits_nat_le_two_mul_limbWidth (m_le_bitLength I)
  have hedges : (I.edges.map Edge.bits).sum ≤
      2 * I.limbWidth * (I.edges.flatMap (Edge.encode I.limbWidth)).length := by
    refine sum_map_le_mul_length_flatMap Edge.bits (Edge.encode I.limbWidth) (2 * I.limbWidth)
      I.edges fun e he => ?_
    have hlt := hI.left e he
    have ht := intBits_nat_le_two_mul_limbWidth (hlt.left.le.trans (n_le_bitLength hI))
    have hh := intBits_nat_le_two_mul_limbWidth (hlt.right.le.trans (n_le_bitLength hI))
    have hl := intBits_le_mul_length_encodeInt hk1 e.lower
    have hu := intBits_le_mul_length_encodeInt hk1 e.upper
    have hc := intBits_le_mul_length_encodeInt hk1 e.cost
    simp only [Edge.bits, Edge.encode, List.length_cons, List.length_append]
    have h2 : I.limbWidth * ((encodeInt I.limbWidth e.lower).length +
        (encodeInt I.limbWidth e.upper).length + (encodeInt I.limbWidth e.cost).length) ≤
        2 * I.limbWidth * ((encodeInt I.limbWidth e.lower).length +
        (encodeInt I.limbWidth e.upper).length + (encodeInt I.limbWidth e.cost).length) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add, Nat.mul_add] at h2 ⊢
    omega
  have hdemands : (I.demand.map intBits).sum ≤
      2 * I.limbWidth * (I.demand.flatMap (encodeInt I.limbWidth)).length := by
    refine sum_map_le_mul_length_flatMap intBits (encodeInt I.limbWidth) (2 * I.limbWidth)
      I.demand fun d _ => ?_
    have hd := intBits_le_mul_length_encodeInt hk1 d
    exact hd.trans (Nat.mul_le_mul_right _ (by omega))
  simp only [Instance.bitLength, Instance.encode, List.length_cons, List.length_append]
  nlinarith

private theorem mul_succ_lt_two_pow {t : ℕ} (ht : 6 ≤ t) : (t + 1) * t < 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : 6 ≤ k
    · have hih := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      nlinarith
    · have hk5 : k = 5 := by omega
      subst hk5
      decide

/-- For every valid instance `I`, `Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2)` is at
most `2 * I.encode.length + 1`. -/
theorem log_encode_bound {I : Instance} (hI : I.IsValid) :
    Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2) ≤ 2 * I.encode.length + 1 := by
  have hz4 : 4 ≤ I.bitLength := four_le_bitLength I
  have hlen3 : 3 ≤ I.encode.length := three_le_length_encode I
  have hmax : I.encode.foldr max 0 ≤ 2 * I.bitLength :=
    foldr_max_le_of_forall fun v hv => encode_elem_le hI hv
  have hbl := bitLength_le_two_mul_limbWidth_mul_length hI
  set t := Nat.log 2 I.bitLength with ht_def
  have ht_lt : t < 2 * I.encode.length := by
    by_contra hge
    have h6 : 6 ≤ t := by omega
    have hpow_gt : (t + 1) * t < 2 ^ t := mul_succ_lt_two_pow h6
    have hpow_le : 2 ^ t ≤ I.bitLength := Nat.pow_log_le_self 2 (by omega)
    have hmul : 2 * (t + 1) * I.encode.length ≤ (t + 1) * t := by nlinarith
    unfold Instance.limbWidth at hbl
    rw [← ht_def] at hbl
    omega
  have hz_lt : I.bitLength < 2 ^ (2 * I.encode.length) := by
    have h1 : I.bitLength < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) I.bitLength
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlen_lt : I.encode.length + 2 < 2 ^ (2 * I.encode.length + 1) := by
    have h1 : 2 * I.encode.length + 1 < 2 ^ (2 * I.encode.length + 1) := Nat.lt_two_pow_self
    omega
  have hsum_lt : I.encode.length + I.encode.foldr max 0 + 2 < 2 ^ (2 * I.encode.length + 2) := by
    have hpow1 : 2 ^ (2 * I.encode.length + 1) = 2 * 2 ^ (2 * I.encode.length) := by
      rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (2 * I.encode.length + 2) = 2 * 2 ^ (2 * I.encode.length + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  have hlog_lt := Nat.log_lt_of_lt_pow (by omega) hsum_lt
  omega

/-! ## Verification of Phases 1–3 -/

/-- Helper: distinct `Fin` values are distinct. -/
private theorem fin_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

/-- Helper: setting register `i` leaves register `j` unchanged when `j.1 ≠ i.1`. -/
private theorem reg_set_ne {r : ℕ} {x : Data r} {i j : Fin r} {v : ℕ} (h : j.1 ≠ i.1) :
    (x.set i v).regs j = x.regs j := by
  rw [Data.set_regs, Function.update_of_ne (fin_ne h)]

/-- Helper: reading the register just set. -/
private theorem reg_set_self {r : ℕ} (x : Data r) (i : Fin r) (v : ℕ) :
    (x.set i v).regs i = v := by
  rw [Data.set_regs, Function.update_self]

/-- Helper: every `FlowReg.sim` register has `.val < simRegs F.P`. -/
private theorem val_sim_lt (F : FlowOracle) (q : Fin (simRegs F.P)) :
    (FlowReg.sim F q).1 < simRegs F.P :=
  q.isLt

/-- Helper: `FlowReg.base F` has `.val < simRegs F.P`. -/
private theorem val_base_lt (F : FlowOracle) : (FlowReg.base F).1 < simRegs F.P :=
  SimReg.base.isLt

/-- Helper: `FlowReg.width F` has `.val < simRegs F.P`. -/
private theorem val_width_lt (F : FlowOracle) : (FlowReg.width F).1 < simRegs F.P :=
  SimReg.width.isLt

private theorem foldr_max_append_singleton (l : List ℕ) (a : ℕ) :
    (l ++ [a]).foldr max 0 = max (l.foldr max 0) a := by
  induction l with
  | nil => simp only [List.nil_append, List.foldr_cons, List.foldr_nil, max_comm]
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

private theorem foldr_max_take_succ {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).foldr max 0 = max ((l.take i).foldr max 0) l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    foldr_max_append_singleton]

/-- Loop body invariant for Phase 1 (`scanMaxCode`). -/
private structure ScanInv (F : FlowOracle) (b : ℕ) (input : List ℕ) (mem₀ : ℕ → ℕ)
    (y : Data (flowRegs F)) : Prop where
  mem_eq : y.mem = mem₀
  base_eq : y.regs (FlowReg.base F) = b
  len_eq : y.regs (FlowReg.len F) = input.length
  one_eq : y.regs (FlowReg.one F) = 1
  idx_le : y.regs (FlowReg.idx F) ≤ input.length
  addr_eq : y.regs (FlowReg.addr F) = b + 1 + y.regs (FlowReg.idx F)
  max_eq : y.regs (FlowReg.maxVal F) = (input.take (y.regs (FlowReg.idx F))).foldr max 0

/-- Conditional update `maxVal ← max maxVal cur` in `3` instructions. -/
private theorem exec_max_branch (F : FlowOracle) {W : ℕ} {y : Data (flowRegs F)} :
    ExecWithin (B := .standard) W
      (.branch (.lt (FlowReg.maxVal F) (FlowReg.cur F))
        (.op (.copy (FlowReg.maxVal F) (FlowReg.cur F)))
        (.op (.copy (FlowReg.maxVal F) (FlowReg.maxVal F))))
      y (y.set (FlowReg.maxVal F)
        (max (y.regs (FlowReg.maxVal F)) (y.regs (FlowReg.cur F)))) 3 := by
  by_cases hlt : y.regs (FlowReg.maxVal F) < y.regs (FlowReg.cur F)
  · have hcopy : ExecWithin (B := .standard) W
        (.op (.copy (FlowReg.maxVal F) (FlowReg.cur F))) y
        (y.set (FlowReg.maxVal F)
          (max (y.regs (FlowReg.maxVal F)) (y.regs (FlowReg.cur F)))) 1 := by
      simpa only [max_eq_right hlt.le] using ExecWithin.copy (w := W) (B := .standard)
        (d := FlowReg.maxVal F) (s := FlowReg.cur F) (x := y)
    exact (ExecWithin.branch_pos (Cond.holds_lt.mpr hlt) hcopy).mono (by omega)
  · have hcopy : ExecWithin (B := .standard) W
        (.op (.copy (FlowReg.maxVal F) (FlowReg.maxVal F))) y
        (y.set (FlowReg.maxVal F)
          (max (y.regs (FlowReg.maxVal F)) (y.regs (FlowReg.cur F)))) 1 := by
      simpa only [max_eq_left (Nat.le_of_not_lt hlt)] using
        ExecWithin.copy (w := W) (B := .standard)
          (d := FlowReg.maxVal F) (s := FlowReg.maxVal F) (x := y)
    exact ExecWithin.branch_neg (fun h => hlt (Cond.holds_lt.mp h)) hcopy

/-- Helper: `ScanInv` is preserved after updating `cur`, `maxVal`, `addr`, and `idx`. -/
private theorem scanInv_step (F : FlowOracle) {b : ℕ} {input : List ℕ} {mem₀ : ℕ → ℕ}
    {y : Data (flowRegs F)} (hinv : ScanInv F b input mem₀ y)
    (hi : y.regs (FlowReg.idx F) < input.length) :
    let i := y.regs (FlowReg.idx F)
    let z := (((y.set (FlowReg.cur F) input[i]).set (FlowReg.maxVal F)
      (max ((input.take i).foldr max 0) input[i])).set (FlowReg.addr F) (b + 1 + i + 1)).set
      (FlowReg.idx F) (i + 1)
    ScanInv F b input mem₀ z := by
  intro i z
  have hkeep : ∀ q : Fin (flowRegs F), q.1 ≠ simRegs F.P + 2 → q.1 ≠ simRegs F.P + 3 →
      q.1 ≠ simRegs F.P + 4 → q.1 ≠ simRegs F.P + 7 → z.regs q = y.regs q := by
    intro q h2 h3 h4 h7
    rw [reg_set_ne (by simp only [FlowReg.idx]; omega),
      reg_set_ne (by simp only [FlowReg.addr]; omega),
      reg_set_ne (by simp only [FlowReg.maxVal]; omega),
      reg_set_ne (by simp only [FlowReg.cur]; omega)]
  have hbase_lt := val_base_lt F
  refine
    { mem_eq := hinv.mem_eq
      base_eq := (hkeep _ (by omega) (by omega) (by omega) (by omega)).trans hinv.base_eq
      len_eq := (hkeep _ (by simp only [FlowReg.len]; omega) (by simp only [FlowReg.len]; omega)
        (by simp only [FlowReg.len]; omega) (by simp only [FlowReg.len]; omega)).trans hinv.len_eq
      one_eq := (hkeep _ (by simp only [FlowReg.one]; omega) (by simp only [FlowReg.one]; omega)
        (by simp only [FlowReg.one]; omega) (by simp only [FlowReg.one]; omega)).trans hinv.one_eq
      idx_le := by rw [reg_set_self]; omega
      addr_eq := by
        rw [reg_set_self, reg_set_ne (by simp only [FlowReg.addr, FlowReg.idx]; omega),
          reg_set_self]
        omega
      max_eq := by
        rw [reg_set_self, foldr_max_take_succ hi,
          reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.idx]; omega),
          reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.addr]; omega), reg_set_self] }

/-- One iteration of the Phase 1 scan loop takes at most `6` instructions. -/
private theorem exec_scanMax_body (F : FlowOracle) {W w_P b : ℕ} {input : List ℕ} {mem₀ : ℕ → ℕ}
    {y : Data (flowRegs F)} (hwin_mem : FlowWindow mem₀ b w_P input)
    (hfit_end : b + 1 + input.length < 2 ^ W)
    (hinv : ScanInv F b input mem₀ y)
    (hc : (Cond.lt (FlowReg.idx F) (FlowReg.len F)).Holds y) :
    ∃ z, ExecWithin W (scanMaxBody F) y z 6 ∧
      ScanInv F b input mem₀ z ∧
      input.length - z.regs (FlowReg.idx F) < input.length - y.regs (FlowReg.idx F) := by
  let i := y.regs (FlowReg.idx F)
  have hi : i < input.length := by simpa only [Cond.holds_lt, hinv.len_eq] using hc
  let y₁ := y.set (FlowReg.cur F) input[i]
  have h1 : ExecWithin (B := .standard) W
      (.op (.load (FlowReg.cur F) (FlowReg.addr F))) y y₁ 1 := by
    have hm : y.mem (y.regs (FlowReg.addr F)) = input[i] := by
      rw [hinv.mem_eq, hinv.addr_eq]; exact hwin_mem.word_eq i hi
    simpa only [y₁, hm] using ExecWithin.load (w := W) (B := .standard) (d := FlowReg.cur F)
      (a := FlowReg.addr F) (x := y)
  let y₂ := y₁.set (FlowReg.maxVal F) (max ((input.take i).foldr max 0) input[i])
  have h2 : ExecWithin (B := .standard) W
      (.branch (.lt (FlowReg.maxVal F) (FlowReg.cur F))
        (.op (.copy (FlowReg.maxVal F) (FlowReg.cur F)))
        (.op (.copy (FlowReg.maxVal F) (FlowReg.maxVal F)))) y₁ y₂ 3 := by
    have hm1 : y₁.regs (FlowReg.maxVal F) = (input.take i).foldr max 0 := by
      rw [reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.cur]; omega)]; exact hinv.max_eq
    have hc1 : y₁.regs (FlowReg.cur F) = input[i] := reg_set_self _ _ _
    simpa only [y₂, hm1, hc1] using exec_max_branch F (W := W) (y := y₁)
  let y₃ := y₂.set (FlowReg.addr F) (b + 1 + i + 1)
  have h3 : ExecWithin W (.op (.bin .add (FlowReg.addr F) (FlowReg.addr F) (FlowReg.one F)))
      y₂ y₃ 1 := by
    have ha2 : y₂.regs (FlowReg.addr F) = b + 1 + i := by
      rw [reg_set_ne (by simp only [FlowReg.addr, FlowReg.maxVal]; omega),
        reg_set_ne (by simp only [FlowReg.addr, FlowReg.cur]; omega)]; exact hinv.addr_eq
    have ho2 : y₂.regs (FlowReg.one F) = 1 := by
      rw [reg_set_ne (by simp only [FlowReg.one, FlowReg.maxVal]; omega),
        reg_set_ne (by simp only [FlowReg.one, FlowReg.cur]; omega)]; exact hinv.one_eq
    have hfit : Fits W (b + 1 + i + 1) := by rw [fits_iff]; omega
    simpa only [y₃, BinOp.eval, ha2, ho2] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.addr F) (i := FlowReg.addr F) (j := FlowReg.one F) (x := y₂)
      (by simpa only [BinOp.eval, ha2, ho2] using hfit)
  let z := y₃.set (FlowReg.idx F) (i + 1)
  have h4 : ExecWithin W (.op (.bin .add (FlowReg.idx F) (FlowReg.idx F) (FlowReg.one F)))
      y₃ z 1 := by
    have hi3 : y₃.regs (FlowReg.idx F) = i := by
      rw [reg_set_ne (by simp only [FlowReg.idx, FlowReg.addr]; omega),
        reg_set_ne (by simp only [FlowReg.idx, FlowReg.maxVal]; omega),
        reg_set_ne (by simp only [FlowReg.idx, FlowReg.cur]; omega)]
    have ho3 : y₃.regs (FlowReg.one F) = 1 := by
      rw [reg_set_ne (by simp only [FlowReg.one, FlowReg.addr]; omega),
        reg_set_ne (by simp only [FlowReg.one, FlowReg.maxVal]; omega),
        reg_set_ne (by simp only [FlowReg.one, FlowReg.cur]; omega)]; exact hinv.one_eq
    have hfit : Fits W (i + 1) := by rw [fits_iff]; omega
    simpa only [z, BinOp.eval, hi3, ho3] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.idx F) (i := FlowReg.idx F) (j := FlowReg.one F) (x := y₃)
      (by simpa only [BinOp.eval, hi3, ho3] using hfit)
  exact ⟨z, (h1.seq (h2.seq (h3.seq h4))).mono (by omega), scanInv_step F hinv hi,
    by rw [reg_set_self]; omega⟩

/-- Initialization prefix of `scanMaxCode F`: establishes `ScanInv` with `idx = 0` in `5`
instructions. -/
private theorem exec_scanMax_init (F : FlowOracle) {W w_P b : ℕ} {input : List ℕ}
    {x : Data (flowRegs F)} (hbase : x.regs (FlowReg.base F) = b)
    (hwin_mem : FlowWindow x.mem b w_P input)
    (hfit_b1 : b + 1 < 2 ^ W) (hW : 2 ≤ W) :
    ∃ x₅, ExecWithin W
        (let rBase := FlowReg.base F; let rLen := FlowReg.len F; let rMax := FlowReg.maxVal F
         let rIdx := FlowReg.idx F; let rOne := FlowReg.one F; let rAddr := FlowReg.addr F
         ram[ rLen ← *rBase; rMax ← #0; rIdx ← #0; rOne ← #1; rAddr ← rBase + rOne ]) x x₅ 5 ∧
      ScanInv F b input x.mem x₅ ∧ x₅.regs (FlowReg.idx F) = 0 := by
  let x₁ := x.set (FlowReg.len F) input.length
  let x₂ := x₁.set (FlowReg.maxVal F) 0
  let x₃ := x₂.set (FlowReg.idx F) 0
  let x₄ := x₃.set (FlowReg.one F) 1
  let x₅ := x₄.set (FlowReg.addr F) (b + 1)
  have h1 : ExecWithin (B := .standard) W
      (.op (.load (FlowReg.len F) (FlowReg.base F))) x x₁ 1 := by
    simpa only [x₁, hbase, hwin_mem.len_eq] using ExecWithin.load (w := W) (B := .standard)
      (d := FlowReg.len F) (a := FlowReg.base F) (x := x)
  have h2 : ExecWithin (B := .standard) W (.op (.const (FlowReg.maxVal F) 0)) x₁ x₂ 1 :=
    ExecWithin.const (fits_zero W)
  have h3 : ExecWithin (B := .standard) W (.op (.const (FlowReg.idx F) 0)) x₂ x₃ 1 :=
    ExecWithin.const (fits_zero W)
  have h4 : ExecWithin (B := .standard) W (.op (.const (FlowReg.one F) 1)) x₃ x₄ 1 :=
    ExecWithin.const (fits_one (by omega))
  have hbase_lt := val_base_lt F
  have hx₄_base : x₄.regs (FlowReg.base F) = b := by
    rw [reg_set_ne (by simp only [FlowReg.one]; omega),
      reg_set_ne (by simp only [FlowReg.idx]; omega),
      reg_set_ne (by simp only [FlowReg.maxVal]; omega),
      reg_set_ne (by simp only [FlowReg.len]; omega)]; exact hbase
  have h5 : ExecWithin W (.op (.bin .add (FlowReg.addr F) (FlowReg.base F) (FlowReg.one F)))
      x₄ x₅ 1 := by
    have hfit : Fits W (b + 1) := by rw [fits_iff]; omega
    have ho4 : x₄.regs (FlowReg.one F) = 1 := reg_set_self _ _ _
    simpa only [x₅, BinOp.eval, hx₄_base, ho4] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.addr F) (i := FlowReg.base F) (j := FlowReg.one F) (x := x₄)
      (by simpa only [BinOp.eval, hx₄_base, ho4] using hfit)
  have hidx5 : x₅.regs (FlowReg.idx F) = 0 := by
    rw [reg_set_ne (by simp only [FlowReg.idx, FlowReg.addr]; omega),
      reg_set_ne (by simp only [FlowReg.idx, FlowReg.one]; omega), reg_set_self]
  refine ⟨x₅, (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by omega), ?_, hidx5⟩
  exact
    { mem_eq := rfl
      base_eq := by rw [reg_set_ne (by simp only [FlowReg.addr]; omega)]; exact hx₄_base
      len_eq := by
        rw [reg_set_ne (by simp only [FlowReg.len, FlowReg.addr]; omega),
          reg_set_ne (by simp only [FlowReg.len, FlowReg.one]; omega),
          reg_set_ne (by simp only [FlowReg.len, FlowReg.idx]; omega),
          reg_set_ne (by simp only [FlowReg.len, FlowReg.maxVal]; omega), reg_set_self]
      one_eq := by rw [reg_set_ne (by simp only [FlowReg.one, FlowReg.addr]; omega), reg_set_self]
      idx_le := by rw [hidx5]; omega
      addr_eq := by rw [hidx5, add_zero, reg_set_self]
      max_eq := by
        rw [hidx5, List.take_zero, List.foldr_nil,
          reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.addr]; omega),
          reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.one]; omega),
          reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.idx]; omega), reg_set_self] }

/-- Phase 1 (`scanMaxCode F`) computes `len = input.length` and `maxVal = input.foldr max 0` in
at most `8 * input.length + 7` instructions while preserving `base`, `one = 1`, and memory. -/
private theorem exec_scanMax (F : FlowOracle) {W w_P b : ℕ} {input : List ℕ}
    {x : Data (flowRegs F)} (hbase : x.regs (FlowReg.base F) = b)
    (hwin_mem : FlowWindow x.mem b w_P input)
    (hfit_end : b + 1 + input.length < 2 ^ W) (hW : 2 ≤ W) :
    ∃ y, ExecWithin W (scanMaxCode F) x y (8 * input.length + 7) ∧
      y.mem = x.mem ∧
      y.regs (FlowReg.base F) = b ∧
      y.regs (FlowReg.len F) = input.length ∧
      y.regs (FlowReg.maxVal F) = input.foldr max 0 ∧
      y.regs (FlowReg.one F) = 1 := by
  obtain ⟨x₅, hinit, hinv₅, hidx5⟩ := exec_scanMax_init F hbase hwin_mem (by omega) hW
  obtain ⟨y, hy, hinv_y, hdone⟩ := ExecWithin.loop_invariant (ScanInv F b input x.mem)
    (fun z => input.length - z.regs (FlowReg.idx F))
    (fun z hz hc => exec_scanMax_body F hwin_mem hfit_end hz hc) hinv₅
  have hidx_eq : y.regs (FlowReg.idx F) = input.length := by
    simp only [Cond.holds_lt, hinv_y.len_eq, not_lt] at hdone
    have := hinv_y.idx_le
    omega
  have hseq : ExecWithin W (scanMaxCode F) x y (5 + ((input.length - x₅.regs (FlowReg.idx F)) *
      (6 + 2) + 2)) := by
    unfold scanMaxCode
    rcases hinit with ⟨n₁, hn₁, he₁⟩
    rcases hy with ⟨n₂, hn₂, he₂⟩
    cases he₁ with
    | seq ha hb =>
      cases hb with
      | seq hc hd =>
        cases hd with
        | seq he hf =>
          cases hf with
          | seq hg hh =>
            exact ⟨_, by omega, .seq ha (.seq hc (.seq he (.seq hg (.seq hh he₂))))⟩
  refine ⟨y, hseq.mono (by rw [hidx5, Nat.sub_zero]; omega),
    hinv_y.mem_eq, hinv_y.base_eq, hinv_y.len_eq, ?_, hinv_y.one_eq⟩
  rw [hinv_y.max_eq, hidx_eq, List.take_length]

/-- Setup prefix of Phase 2: computes `S = len + max + 2` in `maxVal` and sets `idx = 0` in `4`
instructions. -/
private theorem exec_computeWidth_prep (F : FlowOracle) {W b : ℕ} {input : List ℕ}
    {x : Data (flowRegs F)} (hbase : x.regs (FlowReg.base F) = b)
    (hlen : x.regs (FlowReg.len F) = input.length)
    (hmax : x.regs (FlowReg.maxVal F) = input.foldr max 0)
    (hone : x.regs (FlowReg.one F) = 1)
    (hS_lt : input.length + input.foldr max 0 + 2 < 2 ^ W) (h2_fit : Fits W 2) :
    ∃ x₄, ExecWithin W
        (let rLen := FlowReg.len F; let rMax := FlowReg.maxVal F
         let rIdx := FlowReg.idx F; let rTwo := FlowReg.two F
         ram[ rTwo ← #2; rMax ← rMax + rLen; rMax ← rMax + rTwo; rIdx ← #0 ]) x x₄ 4 ∧
      x₄.mem = x.mem ∧ x₄.regs (FlowReg.base F) = b ∧ x₄.regs (FlowReg.one F) = 1 ∧
      x₄.regs (FlowReg.maxVal F) = input.length + input.foldr max 0 + 2 ∧
      x₄.regs (FlowReg.idx F) = 0 := by
  let x₁ := x.set (FlowReg.two F) 2
  let x₂ := x₁.set (FlowReg.maxVal F) (input.foldr max 0 + input.length)
  let x₃ := x₂.set (FlowReg.maxVal F) (input.foldr max 0 + input.length + 2)
  let x₄ := x₃.set (FlowReg.idx F) 0
  have h1 : ExecWithin (B := .standard) W (.op (.const (FlowReg.two F) 2)) x x₁ 1 :=
    ExecWithin.const h2_fit
  have h2 : ExecWithin W (.op (.bin .add (FlowReg.maxVal F) (FlowReg.maxVal F) (FlowReg.len F)))
      x₁ x₂ 1 := by
    have hm1 : x₁.regs (FlowReg.maxVal F) = input.foldr max 0 := by
      rw [reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.two]; omega)]; exact hmax
    have hl1 : x₁.regs (FlowReg.len F) = input.length := by
      rw [reg_set_ne (by simp only [FlowReg.len, FlowReg.two]; omega)]; exact hlen
    have hfit : Fits W (input.foldr max 0 + input.length) := by rw [fits_iff]; omega
    simpa only [x₂, BinOp.eval, hm1, hl1] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.maxVal F) (i := FlowReg.maxVal F) (j := FlowReg.len F) (x := x₁)
      (by simpa only [BinOp.eval, hm1, hl1] using hfit)
  have h3 : ExecWithin W (.op (.bin .add (FlowReg.maxVal F) (FlowReg.maxVal F) (FlowReg.two F)))
      x₂ x₃ 1 := by
    have hm2 : x₂.regs (FlowReg.maxVal F) = input.foldr max 0 + input.length := reg_set_self _ _ _
    have ht2 : x₂.regs (FlowReg.two F) = 2 := by
      rw [reg_set_ne (by simp only [FlowReg.two, FlowReg.maxVal]; omega), reg_set_self]
    have hfit : Fits W (input.foldr max 0 + input.length + 2) := by rw [fits_iff]; omega
    simpa only [x₃, BinOp.eval, hm2, ht2] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.maxVal F) (i := FlowReg.maxVal F) (j := FlowReg.two F) (x := x₂)
      (by simpa only [BinOp.eval, hm2, ht2] using hfit)
  have h4 : ExecWithin (B := .standard) W (.op (.const (FlowReg.idx F) 0)) x₃ x₄ 1 :=
    ExecWithin.const (fits_zero W)
  have hbase_lt := val_base_lt F
  refine ⟨x₄, (h1.seq (h2.seq (h3.seq h4))).mono (by omega), rfl, ?_, ?_, ?_, reg_set_self _ _ _⟩
  · rw [reg_set_ne (by simp only [FlowReg.idx]; omega),
      reg_set_ne (by simp only [FlowReg.maxVal]; omega),
      reg_set_ne (by simp only [FlowReg.maxVal]; omega),
      reg_set_ne (by simp only [FlowReg.two]; omega)]; exact hbase
  · rw [reg_set_ne (by simp only [FlowReg.one, FlowReg.idx]; omega),
      reg_set_ne (by simp only [FlowReg.one, FlowReg.maxVal]; omega),
      reg_set_ne (by simp only [FlowReg.one, FlowReg.maxVal]; omega),
      reg_set_ne (by simp only [FlowReg.one, FlowReg.two]; omega)]; exact hone
  · rw [reg_set_ne (by simp only [FlowReg.maxVal, FlowReg.idx]; omega), reg_set_self]; omega

/-- Suffix of Phase 2: computes `width = F.c * (idx + 1)` in `3` instructions. -/
private theorem exec_computeWidth_finish (F : FlowOracle) {W b : ℕ} {input : List ℕ}
    {x₅ : Data (flowRegs F)} (hbase : x₅.regs (FlowReg.base F) = b)
    (hidx : x₅.regs (FlowReg.idx F) = Nat.log 2 (input.length + input.foldr max 0 + 2))
    (hone : x₅.regs (FlowReg.one F) = 1) (hw : wordSize F.c input ≤ W) :
    ∃ y, ExecWithin W
        (let rIdx := FlowReg.idx F; let rOne := FlowReg.one F
         let rCur := FlowReg.cur F; let rWidth := FlowReg.width F
         ram[ rIdx ← rIdx + rOne; rCur ← #(F.c); rWidth ← rCur * rIdx ]) x₅ y 3 ∧
      y.mem = x₅.mem ∧ y.regs (FlowReg.base F) = b ∧
      y.regs (FlowReg.width F) = wordSize F.c input := by
  have hc_pos : 0 < F.c := F.c_pos
  have hlog_le_w : Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 ≤ wordSize F.c input := by
    have hmul : 1 * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) ≤
        F.c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) :=
      Nat.mul_le_mul_right _ hc_pos
    simpa only [wordSize, one_mul] using hmul
  let x₆ := x₅.set (FlowReg.idx F) (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1)
  let x₇ := x₆.set (FlowReg.cur F) F.c
  let y := x₇.set (FlowReg.width F) (wordSize F.c input)
  have h6 : ExecWithin W (.op (.bin .add (FlowReg.idx F) (FlowReg.idx F) (FlowReg.one F)))
      x₅ x₆ 1 := by
    have hfit : Fits W (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) :=
      (fits_self W).of_le (by omega)
    simpa only [x₆, BinOp.eval, hidx, hone] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.idx F) (i := FlowReg.idx F) (j := FlowReg.one F) (x := x₅)
      (by simpa only [BinOp.eval, hidx, hone] using hfit)
  have hc_fit : Fits W F.c := by
    have h1 : 2 ≤ Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 := by
      have := Nat.le_log_of_pow_le (b := 2) (by decide)
        (show 2 ^ 1 ≤ input.length + input.foldr max 0 + 2 by omega)
      omega
    have hmul : F.c * 2 ≤ wordSize F.c input := Nat.mul_le_mul_left F.c h1
    exact (fits_self W).of_le (by omega)
  have h7 : ExecWithin (B := .standard) W (.op (.const (FlowReg.cur F) F.c)) x₆ x₇ 1 :=
    ExecWithin.const hc_fit
  have h8 : ExecWithin W (.op (.bin .mul (FlowReg.width F) (FlowReg.cur F) (FlowReg.idx F)))
      x₇ y 1 := by
    have hc7 : x₇.regs (FlowReg.cur F) = F.c := reg_set_self _ _ _
    have hi7 : x₇.regs (FlowReg.idx F) = Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 := by
      rw [reg_set_ne (by simp only [FlowReg.idx, FlowReg.cur]; omega), reg_set_self]
    have hfit : Fits W (wordSize F.c input) := (fits_self W).of_le hw
    simpa only [y, BinOp.eval, hc7, hi7, wordSize] using ExecWithin.bin (w := W) (f := .mul)
      (d := FlowReg.width F) (i := FlowReg.cur F) (j := FlowReg.idx F) (x := x₇)
      (by simpa only [BinOp.eval, hc7, hi7, wordSize] using hfit)
  have hbase_lt := val_base_lt F
  refine ⟨y, (h6.seq (h7.seq h8)).mono (by omega), rfl, ?_, reg_set_self _ _ _⟩
  rw [reg_set_ne (by
      simp only [FlowReg.base, FlowReg.width, FlowReg.sim, SimReg.base, SimReg.width,
        Fin.val_castAdd]
      omega),
    reg_set_ne (by simp only [FlowReg.cur]; omega),
    reg_set_ne (by simp only [FlowReg.idx]; omega)]
  exact hbase

/-- Phase 2 (`computeWidthCode F`) computes `wordSize F.c input` into `FlowReg.width F` in at most
`4 * Nat.log 2 (input.length + input.foldr max 0 + 2) + 9` instructions, preserving `base` and
memory. -/
private theorem exec_computeWidth (F : FlowOracle) {W b : ℕ} {input : List ℕ}
    {x : Data (flowRegs F)} (hbase : x.regs (FlowReg.base F) = b)
    (hlen : x.regs (FlowReg.len F) = input.length)
    (hmax : x.regs (FlowReg.maxVal F) = input.foldr max 0)
    (hone : x.regs (FlowReg.one F) = 1)
    (hw : wordSize F.c input ≤ W) :
    ∃ y, ExecWithin W (computeWidthCode F) x y
        (4 * Nat.log 2 (input.length + input.foldr max 0 + 2) + 9) ∧
      y.mem = x.mem ∧
      y.regs (FlowReg.base F) = b ∧
      y.regs (FlowReg.width F) = wordSize F.c input := by
  have hc_pos : 0 < F.c := F.c_pos
  have hw2 : 2 ≤ wordSize F.c input := FlowOracle.two_le_wordSize hc_pos input
  have hS_lt : input.length + input.foldr max 0 + 2 < 2 ^ W :=
    (FlowOracle.lt_two_pow_wordSize hc_pos input).trans_le
      (Nat.pow_le_pow_right (by decide) hw)
  have h2_fit : Fits W 2 := by
    rw [fits_iff]
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨x₄, hprep, hm4, hb4, ho4, hmax4, hidx4⟩ :=
    exec_computeWidth_prep F hbase hlen hmax hone hS_lt h2_fit
  have hlog_fit : Fits W (Nat.log 2 (input.length + input.foldr max 0 + 2)) := by
    have hmul : 1 * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) ≤
        wordSize F.c input := Nat.mul_le_mul_right _ hc_pos
    exact (fits_self W).of_le (by omega)
  obtain ⟨x₅, hloop, hm5, hidx5, hframe5⟩ := Cslib.Algorithms.WordRAM.NatLog.shiftLoop_exec
    (one := FlowReg.one F) (rem := FlowReg.maxVal F) (idx := FlowReg.idx F)
    (fin_ne (by simp only [FlowReg.one, FlowReg.maxVal]; omega))
    (fin_ne (by simp only [FlowReg.one, FlowReg.idx]; omega))
    (fin_ne (by simp only [FlowReg.maxVal, FlowReg.idx]; omega))
    (x := x₄) (n := input.length + input.foldr max 0 + 2) (by omega) ho4 hmax4 hidx4 hS_lt hlog_fit
  have hbase_lt := val_base_lt F
  have hb5 : x₅.regs (FlowReg.base F) = b :=
    (hframe5 _ (fin_ne (by simp only [FlowReg.maxVal]; omega))
      (fin_ne (by simp only [FlowReg.idx]; omega))).trans hb4
  have ho5 : x₅.regs (FlowReg.one F) = 1 :=
    (hframe5 _ (fin_ne (by simp only [FlowReg.one, FlowReg.maxVal]; omega))
      (fin_ne (by simp only [FlowReg.one, FlowReg.idx]; omega))).trans ho4
  obtain ⟨y, hfin, hmy, hby, hwy⟩ := exec_computeWidth_finish F hb5 hidx5 ho5 hw
  have hseq : ExecWithin W (computeWidthCode F) x y
      (4 * Nat.log 2 (input.length + input.foldr max 0 + 2) + 9) := by
    unfold computeWidthCode
    rcases hprep with ⟨n₁, hn₁, he₁⟩
    rcases hloop with ⟨n₂, hn₂, he₂⟩
    rcases hfin with ⟨n₃, hn₃, he₃⟩
    cases he₁ with
    | seq ha hb =>
      cases hb with
      | seq hc hd =>
        cases hd with
        | seq he hf =>
          exact ⟨_, by omega, .seq ha (.seq hc (.seq he (.seq hf (.seq he₂ he₃))))⟩
  exact ⟨y, hseq, hmy.trans (hm5.trans hm4), hby, hwy⟩

/-- `zeroBankList` zeroes the specified registers of `F.P`'s bank while preserving `base`, `width`,
and memory. -/
private theorem exec_zeroBankList (F : FlowOracle) {W : ℕ} (is : List (Fin F.r))
    (x : Data (flowRegs F)) :
    ∃ y, ExecWithin W (zeroBankList F is) x y (is.length + 1) ∧
      y.mem = x.mem ∧
      y.regs (FlowReg.base F) = x.regs (FlowReg.base F) ∧
      y.regs (FlowReg.width F) = x.regs (FlowReg.width F) ∧
      (∀ j : Fin F.r, y.regs (FlowReg.sim F (SimReg.bank j)) =
        if j ∈ is then 0 else x.regs (FlowReg.sim F (SimReg.bank j))) := by
  induction is generalizing x with
  | nil =>
    let y := x.set (FlowReg.cur F) (x.regs (FlowReg.cur F))
    have hb_lt := val_base_lt F
    have hw_lt := val_width_lt F
    refine ⟨y, ExecWithin.copy, rfl, ?_, ?_, ?_⟩
    · exact reg_set_ne (by simp only [FlowReg.cur]; omega)
    · exact reg_set_ne (by simp only [FlowReg.cur]; omega)
    · intro j
      have hj_lt := val_sim_lt F (SimReg.bank j)
      simp only [List.not_mem_nil, ↓reduceIte]
      exact reg_set_ne (by simp only [FlowReg.cur]; omega)
  | cons i is ih =>
    let x₁ := x.set (FlowReg.sim F (SimReg.bank i)) 0
    have h1 : ExecWithin (B := .standard) W
        (.op (.const (FlowReg.sim F (SimReg.bank i)) 0)) x x₁ 1 := ExecWithin.const (fits_zero W)
    obtain ⟨y, hy, hmem, hbase, hwidth, hbank⟩ := ih x₁
    refine ⟨y, (h1.seq hy).mono (by simp only [List.length_cons]; omega), hmem, ?_, ?_, ?_⟩
    · rw [hbase]
      exact reg_set_ne (by
        simp only [FlowReg.base, FlowReg.sim, SimReg.base, SimReg.bank, Fin.val_castAdd]
        omega)
    · rw [hwidth]
      exact reg_set_ne (by
        simp only [FlowReg.width, FlowReg.sim, SimReg.width, SimReg.bank, Fin.val_castAdd]
        omega)
    · intro j
      rw [hbank j]
      by_cases hj : j ∈ is
      · simp only [hj, List.mem_cons, or_true, ↓reduceIte]
      · simp only [hj, List.mem_cons, or_false, ↓reduceIte]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, x₁, reg_set_self]
        · have hne : FlowReg.sim F (SimReg.bank j) ≠ FlowReg.sim F (SimReg.bank i) :=
            fun h => hji (SimReg.bank_injective (FlowReg.sim_injective F h))
          simp only [hji, ↓reduceIte, x₁, Data.set_regs, Function.update_of_ne hne]

/-- Phase 3 (`zeroBankCode F`) zeroes all `F.r` registers of `F.P`'s bank in `F.r + 1`
instructions. -/
private theorem exec_zeroBank (F : FlowOracle) {W : ℕ} (x : Data (flowRegs F)) :
    ∃ y, ExecWithin W (zeroBankCode F) x y (F.r + 1) ∧
      y.mem = x.mem ∧
      y.regs (FlowReg.base F) = x.regs (FlowReg.base F) ∧
      y.regs (FlowReg.width F) = x.regs (FlowReg.width F) ∧
      (∀ j : Fin F.r, y.regs (FlowReg.sim F (SimReg.bank j)) = 0) := by
  obtain ⟨y, hy, hmem, hbase, hwidth, hbank⟩ := exec_zeroBankList F (List.finRange F.r) x
  refine ⟨y, ?_, hmem, hbase, hwidth, fun j => ?_⟩
  · simpa only [zeroBankCode, List.length_finRange] using hy
  · simpa only [List.mem_finRange, ↓reduceIte] using hbank j

/-! ## Main flow-call theorem -/

/-- Assemble `FlowCallPost` after storing `b + simResult` into `FlowReg.outAddr F`. -/
private theorem callFlow_post_of_sim (F : FlowOracle) {b : ℕ} {I : Instance}
    {mem₀ : ℕ → ℕ} {x₃ x₄ : Data (flowRegs F)}
    (hm3_eq : x₃.mem = mem₀)
    (hpost₄ : SimListPost F.P (wordSize F.c I.encode) b (F.answer I) x₃.mem
      (x₄.comap (FlowReg.sim F)))
    (hcorr : I.IsCorrectAnswer (F.answer I)) :
    FlowCallPost F I b mem₀
      (x₄.set (FlowReg.outAddr F) (b + x₄.regs (FlowReg.simResult F))) where
  output_eq := by rw [Data.set_mem, reg_set_self]; exact hpost₄.output_eq
  isCorrect := hcorr
  outAddr_ge := by rw [reg_set_self]; omega
  outAddr_end_lt := by
    have hv_lt : x₄.regs (FlowReg.simResult F) + (F.answer I).length <
        2 ^ wordSize F.c I.encode := hpost₄.fits_out
    rw [reg_set_self]; omega
  base_eq := by
    have hb_lt := val_base_lt F
    rw [reg_set_ne (by simp only [FlowReg.outAddr]; omega)]; exact hpost₄.base_eq
  width_eq := by
    have hw_lt := val_width_lt F
    rw [reg_set_ne (by simp only [FlowReg.outAddr]; omega)]; exact hpost₄.width_eq
  mem_frame a ha := (hpost₄.mem_frame a ha).trans (by rw [hm3_eq])

/-- Bound the total instruction count of `callFlow F` by
`flowCallConst F * (timeBound + len + 1)`. -/
private theorem callFlow_time_bound (F : FlowOracle) {I : Instance} {time : ℕ}
    (hI : I.IsValid) (htime : (time : ℝ) ≤ timeBound F.K F.ε I) :
    (((8 * I.encode.length + 7) +
      (4 * Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2) + 9) +
      (F.r + 1) + (time * simStepCost F.P + simInitCost F.P) + 1 : ℕ) : ℝ) ≤
      (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
  have hlog := log_encode_bound hI
  let T := (8 * I.encode.length + 7) +
    (4 * Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2) + 9) +
    (F.r + 1) + (time * simStepCost F.P + simInitCost F.P) + 1
  have hT_nat : T ≤ flowCallConst F * (time + I.encode.length + 1) := by
    unfold T flowCallConst; nlinarith
  have h1r : (T : ℝ) ≤ ((flowCallConst F * (time + I.encode.length + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hT_nat
  push_cast at h1r
  have hC : (0 : ℝ) ≤ (flowCallConst F : ℝ) := Nat.cast_nonneg _
  exact h1r.trans (by nlinarith)

/-- Specification of `callFlow F`: given a valid instance `I` written in window `[b, b + 2 ^ w_P)`
with `b + 2 ^ w_P ≤ 2 ^ W`, `callFlow F` computes `F.answer I` at `FlowReg.outAddr F` and `w_P`
in `FlowReg.width F`, preserves all memory outside `[b, b + 2 ^ w_P)`, and runs in at most
`flowCallConst F * (timeBound F.K F.ε I + I.encode.length + 1)` instructions. -/
theorem exec_callFlow (F : FlowOracle) {W b : ℕ} {I : Instance} {x : Data (flowRegs F)}
    (hI : I.IsValid) (hbase : x.regs (FlowReg.base F) = b)
    (hwin_mem : FlowWindow x.mem b (wordSize F.c I.encode) I.encode)
    (hwin : b + 2 ^ wordSize F.c I.encode ≤ 2 ^ W) :
    ∃ y T, ExecWithin W (callFlow F) x y T ∧
      FlowCallPost F I b x.mem y ∧
      (T : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
  have hw_le : wordSize F.c I.encode ≤ W :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hw2 : 2 ≤ wordSize F.c I.encode := FlowOracle.two_le_wordSize F.c_pos I.encode
  have hlt_win : I.encode.length + I.encode.foldr max 0 + 2 < 2 ^ wordSize F.c I.encode :=
    FlowOracle.lt_two_pow_wordSize F.c_pos I.encode
  obtain ⟨x₁, h1, hm1, hb1, hlen1, hmax1, hone1⟩ := exec_scanMax F (W := W) hbase hwin_mem
    (by omega) (by omega)
  obtain ⟨x₂, h2, hm2, hb2, hw2_reg⟩ := exec_computeWidth F hb1 hlen1 hmax1 hone1 hw_le
  obtain ⟨x₃, h3, hm3, hb3, hw3_reg, hbank3⟩ := exec_zeroBank F x₂
  have hm3_eq : x₃.mem = x.mem := hm3.trans (hm2.trans hm1)
  have hsim_init : SimInit F.P (wordSize F.c I.encode) b (Data.init I.encode)
      (x₃.comap (FlowReg.sim F)) :=
    { regs_eq := fun i => hbank3 i
      base_eq := hb3.trans hb2
      width_eq := hw3_reg.trans hw2_reg
      mem_eq := fun a ha => by rw [Data.comap_mem, hm3_eq]; exact hwin_mem.matches_init a ha }
  obtain ⟨time, hspec⟩ := F.answer_spec hI
  have hbnd : (Data.init I.encode : Data F.r).Bounded (wordSize F.c I.encode) :=
    Data.Bounded.init (FlowOracle.inputFits_wordSize F.c_pos I.encode)
  obtain ⟨x₄, h4, hpost₄, _⟩ := exec_simulate_rename (FlowReg.sim F) (FlowReg.sim_injective F)
    hspec.executesList hbnd hsim_init hwin hw_le (by omega)
  have hv_lt : x₄.regs (FlowReg.simResult F) + (F.answer I).length < 2 ^ wordSize F.c I.encode :=
    hpost₄.fits_out
  have hb4 : x₄.regs (FlowReg.base F) = b := hpost₄.base_eq
  let y := x₄.set (FlowReg.outAddr F) (b + x₄.regs (FlowReg.simResult F))
  have h5 : ExecWithin W (.op (.bin .add (FlowReg.outAddr F) (FlowReg.base F)
      (FlowReg.simResult F))) x₄ y 1 := by
    have hfit : Fits W (b + x₄.regs (FlowReg.simResult F)) := by rw [fits_iff]; omega
    simpa only [y, BinOp.eval, hb4] using ExecWithin.bin (w := W) (f := .add)
      (d := FlowReg.outAddr F) (i := FlowReg.base F) (j := FlowReg.simResult F) (x := x₄)
      (by simpa only [BinOp.eval, hb4] using hfit)
  exact ⟨y, _, (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by omega),
    callFlow_post_of_sim F hm3_eq hpost₄ hspec.isCorrect,
    callFlow_time_bound F hI hspec.time_le⟩

/-- Postcondition of the renamed flow call `(callFlow F).rename f` inside a larger register file:
combines `FlowCallPost` on the mapped callee bank with preservation of all caller registers
outside `Set.range f`. -/
structure FlowCallRenamePost (F : FlowOracle) {R : ℕ} (f : Fin (flowRegs F) → Fin R)
    (I : Instance) (b : ℕ) (x y : Data R) : Prop where
  /-- The flow-call postcondition holds on the mapped callee register bank. -/
  call_post : FlowCallPost F I b x.mem (y.comap f)
  /-- Every register outside the range of `f` is preserved. -/
  regs_frame : ∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i

/-- Renamed flow-call theorem for callers embedding `callFlow F` into a larger register file via an
injective register map `f : Fin (flowRegs F) → Fin R`. Every register outside `Set.range f` and
every memory cell outside `[b, b + 2 ^ wordSize F.c I.encode)` is preserved. -/
theorem exec_callFlow_rename (F : FlowOracle) {R W b : ℕ}
    (f : Fin (flowRegs F) → Fin R) (hf : Function.Injective f)
    {I : Instance} {x : Data R} (hI : I.IsValid)
    (hbase : x.regs (f (FlowReg.base F)) = b)
    (hwin_mem : FlowWindow x.mem b (wordSize F.c I.encode) I.encode)
    (hwin : b + 2 ^ wordSize F.c I.encode ≤ 2 ^ W) :
    ∃ y T, ExecWithin W ((callFlow F).rename f) x y T ∧
      FlowCallRenamePost F f I b x y ∧
      (T : ℝ) ≤ (flowCallConst F : ℝ) * (timeBound F.K F.ε I + I.encode.length + 1) := by
  obtain ⟨y₀, T, hex₀, hpost₀, hT⟩ := exec_callFlow F (x := x.comap f) hI hbase hwin_mem hwin
  obtain ⟨y, hex, hpost, hframe⟩ := ExecWithin.rename_post hf ⟨y₀, hex₀, hpost₀⟩
  exact ⟨y, T, hex, ⟨hpost, hframe⟩, hT⟩

end Papers.arxiv_2608_30945.RAM
