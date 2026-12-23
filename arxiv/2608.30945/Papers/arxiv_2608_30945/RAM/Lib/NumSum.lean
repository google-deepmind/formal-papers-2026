/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumAdd

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Linear-time multiword summation on the word RAM

This file provides `SumNums`, a structured word-RAM routine that sums a list of held nonnegative
base-`2 ^ ℓ` numbers into a single accumulator at the frontier in amortized linear time
`O(xs.length + (xs.map (numDigits ℓ)).sum + 1)`.

Each summand is added into the in-place accumulator with carry propagation; a telescoping digit-sum
potential `⌊digitSum / (2 ^ ℓ - 1)⌋` bounds the total number of carry-propagation iterations across
the entire list by `(xs.map (numDigits ℓ)).sum`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

namespace SumNums

/-- Base address of the array of summand addresses (preserved). -/
abbrev arrBase : Fin 16 := 0
/-- Number of summands `xs.length` (preserved). -/
abbrev len : Fin 16 := 1
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 16 := 2
/-- Frontier address (advanced to `fr + 2 + numDigits ℓ xs.sum`). -/
abbrev fr : Fin 16 := 3
/-- Returned address where `xs.sum` is written (initial `fr`). -/
abbrev outAddr : Fin 16 := 4
/-- Constant `0`. -/
abbrev zero : Fin 16 := 5
/-- Constant `1`. -/
abbrev one : Fin 16 := 6
/-- Radix `2 ^ ℓ`. -/
abbrev base : Fin 16 := 7
/-- Current digit count of the accumulator. -/
abbrev accLen : Fin 16 := 8
/-- Outer loop index over `0 .. len - 1`. -/
abbrev outerIdx : Fin 16 := 9
/-- Pointer to the current summand's digits. -/
abbrev curPtr : Fin 16 := 10
/-- Digit count of the current summand. -/
abbrev curLen : Fin 16 := 11
/-- Inner digit index. -/
abbrev j : Fin 16 := 12
/-- Carry register (`0` or `1`). -/
abbrev carry : Fin 16 := 13
/-- Scratch register. -/
abbrev va : Fin 16 := 14
/-- Scratch register. -/
abbrev vb : Fin 16 := 15

/-- Inner loop 1 body: add `curPtr[j]` and `carry` into accumulator digit `fr[j]`. -/
@[expose] def addBody : Code .standard 16 := ram[
  va ← curPtr + j;
  va ← *va;
  vb ← fr + j;
  vb ← *vb;
  va ← va + vb;
  va ← va + carry;
  if va < base then [ carry ← #0 ] else [ va ← va - base; carry ← #1 ];
  vb ← fr + j;
  *vb ← va;
  j ← j + one ]

/-- Inner loop 2 body: propagate a carry of `1` through accumulator digit `fr[j]`. -/
@[expose] def carryBody : Code .standard 16 := ram[
  vb ← fr + j;
  va ← *vb;
  va ← va + one;
  if va < base then [ *vb ← va; carry ← #0 ] else [ *vb ← zero; carry ← #1 ];
  j ← j + one ]

/-- Nonzero-summand inner work: add digits, propagate carry, update `accLen`. -/
@[expose] def addOneNonzero : Code .standard 16 := ram[
  carry ← #0;
  j ← #0;
  while j < curLen do [ ⟪addBody⟫ ];
  while zero < carry do [ ⟪carryBody⟫ ];
  if accLen < j then [ accLen ← j ] else [ accLen ← accLen ] ]

/-- One outer iteration: load summand `outerIdx` and add it into the accumulator. -/
@[expose] def outerBody : Code .standard 16 := ram[
  curPtr ← arrBase + outerIdx;
  curPtr ← *curPtr;
  curPtr ← curPtr + one;
  curLen ← *curPtr;
  curPtr ← curPtr + one;
  if zero < curLen then [ ⟪addOneNonzero⟫ ] else [ accLen ← accLen ];
  outerIdx ← outerIdx + one ]

/-- Sum the `len` held nonnegative numbers listed at `arrBase` into the frontier. -/
@[expose] def program : Code .standard 16 := ram[
  outAddr ← fr;
  zero ← #0;
  one ← #1;
  base ← one <<< ell;
  *fr ← zero;
  accLen ← #0;
  outerIdx ← #0;
  fr ← fr + one;
  fr ← fr + one;
  while outerIdx < len do [ ⟪outerBody⟫ ];
  va ← outAddr + one;
  *va ← accLen;
  fr ← fr + accLen ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `SumNums.program`. -/
structure Spec (x y : Data 16) (xs : List ℕ) : Prop where
  /-- The written address holds `xs.sum` in base `2 ^ (x.regs ell)`. -/
  holds : HoldsNum y.mem (x.regs fr) (x.regs ell) xs.sum
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `arrBase`, `len`, and `ell` are preserved. -/
  arrBase_eq : y.regs arrBase = x.regs arrBase
  len_eq : y.regs len = x.regs len
  ell_eq : y.regs ell = x.regs ell
  /-- Frontier advances by `2 + numDigits (x.regs ell) xs.sum`. -/
  fr_eq : y.regs fr = x.regs fr + 2 + numDigits (x.regs ell) xs.sum
  /-- Memory outside `[fr, fr + 2 + numDigits ℓ xs.sum)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + 2 + numDigits (x.regs ell) xs.sum)

/-! ### Pure digit-sum and accumulator helpers -/

/-- Integer-division telescoping step for carry potential. -/
private theorem carry_potential_div {d K s s' du : ℕ} (hd : 1 ≤ d)
    (h : s' + d * K ≤ s + d * du) : K + s' / d ≤ s / d + du := by
  have h1 : d * (K + s' / d) ≤ s' + d * K := by
    have := Nat.mul_div_le s' d; nlinarith
  have h2 : s + d * du < d * (s / d + du + 1) := by
    have hmod := Nat.mod_lt s hd
    have hdiv := Nat.div_add_mod s d
    nlinarith
  have h3 : d * (K + s' / d) < d * (s / d + du + 1) := lt_of_le_of_lt (h1.trans h) h2
  have h4 : K + s' / d < s / d + du + 1 := Nat.lt_of_mul_lt_mul_left h3
  omega

/-- Memory slice value when all cells from `k` onward are `0` equals any longer slice value. -/
private theorem ofDigits_memSlice_eq_of_zero {B base k m : ℕ} {mem : ℕ → ℕ}
    (hkm : k ≤ m) (hz : ∀ i, k ≤ i → mem (base + i) = 0) :
    Nat.ofDigits B (memSlice mem base m) = Nat.ofDigits B (memSlice mem base k) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ m ih =>
    by_cases hle : k ≤ m
    · rw [memSlice_succ, Nat.ofDigits_append, Nat.ofDigits_singleton, hz m hle,
        Nat.mul_zero, Nat.add_zero]
      exact ih hle
    · have hkm' : k = m + 1 := by omega
      rw [hkm']

/-- Sum of `memSlice` when cells from `k` onward are `0` equals any longer slice sum. -/
private theorem sum_memSlice_eq_of_zero {base k m : ℕ} {mem : ℕ → ℕ}
    (hkm : k ≤ m) (hz : ∀ i, k ≤ i → mem (base + i) = 0) :
    (memSlice mem base m).sum = (memSlice mem base k).sum := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ m ih =>
    by_cases hle : k ≤ m
    · rw [memSlice_succ, List.sum_append, List.sum_singleton, hz m hle, Nat.add_zero]
      exact ih hle
    · have hkm' : k = m + 1 := by omega
      rw [hkm']

/-- Updating position `p < m` in `memSlice` changes the digit sum by `v - old` (in `ℕ` form). -/
private theorem sum_memSlice_update {base m p v : ℕ} {mem : ℕ → ℕ} (hp : p < m) :
    (memSlice (Function.update mem (base + p) v) base m).sum + mem (base + p) =
      (memSlice mem base m).sum + v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [memSlice_succ, memSlice_succ, List.sum_append, List.sum_append,
      List.sum_singleton, List.sum_singleton]
    by_cases hpm : p = m
    · subst hpm
      rw [Function.update_self, memSlice_update_outside _ _ _ _ _ (by omega)]
      omega
    · rw [Function.update_of_ne (by omega)]
      have := ih (by omega)
      omega

/-- Updating position `p < m` in `memSlice` changes `ofDigits B` by `B ^ p * (v - old)`. -/
private theorem ofDigits_memSlice_update {B base m p v : ℕ} {mem : ℕ → ℕ} (hp : p < m) :
    Nat.ofDigits B (memSlice (Function.update mem (base + p) v) base m) +
        B ^ p * mem (base + p) =
      Nat.ofDigits B (memSlice mem base m) + B ^ p * v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [memSlice_succ, memSlice_succ, Nat.ofDigits_append, Nat.ofDigits_append,
      Nat.ofDigits_singleton, Nat.ofDigits_singleton, length_memSlice, length_memSlice]
    by_cases hpm : p = m
    · subst hpm
      rw [Function.update_self, memSlice_update_outside _ _ _ _ _ (by omega)]
      omega
    · rw [Function.update_of_ne (by omega)]
      have := ih (by omega)
      omega

/-- In-place accumulator invariant: `mem` holds the exact base-`2 ^ ℓ` digits of `acc` at
`[f₀ + 2, f₀ + 2 + numDigits ℓ acc)`, with zeros everywhere at or above
`f₀ + 2 + numDigits ℓ acc`. -/
private structure AccState (ℓ f₀ : ℕ) (m₀ mem : ℕ → ℕ) (acc : ℕ) : Prop where
  sign_eq : mem f₀ = 0
  dig_eq : ∀ i (hi : i < (Nat.digits (2 ^ ℓ) acc).length),
    mem (f₀ + 2 + i) = (Nat.digits (2 ^ ℓ) acc)[i]'hi
  zero_above : ZeroAbove mem (f₀ + 2 + numDigits ℓ acc)
  frame : MemUnchangedOutside m₀ mem f₀ (f₀ + 2 + numDigits ℓ acc)

private theorem AccState.memSlice_eq {ℓ f₀ acc : ℕ} {m₀ mem : ℕ → ℕ}
    (h : AccState ℓ f₀ m₀ mem acc) :
    memSlice mem (f₀ + 2) (numDigits ℓ acc) = Nat.digits (2 ^ ℓ) acc := by
  refine List.ext_getElem (by rw [length_memSlice]; rfl) fun i hi _ => ?_
  rw [length_memSlice] at hi
  rw [getElem_memSlice]
  exact h.dig_eq i hi

private theorem AccState.ofDigits_eq {ℓ f₀ acc : ℕ} {m₀ mem : ℕ → ℕ}
    (h : AccState ℓ f₀ m₀ mem acc) :
    Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) (numDigits ℓ acc)) = acc := by
  rw [h.memSlice_eq, Nat.ofDigits_digits]

private theorem AccState.sum_eq {ℓ f₀ acc : ℕ} {m₀ mem : ℕ → ℕ}
    (h : AccState ℓ f₀ m₀ mem acc) :
    (memSlice mem (f₀ + 2) (numDigits ℓ acc)).sum = digitSum ℓ acc := by
  rw [h.memSlice_eq]; rfl

private theorem AccState.digit_lt {ℓ f₀ acc : ℕ} {m₀ mem : ℕ → ℕ}
    (h : AccState ℓ f₀ m₀ mem acc) (hℓ : 1 ≤ ℓ) (i : ℕ) : mem (f₀ + 2 + i) < 2 ^ ℓ := by
  by_cases hi : i < numDigits ℓ acc
  · rw [h.dig_eq i hi]
    exact Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem hi)
  · rw [h.zero_above (f₀ + 2 + i) (by omega)]
    exact Nat.two_pow_pos ℓ

/-! ### Fixed registers and inner loop specs -/

private structure SumFixed (arr₀ len₀ ℓ f₀ : ℕ) (t : Data 16) : Prop where
  arr_eq : t.regs arrBase = arr₀
  len_eq : t.regs len = len₀
  ell_eq : t.regs ell = ℓ
  out_eq : t.regs outAddr = f₀
  fr_eq : t.regs fr = f₀ + 2
  zero_eq : t.regs zero = 0
  one_eq : t.regs one = 1
  base_eq : t.regs base = 2 ^ ℓ

/-- Invariant during `addBody` loop (`k = 0 .. numDigits ℓ u`). -/
private structure AddLoopInv (arr₀ len₀ ℓ f₀ outer₀ acc u ptrU : ℕ) (m₀ : ℕ → ℕ)
    (k : ℕ) (t : Data 16) : Prop where
  fixed : SumFixed arr₀ len₀ ℓ f₀ t
  outer_eq : t.regs outerIdx = outer₀
  accLen_eq : t.regs accLen = numDigits ℓ acc
  curPtr_eq : t.regs curPtr = ptrU + 2
  curLen_eq : t.regs curLen = numDigits ℓ u
  carry_le : t.regs carry ≤ 1
  sign_eq : t.mem f₀ = 0
  dig_lt : ∀ i, t.mem (f₀ + 2 + i) < 2 ^ ℓ
  zero_above : ZeroAbove t.mem (f₀ + 2 + max (numDigits ℓ acc) k)
  val_eq : Nat.ofDigits (2 ^ ℓ) (memSlice t.mem (f₀ + 2) (max (numDigits ℓ acc) k)) +
      (2 ^ ℓ) ^ k * t.regs carry =
    acc + Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take k)
  sum_le : (memSlice t.mem (f₀ + 2) (max (numDigits ℓ acc) k)).sum + t.regs carry ≤
    digitSum ℓ acc + (2 ^ ℓ - 1) * k
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + max (numDigits ℓ acc) k)

/-- Fixed registers preserved across `addBody` when only `va`, `vb`, `carry`, and `j` change. -/
private theorem addBody_fixed {arr₀ len₀ ℓ f₀ : ℕ} {t z : Data 16}
    (hf : SumFixed arr₀ len₀ ℓ f₀ t)
    (hr : ∀ r, r ≠ va → r ≠ vb → r ≠ carry → r ≠ j → z.regs r = t.regs r) :
    SumFixed arr₀ len₀ ℓ f₀ z :=
  ⟨(hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.arr_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.len_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.ell_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.out_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.fr_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.zero_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.one_eq,
   (hr _ (by decide) (by decide) (by decide) (by decide)).trans hf.base_eq⟩

/-- Shared post-state invariant for `addBody`, handling both the carry and no-carry branches. -/
private theorem addBody_post {arr₀ len₀ ℓ f₀ outer₀ acc u ptrU d c' : ℕ} {m₀ : ℕ → ℕ}
    (hlt : ∀ {t : Data 16}, t.regs j < numDigits ℓ u → True)
    {t z : Data 16} (ht : AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀ (t.regs j) t)
    (hjlt : t.regs j < numDigits ℓ u) (hd_lt : d < 2 ^ ℓ) (hc'_le : c' ≤ 1)
    (hd_val : d + 2 ^ ℓ * c' =
      (Nat.digits (2 ^ ℓ) u)[t.regs j]'hjlt + t.mem (f₀ + 2 + t.regs j) + t.regs carry)
    (hd_sum : d + c' ≤ t.mem (f₀ + 2 + t.regs j) + t.regs carry + (2 ^ ℓ - 1))
    (hz_mem : z.mem = Function.update t.mem (f₀ + 2 + t.regs j) d)
    (hz_regs : ∀ r, r ≠ va → r ≠ vb → r ≠ carry → r ≠ j → z.regs r = t.regs r)
    (hz_c : z.regs carry = c') (hz_j : z.regs j = t.regs j + 1) :
    AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀ (t.regs j + 1) z ∧ z.regs j = t.regs j + 1 := by
  have _ := hlt hjlt
  set M := max (numDigits ℓ acc) (t.regs j + 1)
  have hval_M : Nat.ofDigits (2 ^ ℓ) (memSlice t.mem (f₀ + 2) M) +
      (2 ^ ℓ) ^ (t.regs j) * t.regs carry =
      acc + Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take (t.regs j)) := by
    rw [ofDigits_memSlice_eq_of_zero (k := max (numDigits ℓ acc) (t.regs j)) (by omega)
      (fun i hi => ht.zero_above (f₀ + 2 + i) (by omega))]
    exact ht.val_eq
  have hsum_M : (memSlice t.mem (f₀ + 2) M).sum + t.regs carry ≤
      digitSum ℓ acc + (2 ^ ℓ - 1) * t.regs j := by
    rw [sum_memSlice_eq_of_zero (k := max (numDigits ℓ acc) (t.regs j)) (by omega)
      (fun i hi => ht.zero_above (f₀ + 2 + i) (by omega))]
    exact ht.sum_le
  have htakeU : Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take (t.regs j + 1)) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take (t.regs j)) +
        (2 ^ ℓ) ^ (t.regs j) * (Nat.digits (2 ^ ℓ) u)[t.regs j]'hjlt := by
    simpa only [List.getD_eq_getElem _ _ hjlt] using
      ofDigits_take_succ (2 ^ ℓ) (Nat.digits (2 ^ ℓ) u) (t.regs j)
  refine ⟨⟨addBody_fixed ht.fixed hz_regs,
    (hz_regs _ (by decide) (by decide) (by decide) (by decide)).trans ht.outer_eq,
    (hz_regs _ (by decide) (by decide) (by decide) (by decide)).trans ht.accLen_eq,
    (hz_regs _ (by decide) (by decide) (by decide) (by decide)).trans ht.curPtr_eq,
    (hz_regs _ (by decide) (by decide) (by decide) (by decide)).trans ht.curLen_eq,
    by rw [hz_c]; exact hc'_le,
    by rw [hz_mem, Function.update_of_ne (by omega)]; exact ht.sign_eq, ?_, ?_, ?_, ?_, ?_⟩, hz_j⟩
  · intro i; rw [hz_mem]
    by_cases hik : i = t.regs j
    · subst hik; rw [Function.update_self]; exact hd_lt
    · rw [Function.update_of_ne (by omega)]; exact ht.dig_lt i
  · intro p hp; rw [hz_mem, Function.update_of_ne (by omega)]; exact ht.zero_above p (by omega)
  · rw [hz_mem, hz_c, show max (numDigits ℓ acc) (t.regs j + 1) = M from rfl, htakeU, Nat.pow_succ]
    have hupd := ofDigits_memSlice_update (B := 2 ^ ℓ) (base := f₀ + 2) (m := M) (p := t.regs j)
      (v := d) (mem := t.mem) (by omega)
    have hmul := congrArg ((2 ^ ℓ) ^ (t.regs j) * ·) hd_val
    have hring1 : (2 ^ ℓ) ^ (t.regs j) * (d + 2 ^ ℓ * c') =
        (2 ^ ℓ) ^ (t.regs j) * d + (2 ^ ℓ) ^ (t.regs j) * 2 ^ ℓ * c' := by ring
    have hring2 : (2 ^ ℓ) ^ (t.regs j) * ((Nat.digits (2 ^ ℓ) u)[t.regs j]'hjlt +
        t.mem (f₀ + 2 + t.regs j) + t.regs carry) =
        (2 ^ ℓ) ^ (t.regs j) * (Nat.digits (2 ^ ℓ) u)[t.regs j]'hjlt +
        (2 ^ ℓ) ^ (t.regs j) * t.mem (f₀ + 2 + t.regs j) +
        (2 ^ ℓ) ^ (t.regs j) * t.regs carry := by ring
    linarith [hval_M, hupd, hmul, hring1, hring2]
  · rw [hz_mem, hz_c, show max (numDigits ℓ acc) (t.regs j + 1) = M from rfl, Nat.mul_add,
      Nat.mul_one]
    have hupd := sum_memSlice_update (base := f₀ + 2) (m := M) (p := t.regs j) (v := d)
      (mem := t.mem) (by omega)
    omega
  · rw [hz_mem]; exact (ht.frame.mono le_rfl (by omega)).update (by omega) (by omega)

private theorem addBody_step {w arr₀ len₀ ℓ f₀ outer₀ acc u ptrU : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hu : HoldsNum m₀ ptrU ℓ u) (hdisjU : ptrU + 2 + numDigits ℓ u ≤ f₀)
    (hfit : Fits w (f₀ + 2 + max (numDigits ℓ acc) (numDigits ℓ u)))
    {t : Data 16} (ht : AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀ (t.regs j) t)
    (hlt : t.regs j < numDigits ℓ u) :
    ∃ z, ExecWithin w addBody t z 13 ∧
      AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀ (t.regs j + 1) z ∧
      z.regs j = t.regs j + 1 := by
  have hB := one_lt_two_pow_of_pos hℓ
  have h2pow := two_mul_pow_le_of_fits hf_pow
  have hf := ht.fixed
  have hreadU : t.mem (ptrU + 2 + t.regs j) = (Nat.digits (2 ^ ℓ) u)[t.regs j]'hlt := by
    rw [ht.frame.eq_of_lt (by omega)]; exact hu.digit (t.regs j) hlt
  have hdU_lt : (Nat.digits (2 ^ ℓ) u)[t.regs j]'hlt < 2 ^ ℓ :=
    Nat.digits_lt_base hB (List.getElem_mem hlt)
  have hdA_lt : t.mem (f₀ + 2 + t.regs j) < 2 ^ ℓ := ht.dig_lt (t.regs j)
  have hcle := ht.carry_le
  have hsum_fit : Fits w ((Nat.digits (2 ^ ℓ) u)[t.regs j]'hlt +
      t.mem (f₀ + 2 + t.regs j) + t.regs carry) := by unfold Fits; omega
  have hf_pu : Fits w (ptrU + 2 + t.regs j) := hfit.of_le (by omega)
  have hf_fk : Fits w (f₀ + 2 + t.regs j) := hfit.of_le (by omega)
  have hf_k1 : Fits w (t.regs j + 1) := hfit.of_le (by omega)
  have hsum2_fit : Fits w ((Nat.digits (2 ^ ℓ) u)[t.regs j]'hlt + t.mem (f₀ + 2 + t.regs j)) :=
    hsum_fit.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold addBody
  wram_exec [ht.curPtr_eq, hf.fr_eq, hf.base_eq, hf.one_eq, hreadU, hf_pu, hf_fk, hf_k1,
    hsum2_fit, hsum_fit, hsum_fit.of_le (Nat.sub_le _ _)]
  · exact addBody_post (fun _ => trivial) ht hlt hc (Nat.zero_le 1) (by omega) (by omega) rfl
      (fun r h1 h2 h3 h4 => by
        simp only [Data.set, Data.write, Function.update_of_ne h4, Function.update_of_ne h3,
          Function.update_of_ne h2, Function.update_of_ne h1])
      (by wram_simp) (by wram_simp)
  · exact addBody_post (fun _ => trivial) ht hlt (by omega) le_rfl (by omega) (by omega) rfl
      (fun r h1 h2 h3 h4 => by
        simp only [Data.set, Data.write, Function.update_of_ne h4, Function.update_of_ne h3,
          Function.update_of_ne h2, Function.update_of_ne h1])
      (by wram_simp) (by wram_simp)

/-- Invariant during `carryBody` propagation loop (`carry ∈ {0, 1}`). -/
private structure CarryInv (arr₀ len₀ ℓ f₀ outer₀ acc u : ℕ) (m₀ : ℕ → ℕ)
    (t : Data 16) : Prop where
  fixed : SumFixed arr₀ len₀ ℓ f₀ t
  outer_eq : t.regs outerIdx = outer₀
  accLen_eq : t.regs accLen = numDigits ℓ acc
  j_ge : numDigits ℓ u ≤ t.regs j
  carry_le : t.regs carry ≤ 1
  sign_eq : t.mem f₀ = 0
  dig_lt : ∀ i, t.mem (f₀ + 2 + i) < 2 ^ ℓ
  zero_above : ZeroAbove t.mem (f₀ + 2 + max (numDigits ℓ acc) (t.regs j))
  val_eq : Nat.ofDigits (2 ^ ℓ) (memSlice t.mem (f₀ + 2) (max (numDigits ℓ acc) (t.regs j))) +
      (2 ^ ℓ) ^ (t.regs j) * t.regs carry = acc + u
  top_nz : t.regs carry = 0 → 0 < numDigits ℓ u →
    t.mem (f₀ + 2 + (max (numDigits ℓ acc) (t.regs j) - 1)) ≠ 0
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + max (numDigits ℓ acc) (t.regs j))

/-- When `carry = 0` and `0 < numDigits ℓ u`, the top digit of `max (numDigits ℓ acc) k` is
nonzero, proved directly from the value lower bound. -/
private theorem top_digit_ne_zero_of_val {ℓ f₀ acc u M : ℕ} {mem : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hM : M = max (numDigits ℓ acc) (numDigits ℓ u))
    (hdig : ∀ i < M, mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval : Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) M) = acc + u)
    (hpos : 0 < numDigits ℓ u) :
    mem (f₀ + 2 + (M - 1)) ≠ 0 := by
  have hB := one_lt_two_pow_of_pos hℓ
  have hMpos : 0 < M := by omega
  intro hz
  have hge : (2 ^ ℓ) ^ (M - 1) ≤ acc + u := by
    by_cases hda : numDigits ℓ acc = M
    · have ha : acc ≠ 0 := fun h0 => by rw [h0, numDigits_zero] at hda; omega
      have := base_pow_pred_numDigits_le (ℓ := ℓ) ha
      rw [hda] at this; omega
    · have hdu : numDigits ℓ u = M := by omega
      have hu : u ≠ 0 := fun h0 => by rw [h0, numDigits_zero] at hdu; omega
      have := base_pow_pred_numDigits_le (ℓ := ℓ) hu
      rw [hdu] at this; omega
  have hsp : memSlice mem (f₀ + 2) M =
      memSlice mem (f₀ + 2) (M - 1) ++ [mem (f₀ + 2 + (M - 1))] := by
    rw [← memSlice_succ, Nat.sub_add_cancel hMpos]
  rw [hsp, hz, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.mul_zero, Nat.add_zero] at hval
  have hlt := Nat.ofDigits_lt_base_pow_length hB (l := memSlice mem (f₀ + 2) (M - 1))
    (fun d hd => by
      rw [memSlice, List.mem_map] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      rw [List.mem_range] at hi
      exact hdig i (by omega))
  rw [length_memSlice, hval] at hlt
  omega

/-- When carry absorption terminates at position `k < M`, the top digit at `M - 1` is nonzero. -/
private theorem carry_top_nz {ℓ f₀ acc u k M : ℕ} {mem : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hM : M = max (numDigits ℓ acc) (k + 1)) (hltB : mem (f₀ + 2 + k) + 1 < 2 ^ ℓ)
    (hdig : ∀ i, mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval_M : Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) M) + (2 ^ ℓ) ^ k * 1 = acc + u) :
    Function.update mem (f₀ + 2 + k) (mem (f₀ + 2 + k) + 1) (f₀ + 2 + (M - 1)) ≠ 0 := by
  have hB := one_lt_two_pow_of_pos hℓ
  by_cases htop : k = M - 1
  · rw [← htop, Function.update_self]; omega
  · rw [Function.update_of_ne (by omega)]
    have ha_pos : 0 < numDigits ℓ acc := by omega
    have ha_ne : acc ≠ 0 := fun h0 => by rw [h0, numDigits_zero] at ha_pos; omega
    have hM_eq : M = numDigits ℓ acc := by omega
    have hval_t : Nat.ofDigits (2 ^ ℓ) (memSlice (Function.update mem (f₀ + 2 + k)
        (mem (f₀ + 2 + k) + 1)) (f₀ + 2) M) = acc + u := by
      have hupd := ofDigits_memSlice_update (B := 2 ^ ℓ) (base := f₀ + 2) (m := M) (p := k)
        (v := mem (f₀ + 2 + k) + 1) (mem := mem) (by omega)
      nlinarith [hval_M, hupd]
    have hge_top : (2 ^ ℓ) ^ (M - 1) ≤ acc + u := by
      have h1 := base_pow_pred_numDigits_le (ℓ := ℓ) ha_ne; rw [← hM_eq] at h1; omega
    intro hz_top
    have hsp : memSlice (Function.update mem (f₀ + 2 + k) (mem (f₀ + 2 + k) + 1)) (f₀ + 2) M =
        memSlice (Function.update mem (f₀ + 2 + k) (mem (f₀ + 2 + k) + 1)) (f₀ + 2) (M - 1) ++
          [mem (f₀ + 2 + (M - 1))] := by
      have hM1 : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hM1, memSlice_succ]
      rw [Function.update_of_ne (by omega)]
    rw [hsp, hz_top, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.mul_zero,
      Nat.add_zero] at hval_t
    have hlt_low := Nat.ofDigits_lt_base_pow_length hB
      (l := memSlice (Function.update mem (f₀ + 2 + k) (mem (f₀ + 2 + k) + 1)) (f₀ + 2) (M - 1))
      (fun d hd => by
        rw [memSlice, List.mem_map] at hd; obtain ⟨i, hi, rfl⟩ := hd; rw [List.mem_range] at hi
        by_cases hik : i = k
        · subst hik; rw [Function.update_self]; exact hltB
        · rw [Function.update_of_ne (by omega)]; exact hdig i)
    rw [length_memSlice, hval_t] at hlt_low; omega

/-- One step of `carryBody` when `s.mem (f₀ + 2 + j) + 1 < 2 ^ ℓ` (carry absorbed). -/
private theorem carryBody_step_stop {w arr₀ len₀ ℓ f₀ outer₀ acc u S : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hfit_end : Fits w (f₀ + 2 + numDigits ℓ (acc + u)))
    {s : Data 16} (hs : CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ s)
    (hc1 : s.regs carry = 1) (hk_lt_nd : s.regs j < numDigits ℓ (acc + u))
    (hm : (memSlice s.mem (f₀ + 2) (max (numDigits ℓ acc) (s.regs j))).sum = S)
    (hltB : s.mem (f₀ + 2 + s.regs j) + 1 < 2 ^ ℓ) :
    ∃ t, ExecWithin w carryBody s t 8 ∧ CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ t ∧
      t.regs carry = 0 ∧
      (memSlice t.mem (f₀ + 2) (max (numDigits ℓ acc) (t.regs j))).sum = S + 1 := by
  set M := max (numDigits ℓ acc) (s.regs j + 1)
  have hf := hs.fixed
  have h2pow := two_mul_pow_le_of_fits hf_pow
  have hdk_lt := hs.dig_lt (s.regs j)
  have hf_va1 : Fits w (s.mem (f₀ + 2 + s.regs j) + 1) := by unfold Fits; omega
  have hval_M : Nat.ofDigits (2 ^ ℓ) (memSlice s.mem (f₀ + 2) M) + (2 ^ ℓ) ^ (s.regs j) * 1 =
      acc + u := by
    rw [ofDigits_memSlice_eq_of_zero (k := max (numDigits ℓ acc) (s.regs j)) (by omega)
      (fun i hi => hs.zero_above (f₀ + 2 + i) (by omega)), ← hc1]; exact hs.val_eq
  have hsum_M : (memSlice s.mem (f₀ + 2) M).sum = S := by
    rw [sum_memSlice_eq_of_zero (k := max (numDigits ℓ acc) (s.regs j)) (by omega)
      (fun i hi => hs.zero_above (f₀ + 2 + i) (by omega)), hm]
  have hf_fk : Fits w (f₀ + 2 + s.regs j) := hfit_end.of_le (by omega)
  have hf_k1 : Fits w (s.regs j + 1) := hfit_end.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold carryBody
  wram_exec [hf.fr_eq, hf.one_eq, hf.base_eq, hf.zero_eq, hf_fk, hf_k1, hf_va1]
  refine ⟨⟨⟨by wram_simp [hf.arr_eq], by wram_simp [hf.len_eq], by wram_simp [hf.ell_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
    by wram_simp [hf.one_eq], by wram_simp [hf.base_eq]⟩,
    by wram_simp [hs.outer_eq], by wram_simp [hs.accLen_eq],
    by wram_simp; have := hs.j_ge; omega, by wram_simp, by wram_simp; exact hs.sign_eq,
    ?_, ?_, ?_, ?_,
    by wram_simp; exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)⟩,
    by wram_simp, ?_⟩
  · intro i; simp only [Data.set, Data.write]
    by_cases hik : i = s.regs j
    · subst hik; rw [Function.update_self]; exact hltB
    · rw [Function.update_of_ne (by omega)]; exact hs.dig_lt i
  · intro p hp; wram_simp at hp ⊢; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hs.zero_above p (by omega)
  · wram_simp; rw [show max (numDigits ℓ acc) (s.regs j + 1) = M from rfl]
    have hupd := ofDigits_memSlice_update (B := 2 ^ ℓ) (base := f₀ + 2) (m := M)
      (p := s.regs j) (v := s.mem (f₀ + 2 + s.regs j) + 1) (mem := s.mem) (by omega)
    rw [Nat.mul_zero, Nat.add_zero]; nlinarith [hval_M, hupd]
  · intro _ _; wram_simp; simp only [Data.set, Data.write]
    exact carry_top_nz hℓ rfl hltB hs.dig_lt hval_M
  · wram_simp; rw [show max (numDigits ℓ acc) (s.regs j + 1) = M from rfl]
    have hupd := sum_memSlice_update (base := f₀ + 2) (m := M) (p := s.regs j)
      (v := s.mem (f₀ + 2 + s.regs j) + 1) (mem := s.mem) (by omega)
    omega

/-- One step of `carryBody` when `s.mem (f₀ + 2 + j) = 2 ^ ℓ - 1` (carry propagates). -/
private theorem carryBody_step_cont {w arr₀ len₀ ℓ f₀ outer₀ acc u S : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hfit_end : Fits w (f₀ + 2 + numDigits ℓ (acc + u)))
    {s : Data 16} (hs : CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ s)
    (hc1 : s.regs carry = 1) (hk_lt_nd : s.regs j < numDigits ℓ (acc + u))
    (hm : (memSlice s.mem (f₀ + 2) (max (numDigits ℓ acc) (s.regs j))).sum = S)
    (hgeB : ¬ s.mem (f₀ + 2 + s.regs j) + 1 < 2 ^ ℓ) :
    ∃ t, ExecWithin w carryBody s t 8 ∧ CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ t ∧
      t.regs carry = 1 ∧
      (memSlice t.mem (f₀ + 2) (max (numDigits ℓ acc) (t.regs j))).sum + (2 ^ ℓ - 1) = S := by
  set M := max (numDigits ℓ acc) (s.regs j + 1)
  have hf := hs.fixed
  have h2pow := two_mul_pow_le_of_fits hf_pow
  have hdk_lt := hs.dig_lt (s.regs j)
  have hdk_eq : s.mem (f₀ + 2 + s.regs j) = 2 ^ ℓ - 1 := by omega
  have hf_va1 : Fits w (s.mem (f₀ + 2 + s.regs j) + 1) := by unfold Fits; omega
  have hval_M : Nat.ofDigits (2 ^ ℓ) (memSlice s.mem (f₀ + 2) M) + (2 ^ ℓ) ^ (s.regs j) * 1 =
      acc + u := by
    rw [ofDigits_memSlice_eq_of_zero (k := max (numDigits ℓ acc) (s.regs j)) (by omega)
      (fun i hi => hs.zero_above (f₀ + 2 + i) (by omega)), ← hc1]; exact hs.val_eq
  have hsum_M : (memSlice s.mem (f₀ + 2) M).sum = S := by
    rw [sum_memSlice_eq_of_zero (k := max (numDigits ℓ acc) (s.regs j)) (by omega)
      (fun i hi => hs.zero_above (f₀ + 2 + i) (by omega)), hm]
  have hf_fk : Fits w (f₀ + 2 + s.regs j) := hfit_end.of_le (by omega)
  have hf_k1 : Fits w (s.regs j + 1) := hfit_end.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold carryBody
  wram_exec [hf.fr_eq, hf.one_eq, hf.base_eq, hf.zero_eq, hf_fk, hf_k1, hf_va1]
  refine ⟨⟨⟨by wram_simp [hf.arr_eq], by wram_simp [hf.len_eq], by wram_simp [hf.ell_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
    by wram_simp [hf.one_eq], by wram_simp [hf.base_eq]⟩,
    by wram_simp [hs.outer_eq], by wram_simp [hs.accLen_eq],
    by wram_simp; have := hs.j_ge; omega, by wram_simp, by wram_simp; exact hs.sign_eq,
    ?_, ?_, ?_, fun h0 => by wram_simp at h0,
    by wram_simp; exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)⟩,
    by wram_simp, ?_⟩
  · intro i; simp only [Data.set, Data.write]
    by_cases hik : i = s.regs j
    · subst hik; rw [Function.update_self]; exact Nat.two_pow_pos ℓ
    · rw [Function.update_of_ne (by omega)]; exact hs.dig_lt i
  · intro p hp; wram_simp at hp ⊢; simp only [Data.set, Data.write]
    rw [Function.update_of_ne (by omega)]; exact hs.zero_above p (by omega)
  · wram_simp; rw [show max (numDigits ℓ acc) (s.regs j + 1) = M from rfl]
    have hupd := ofDigits_memSlice_update (B := 2 ^ ℓ) (base := f₀ + 2) (m := M)
      (p := s.regs j) (v := 0) (mem := s.mem) (by omega)
    rw [Nat.mul_one, Nat.pow_succ]; rw [hdk_eq, Nat.mul_zero, Nat.add_zero] at hupd
    have hsp : (2 ^ ℓ - 1) + 1 = 2 ^ ℓ := by have := one_lt_two_pow_of_pos hℓ; omega
    have hmul := congrArg ((2 ^ ℓ) ^ (s.regs j) * ·) hsp
    nlinarith [hval_M, hupd, hmul]
  · wram_simp; rw [show max (numDigits ℓ acc) (s.regs j + 1) = M from rfl]
    have hupd := sum_memSlice_update (base := f₀ + 2) (m := M) (p := s.regs j) (v := 0)
      (mem := s.mem) (by omega)
    rw [hdk_eq, hsum_M, Nat.add_zero] at hupd; exact hupd

/-- Execute `carryBody` loop, returning the exact count `K` of continuing carries and proving
the telescoping digit-sum inequality `S_final + (2 ^ ℓ - 1) * K ≤ S_start + carry_start`. -/
private theorem exec_carry_loop {w arr₀ len₀ ℓ f₀ outer₀ acc u : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hfit_end : Fits w (f₀ + 2 + numDigits ℓ (acc + u)))
    {s : Data 16} (hs : CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ s) :
    ∃ y K, ExecWithin w (.loop (.lt zero carry) carryBody) s y (10 * K + 12) ∧
      CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ y ∧ y.regs carry = 0 ∧
      (memSlice y.mem (f₀ + 2) (max (numDigits ℓ acc) (y.regs j))).sum + (2 ^ ℓ - 1) * K ≤
        (memSlice s.mem (f₀ + 2) (max (numDigits ℓ acc) (s.regs j))).sum + s.regs carry := by
  have hB := one_lt_two_pow_of_pos hℓ
  induction hm : (memSlice s.mem (f₀ + 2) (max (numDigits ℓ acc) (s.regs j))).sum using
      Nat.strong_induction_on generalizing s with
  | _ S ih =>
    by_cases hc : s.regs carry = 0
    · refine ⟨s, 0,
        (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hs.fixed.zero_eq, hc]; omega)).mono
          (by omega), hs, hc, by omega⟩
    · have hc1 : s.regs carry = 1 := by have := hs.carry_le; omega
      have hcond : (Cond.lt zero carry).Holds s := by
        simp only [Cond.holds_lt, hs.fixed.zero_eq, hc1]; omega
      have hk_lt_nd : s.regs j < numDigits ℓ (acc + u) := by
        have hge : (2 ^ ℓ) ^ (s.regs j) ≤ acc + u := by
          have := hs.val_eq; rw [hc1, Nat.mul_one] at this; omega
        by_contra hnot; push Not at hnot
        have hlt := (lt_base_pow_numDigits (ℓ := ℓ) (x := acc + u) hℓ).trans_le
          (Nat.pow_le_pow_right Nat.one_le_two_pow hnot)
        omega
      by_cases hltB : s.mem (f₀ + 2 + s.regs j) + 1 < 2 ^ ℓ
      · obtain ⟨t, ht_exec, ht_inv, ht_c0, ht_sum⟩ :=
          carryBody_step_stop hℓ hf_pow hfit_end hs hc1 hk_lt_nd hm hltB
        have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := carryBody)
          (cond := .lt zero carry) (x := t)
          (by simp only [Cond.holds_lt, ht_inv.fixed.zero_eq, ht_c0]; omega)
        exact ⟨t, 0, (ExecWithin.loop_iter hcond ht_exec hexit).mono (by omega),
          ht_inv, ht_c0, by rw [ht_sum, hc1, Nat.mul_zero, Nat.add_zero]⟩
      · obtain ⟨t, ht_exec, ht_inv, _, ht_sum⟩ :=
          carryBody_step_cont hℓ hf_pow hfit_end hs hc1 hk_lt_nd hm hltB
        obtain ⟨y, K', hy_exec, hy_inv, hy_c0, hy_sum⟩ := ih _ (by omega) ht_inv rfl
        refine ⟨y, K' + 1, (ExecWithin.loop_iter hcond ht_exec hy_exec).mono (by omega),
          hy_inv, hy_c0, ?_⟩
        nlinarith [ht_sum, hy_sum, hc1]

/-- Turn a completed `CarryInv` with `carry = 0` into `AccState` for `acc + u`. -/
private theorem accState_of_carryInv {arr₀ len₀ ℓ f₀ outer₀ acc u : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hu_pos : 0 < numDigits ℓ u)
    {y : Data 16} (hy : CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ y) (hc0 : y.regs carry = 0) :
    max (numDigits ℓ acc) (y.regs j) = numDigits ℓ (acc + u) ∧
      AccState ℓ f₀ m₀ y.mem (acc + u) := by
  set M := max (numDigits ℓ acc) (y.regs j)
  have hB := one_lt_two_pow_of_pos hℓ
  have hval : Nat.ofDigits (2 ^ ℓ) (memSlice y.mem (f₀ + 2) M) = acc + u := by
    have := hy.val_eq; rwa [hc0, Nat.mul_zero, Nat.add_zero] at this
  have hdig : Nat.digits (2 ^ ℓ) (acc + u) = memSlice y.mem (f₀ + 2) M := by
    refine digits_eq_of_ofDigits hB ?_ ?_ hval
    · intro d hd
      rw [memSlice, List.mem_map] at hd
      obtain ⟨i, hi, rfl⟩ := hd; exact hy.dig_lt i
    · intro _
      rw [List.getLast_eq_getElem, getElem_memSlice, length_memSlice]
      exact hy.top_nz hc0 hu_pos
  have hM : M = numDigits ℓ (acc + u) := by rw [numDigits, hdig, length_memSlice]
  refine ⟨hM, ⟨hy.sign_eq, fun i hi => ?_, hM ▸ hy.zero_above, hM ▸ hy.frame⟩⟩
  have hik : i < M := by dsimp only [numDigits] at hM; omega
  have hget : (Nat.digits (2 ^ ℓ) (acc + u))[i]'hi =
      (memSlice y.mem (f₀ + 2) M)[i]'(by rw [length_memSlice]; exact hik) := by congr 1
  rw [hget, getElem_memSlice]

/-- Epilogue of `addOneNonzero`: set `accLen ← max accLen j`. -/
private theorem exec_addOneNonzero_max {w arr₀ len₀ ℓ f₀ outer₀ acc u : ℕ} {m₀ : ℕ → ℕ}
    {z : Data 16} (hz_inv : CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ z)
    (hM_eq : max (numDigits ℓ acc) (z.regs j) = numDigits ℓ (acc + u)) :
    ∃ y, ExecWithin w
        (ram[ if accLen < j then [ accLen ← j ] else [ accLen ← accLen ] ] : Code .standard 16)
        z y 3 ∧ SumFixed arr₀ len₀ ℓ f₀ y ∧ y.regs outerIdx = outer₀ ∧
      y.regs accLen = numDigits ℓ (acc + u) ∧ y.mem = z.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [hz_inv.accLen_eq]
  · exact ⟨⟨by wram_simp [hz_inv.fixed.arr_eq], by wram_simp [hz_inv.fixed.len_eq],
      by wram_simp [hz_inv.fixed.ell_eq], by wram_simp [hz_inv.fixed.out_eq],
      by wram_simp [hz_inv.fixed.fr_eq], by wram_simp [hz_inv.fixed.zero_eq],
      by wram_simp [hz_inv.fixed.one_eq], by wram_simp [hz_inv.fixed.base_eq]⟩,
      by wram_simp [hz_inv.outer_eq], by wram_simp; omega, rfl⟩
  · exact ⟨⟨by wram_simp [hz_inv.fixed.arr_eq], by wram_simp [hz_inv.fixed.len_eq],
      by wram_simp [hz_inv.fixed.ell_eq], by wram_simp [hz_inv.fixed.out_eq],
      by wram_simp [hz_inv.fixed.fr_eq], by wram_simp [hz_inv.fixed.zero_eq],
      by wram_simp [hz_inv.fixed.one_eq], by wram_simp [hz_inv.fixed.base_eq]⟩,
      by wram_simp [hz_inv.outer_eq], by wram_simp; omega, rfl⟩

/-- Convert a finished `AddLoopInv` at `j = numDigits ℓ u` into `CarryInv`. -/
private theorem carryInv_of_addLoopInv {arr₀ len₀ ℓ f₀ outer₀ acc u ptrU : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) {t : Data 16}
    (ht_inv : AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀ (numDigits ℓ u) t)
    (ht_j : t.regs j = numDigits ℓ u) :
    CarryInv arr₀ len₀ ℓ f₀ outer₀ acc u m₀ t := by
  refine ⟨ht_inv.fixed, ht_inv.outer_eq, ht_inv.accLen_eq, ht_j.symm.le, ht_inv.carry_le,
    ht_inv.sign_eq, ht_inv.dig_lt, ht_j ▸ ht_inv.zero_above, ?_, ?_, ht_j ▸ ht_inv.frame⟩
  · rw [ht_j]
    have hv := ht_inv.val_eq
    rwa [List.take_of_length_le (show (Nat.digits (2 ^ ℓ) u).length ≤ numDigits ℓ u from le_rfl),
      Nat.ofDigits_digits] at hv
  · intro hc0 hupos; rw [ht_j]
    have hv := ht_inv.val_eq
    rw [List.take_of_length_le (show (Nat.digits (2 ^ ℓ) u).length ≤ numDigits ℓ u from le_rfl),
      Nat.ofDigits_digits, hc0, Nat.mul_zero, Nat.add_zero] at hv
    exact top_digit_ne_zero_of_val hℓ rfl (fun i _ => ht_inv.dig_lt i) hv hupos

/-- Execute `addOneNonzero` for one positive summand `u`. -/
private theorem exec_addOneNonzero {w arr₀ len₀ ℓ f₀ outer₀ acc u ptrU : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hu : HoldsNum m₀ ptrU ℓ u) (hdisjU : ptrU + 2 + numDigits ℓ u ≤ f₀)
    (hu_pos : 0 < numDigits ℓ u)
    (hfit_end : Fits w (f₀ + 2 + numDigits ℓ (acc + u)))
    {s : Data 16} (hsf : SumFixed arr₀ len₀ ℓ f₀ s)
    (hacc : AccState ℓ f₀ m₀ s.mem acc)
    (houter : s.regs outerIdx = outer₀) (haccLen : s.regs accLen = numDigits ℓ acc)
    (hcurP : s.regs curPtr = ptrU + 2) (hcurL : s.regs curLen = numDigits ℓ u) :
    ∃ y K, ExecWithin w addOneNonzero s y (15 * numDigits ℓ u + 10 * K + 21) ∧
      SumFixed arr₀ len₀ ℓ f₀ y ∧ y.regs outerIdx = outer₀ ∧
      y.regs accLen = numDigits ℓ (acc + u) ∧ AccState ℓ f₀ m₀ y.mem (acc + u) ∧
      digitSum ℓ (acc + u) + (2 ^ ℓ - 1) * K ≤ digitSum ℓ acc + (2 ^ ℓ - 1) * numDigits ℓ u := by
  have hfit_mid : Fits w (f₀ + 2 + max (numDigits ℓ acc) (numDigits ℓ u)) := by
    have h1 := numDigits_le_of_le hℓ (Nat.le_add_right acc u)
    have h2 := numDigits_le_of_le hℓ (Nat.le_add_left u acc)
    exact hfit_end.of_le (by omega)
  let s₁ := (s.set carry 0).set j 0
  have hsetup : ExecWithin w (ram[ carry ← #0; j ← #0 ] : Code .standard 16) s s₁ 2 :=
    (ExecWithin.const (fits_zero w)).seq (ExecWithin.const (fits_zero w))
  have hinv0 : AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀ 0 s₁ :=
    ⟨⟨by dsimp only [s₁]; wram_simp [hsf.arr_eq], by dsimp only [s₁]; wram_simp [hsf.len_eq],
      by dsimp only [s₁]; wram_simp [hsf.ell_eq], by dsimp only [s₁]; wram_simp [hsf.out_eq],
      by dsimp only [s₁]; wram_simp [hsf.fr_eq], by dsimp only [s₁]; wram_simp [hsf.zero_eq],
      by dsimp only [s₁]; wram_simp [hsf.one_eq], by dsimp only [s₁]; wram_simp [hsf.base_eq]⟩,
      by dsimp only [s₁]; wram_simp [houter], by dsimp only [s₁]; wram_simp [haccLen],
      by dsimp only [s₁]; wram_simp [hcurP], by dsimp only [s₁]; wram_simp [hcurL],
      by dsimp only [s₁]; wram_simp, hacc.sign_eq, hacc.digit_lt hℓ,
      by simpa only [s₁, Data.set_mem, Nat.max_zero] using hacc.zero_above,
      by dsimp only [s₁]; wram_simp [Nat.max_zero, List.take_zero, Nat.ofDigits_nil,
          hacc.ofDigits_eq]; omega,
      by dsimp only [s₁]; wram_simp [Nat.max_zero, hacc.sum_eq]; omega,
      by simpa only [s₁, Data.set_mem, Nat.max_zero] using hacc.frame⟩
  obtain ⟨t, ht_exec, ht_inv, ht_j⟩ := ExecWithin.loop_count (w := w) (N := numDigits ℓ u)
    (T := 13) (index := j) (limit := curLen) (body := addBody) (x := s₁)
    (AddLoopInv arr₀ len₀ ℓ f₀ outer₀ acc u ptrU m₀) (fun _ h => h.curLen_eq)
    (fun r hr hlt => addBody_step hℓ hf_pow hu hdisjU hfit_mid hr hlt)
    (by dsimp only [s₁]; wram_simp; exact Nat.zero_le _) hinv0
  obtain ⟨z, K, hz_exec, hz_inv, hz_c0, hz_sum⟩ :=
    exec_carry_loop hℓ hf_pow hfit_end (carryInv_of_addLoopInv hℓ ht_inv ht_j)
  obtain ⟨hM_eq, hz_acc⟩ := accState_of_carryInv hℓ hu_pos hz_inv hz_c0
  obtain ⟨y, hy_exec, hyf, hyo, hya, hym⟩ := exec_addOneNonzero_max hz_inv hM_eq
  have hsum_final : digitSum ℓ (acc + u) + (2 ^ ℓ - 1) * K ≤
      digitSum ℓ acc + (2 ^ ℓ - 1) * numDigits ℓ u := by
    have h1 := ht_inv.sum_le; rw [ht_j, hM_eq, hz_acc.sum_eq] at hz_sum; exact hz_sum.trans h1
  have hcomb : ExecWithin w addOneNonzero s y (15 * numDigits ℓ u + 10 * K + 21) := by
    obtain ⟨_, _, he₁⟩ := hsetup; obtain ⟨_, hn₂, he₂⟩ := ht_exec
    obtain ⟨_, _, he₃⟩ := hz_exec; obtain ⟨_, _, he₄⟩ := hy_exec
    cases he₁ with | seq ha hb =>
      have ht_j0 : s₁.regs j = 0 := by dsimp only [s₁]; wram_simp
      rw [ht_j0, Nat.sub_zero] at hn₂
      exact ⟨_, by omega, ha.seq (hb.seq (he₂.seq (he₃.seq he₄)))⟩
  exact ⟨y, K, hcomb, hyf, hyo, hya, hym ▸ hz_acc, hsum_final⟩

/-! ### Outer loop and top-level specification -/

private structure OuterInv (arr₀ ℓ f₀ : ℕ) (xs : List ℕ) (m₀ : ℕ → ℕ) (t : Data 16) : Prop where
  fixed : SumFixed arr₀ xs.length ℓ f₀ t
  idx_le : t.regs outerIdx ≤ xs.length
  accLen_eq : t.regs accLen = numDigits ℓ (xs.take (t.regs outerIdx)).sum
  acc_state : AccState ℓ f₀ m₀ t.mem (xs.take (t.regs outerIdx)).sum

/-- Potential function for `ExecWithin.loop_potential` on the outer loop of `SumNums`. -/
private def outerPot (ℓ : ℕ) (xs : List ℕ) (t : Data 16) : ℕ :=
  32 * (xs.length - t.regs outerIdx) +
    25 * ((xs.drop (t.regs outerIdx)).map (numDigits ℓ)).sum +
    10 * (digitSum ℓ (xs.take (t.regs outerIdx)).sum / (2 ^ ℓ - 1))

/-- Five-instruction preamble of `outerBody`: load pointer and digit length of `xs[outerIdx]`. -/
private theorem exec_outerBody_pre {w arr₀ ℓ f₀ : ℕ} {xs : List ℕ} {m₀ : ℕ → ℕ}
    {t : Data 16} (ht : OuterInv arr₀ ℓ f₀ xs m₀ t) (hlt : t.regs outerIdx < xs.length)
    (hu : HoldsNum m₀ (m₀ (arr₀ + t.regs outerIdx)) ℓ (xs[t.regs outerIdx]'hlt))
    (hdisjU : m₀ (arr₀ + t.regs outerIdx) + 2 + numDigits ℓ (xs[t.regs outerIdx]'hlt) ≤ f₀)
    (hdisjArr : arr₀ + xs.length ≤ f₀) (hfit : Fits w (f₀ + 2 + numDigits ℓ xs.sum)) :
    ∃ s, ExecWithin w (ram[
        curPtr ← arrBase + outerIdx; curPtr ← *curPtr; curPtr ← curPtr + one;
        curLen ← *curPtr; curPtr ← curPtr + one ] : Code .standard 16) t s 5 ∧
      s.mem = t.mem ∧ SumFixed arr₀ xs.length ℓ f₀ s ∧
      s.regs outerIdx = t.regs outerIdx ∧
      s.regs accLen = numDigits ℓ (xs.take (t.regs outerIdx)).sum ∧
      s.regs curPtr = m₀ (arr₀ + t.regs outerIdx) + 2 ∧
      s.regs curLen = numDigits ℓ (xs[t.regs outerIdx]'hlt) := by
  have hf := ht.fixed
  have hreadAddr : t.mem (arr₀ + t.regs outerIdx) = m₀ (arr₀ + t.regs outerIdx) :=
    ht.acc_state.frame.eq_of_lt (by omega)
  have hreadLen : t.mem (m₀ (arr₀ + t.regs outerIdx) + 1) =
      numDigits ℓ (xs[t.regs outerIdx]'hlt) := by
    rw [ht.acc_state.frame.eq_of_lt (by omega)]; exact hu.len
  have hf_ai : Fits w (arr₀ + t.regs outerIdx) := hfit.of_le (by omega)
  have hf_p1 : Fits w (m₀ (arr₀ + t.regs outerIdx) + 1) := hfit.of_le (by omega)
  have hf_p2 : Fits w (m₀ (arr₀ + t.regs outerIdx) + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hf.arr_eq, hf.one_eq, hreadAddr, hreadLen, hf_ai, hf_p1, hf_p2]
  exact ⟨rfl, ⟨by wram_simp [hf.arr_eq], by wram_simp [hf.len_eq], by wram_simp [hf.ell_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
    by wram_simp [hf.one_eq], by wram_simp [hf.base_eq]⟩,
    by wram_simp, by wram_simp [ht.accLen_eq], by wram_simp, by wram_simp⟩

/-- Assemble `ExecWithin w outerBody t y` from preamble, branch, and `outerIdx++`. -/
private theorem outerBody_combine {w T1 T2 : ℕ} {t s z y : Data 16}
    (hs : ExecWithin w (ram[curPtr ← arrBase + outerIdx; curPtr ← *curPtr; curPtr ← curPtr + one;
      curLen ← *curPtr; curPtr ← curPtr + one] : Code .standard 16) t s 5)
    (hbr : ExecWithin w
      (Code.branch (.lt zero curLen) addOneNonzero (ram[accLen ← accLen])) s z T1)
    (hinc : ExecWithin w (ram[outerIdx ← outerIdx + one] : Code .standard 16) z y 1)
    (hT : 5 + T1 + 1 ≤ T2) : ExecWithin w outerBody t y T2 := by
  obtain ⟨_, _, he₁⟩ := hs; obtain ⟨_, _, he₂⟩ := hbr; obtain ⟨_, _, he₃⟩ := hinc
  cases he₁ with | seq h1 h2 => cases h2 with | seq h2 h3 =>
  cases h3 with | seq h3 h4 => cases h4 with | seq h4 h5 =>
  exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (he₂.seq he₃)))))⟩

/-- Tail of `outerBody` (branch + `outerIdx++`) when `xs[i]` is positive. -/
private theorem outerBody_branch_pos {w arr₀ ℓ f₀ : ℕ} {xs : List ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hdisjArr : arr₀ + xs.length ≤ f₀)
    (hfit : Fits w (f₀ + 2 + numDigits ℓ xs.sum))
    {t s : Data 16} (ht : OuterInv arr₀ ℓ f₀ xs m₀ t) (hlt : t.regs outerIdx < xs.length)
    (hu : HoldsNum m₀ (m₀ (arr₀ + t.regs outerIdx)) ℓ (xs[t.regs outerIdx]'hlt))
    (hdisjU : m₀ (arr₀ + t.regs outerIdx) + 2 + numDigits ℓ (xs[t.regs outerIdx]'hlt) ≤ f₀)
    (hsm : s.mem = t.mem) (hsf : SumFixed arr₀ xs.length ℓ f₀ s)
    (hso : s.regs outerIdx = t.regs outerIdx)
    (hsa : s.regs accLen = numDigits ℓ (xs.take (t.regs outerIdx)).sum)
    (hscp : s.regs curPtr = m₀ (arr₀ + t.regs outerIdx) + 2)
    (hscl : s.regs curLen = numDigits ℓ (xs[t.regs outerIdx]'hlt))
    (hpos : 0 < numDigits ℓ (xs[t.regs outerIdx]'hlt)) :
    ∃ z y T, ExecWithin w
        (Code.branch (.lt zero curLen) addOneNonzero (ram[ accLen ← accLen ])) s z T ∧
      ExecWithin w (ram[ outerIdx ← outerIdx + one ] : Code .standard 16) z y 1 ∧
      OuterInv arr₀ ℓ f₀ xs m₀ y ∧ (5 + T + 1) + 2 + outerPot ℓ xs y ≤ outerPot ℓ xs t := by
  set i := t.regs outerIdx; set acc := (xs.take i).sum; set u := xs[i]'hlt
  have htake : (xs.take (i + 1)).sum = acc + u := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.sum_append, List.sum_singleton]
  have hdrop : ((xs.drop i).map (numDigits ℓ)).sum =
      numDigits ℓ u + ((xs.drop (i + 1)).map (numDigits ℓ)).sum := by
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
  have hle_sum : acc + u ≤ xs.sum := by
    rw [← htake]; exact List.Sublist.sum_le_sum (List.take_sublist _ xs) (fun _ _ => Nat.zero_le _)
  have hfit_end : Fits w (f₀ + 2 + numDigits ℓ (acc + u)) :=
    hfit.of_le (by have := numDigits_le_of_le hℓ hle_sum; omega)
  obtain ⟨z, K, hz_exec, hzf, hzo, hza, hz_acc, hsum_ineq⟩ :=
    exec_addOneNonzero hℓ hf_pow hu hdisjU hpos hfit_end hsf (hsm ▸ ht.acc_state) hso hsa hscp hscl
  have hbr : ExecWithin w (Code.branch (.lt zero curLen) addOneNonzero (ram[ accLen ← accLen ]))
      s z (15 * numDigits ℓ u + 10 * K + 22) :=
    (ExecWithin.branch_pos (by simp only [Cond.holds_lt, hsf.zero_eq, hscl]; exact hpos)
      hz_exec).mono (by omega)
  let y := z.set outerIdx (i + 1)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by have := hlt; omega)
  have hinc : ExecWithin w (ram[ outerIdx ← outerIdx + one ] : Code .standard 16) z y 1 := by
    simpa only [y, BinOp.eval, hzo, hzf.one_eq] using
      ExecWithin.bin (w := w) (f := .add) (d := outerIdx) (i := outerIdx) (j := one) (x := z)
        (by simpa only [BinOp.eval, hzo, hzf.one_eq] using hf_i1)
  have hy_idx : y.regs outerIdx = i + 1 := by dsimp only [y]; wram_simp
  have hy_inv : OuterInv arr₀ ℓ f₀ xs m₀ y :=
    ⟨⟨by dsimp only [y]; wram_simp [hzf.arr_eq], by dsimp only [y]; wram_simp [hzf.len_eq],
      by dsimp only [y]; wram_simp [hzf.ell_eq], by dsimp only [y]; wram_simp [hzf.out_eq],
      by dsimp only [y]; wram_simp [hzf.fr_eq], by dsimp only [y]; wram_simp [hzf.zero_eq],
      by dsimp only [y]; wram_simp [hzf.one_eq], by dsimp only [y]; wram_simp [hzf.base_eq]⟩,
      by rw [hy_idx]; omega, by rw [hy_idx, htake]; dsimp only [y]; wram_simp [hza],
      by rw [hy_idx, htake]; exact hz_acc⟩
  have hB1 : 1 ≤ 2 ^ ℓ - 1 := by have := one_lt_two_pow_of_pos hℓ; omega
  have hdiv := carry_potential_div hB1 hsum_ineq
  refine ⟨z, y, 15 * numDigits ℓ u + 10 * K + 22, hbr, hinc, hy_inv, ?_⟩
  simp only [outerPot]; rw [hy_idx, htake, hdrop]; dsimp only [i, acc, u] at hdiv ⊢; omega

/-- Tail of `outerBody` (branch + `outerIdx++`) when `xs[i] = 0`. -/
private theorem outerBody_branch_zero {w arr₀ ℓ f₀ : ℕ} {xs : List ℕ} {m₀ : ℕ → ℕ}
    (hfit : Fits w (f₀ + 2 + numDigits ℓ xs.sum)) (hdisjArr : arr₀ + xs.length ≤ f₀)
    {t s : Data 16} (ht : OuterInv arr₀ ℓ f₀ xs m₀ t) (hlt : t.regs outerIdx < xs.length)
    (hsm : s.mem = t.mem) (hsf : SumFixed arr₀ xs.length ℓ f₀ s)
    (hso : s.regs outerIdx = t.regs outerIdx)
    (hsa : s.regs accLen = numDigits ℓ (xs.take (t.regs outerIdx)).sum)
    (hscl : s.regs curLen = numDigits ℓ (xs[t.regs outerIdx]'hlt))
    (hpos : ¬ 0 < numDigits ℓ (xs[t.regs outerIdx]'hlt)) :
    ∃ z y, ExecWithin w
        (Code.branch (.lt zero curLen) addOneNonzero (ram[ accLen ← accLen ])) s z 3 ∧
      ExecWithin w (ram[ outerIdx ← outerIdx + one ] : Code .standard 16) z y 1 ∧
      OuterInv arr₀ ℓ f₀ xs m₀ y ∧ 11 + outerPot ℓ xs y ≤ outerPot ℓ xs t := by
  set i := t.regs outerIdx; set acc := (xs.take i).sum; set u := xs[i]'hlt
  have hu0 : u = 0 := (numDigits_eq_zero_iff (ℓ := ℓ)).mp (by omega)
  have hnd0 : numDigits ℓ u = 0 := by rw [hu0, numDigits_zero]
  have htake0 : (xs.take (i + 1)).sum = acc := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.sum_append, List.sum_singleton]
    dsimp only [acc, u] at hu0 ⊢; rw [hu0, Nat.add_zero]
  have hdrop : ((xs.drop i).map (numDigits ℓ)).sum =
      numDigits ℓ u + ((xs.drop (i + 1)).map (numDigits ℓ)).sum := by
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
  let z := s.set accLen (s.regs accLen)
  have hbr : ExecWithin w (Code.branch (.lt zero curLen) addOneNonzero (ram[ accLen ← accLen ]))
      s z 3 :=
    (ExecWithin.branch_neg (by simp only [Cond.holds_lt, hsf.zero_eq, hscl]; exact hpos)
      ExecWithin.copy).mono (by omega)
  let y := z.set outerIdx (i + 1)
  have hf_i1 : Fits w (i + 1) := hfit.of_le (by omega)
  have hinc : ExecWithin w (ram[ outerIdx ← outerIdx + one ] : Code .standard 16) z y 1 := by
    have hz_o : z.regs outerIdx = i := by dsimp only [z]; wram_simp [hso]
    have hz_1 : z.regs one = 1 := by dsimp only [z]; wram_simp [hsf.one_eq]
    simpa only [y, BinOp.eval, hz_o, hz_1] using
      ExecWithin.bin (w := w) (f := .add) (d := outerIdx) (i := outerIdx) (j := one) (x := z)
        (by simpa only [BinOp.eval, hz_o, hz_1] using hf_i1)
  have hy_idx : y.regs outerIdx = i + 1 := by dsimp only [y, z]; wram_simp
  have hy_inv : OuterInv arr₀ ℓ f₀ xs m₀ y :=
    ⟨⟨by dsimp only [y, z]; wram_simp [hsf.arr_eq], by dsimp only [y, z]; wram_simp [hsf.len_eq],
      by dsimp only [y, z]; wram_simp [hsf.ell_eq], by dsimp only [y, z]; wram_simp [hsf.out_eq],
      by dsimp only [y, z]; wram_simp [hsf.fr_eq], by dsimp only [y, z]; wram_simp [hsf.zero_eq],
      by dsimp only [y, z]; wram_simp [hsf.one_eq], by dsimp only [y, z]; wram_simp [hsf.base_eq]⟩,
      by rw [hy_idx]; omega, by rw [hy_idx, htake0]; dsimp only [y, z]; wram_simp [hsa],
      by rw [hy_idx, htake0]; simpa only [y, z, Data.set_mem, hsm] using ht.acc_state⟩
  refine ⟨z, y, hbr, hinc, hy_inv, ?_⟩
  simp only [outerPot]; rw [hy_idx, htake0, hdrop, hnd0]; dsimp only [i, acc, u]; omega

private theorem outerBody_step {w arr₀ ℓ f₀ : ℕ} {xs : List ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (harr : ∀ i (hi : i < xs.length),
      HoldsNum m₀ (m₀ (arr₀ + i)) ℓ (xs[i]'hi) ∧
        m₀ (arr₀ + i) + 2 + numDigits ℓ (xs[i]'hi) ≤ f₀)
    (hdisjArr : arr₀ + xs.length ≤ f₀)
    (hfit : Fits w (f₀ + 2 + numDigits ℓ xs.sum))
    {t : Data 16} (ht : OuterInv arr₀ ℓ f₀ xs m₀ t) (hlt : t.regs outerIdx < xs.length) :
    ∃ y T, ExecWithin w outerBody t y T ∧ OuterInv arr₀ ℓ f₀ xs m₀ y ∧
      T + 2 + outerPot ℓ xs y ≤ outerPot ℓ xs t := by
  obtain ⟨hu, hdisjU⟩ := harr (t.regs outerIdx) hlt
  obtain ⟨s, hs, hsm, hsf, hso, hsa, hscp, hscl⟩ :=
    exec_outerBody_pre ht hlt hu hdisjU hdisjArr hfit
  by_cases hpos : 0 < numDigits ℓ (xs[t.regs outerIdx]'hlt)
  · obtain ⟨z, y, T, hbr, hinc, hy_inv, hpot⟩ :=
      outerBody_branch_pos hℓ hf_pow hdisjArr hfit ht hlt hu hdisjU hsm hsf hso hsa hscp hscl hpos
    exact ⟨y, 5 + T + 1, outerBody_combine hs hbr hinc le_rfl, hy_inv, hpot⟩
  · obtain ⟨z, y, hbr, hinc, hy_inv, hpot⟩ :=
      outerBody_branch_zero hfit hdisjArr ht hlt hsm hsf hso hsa hscl hpos
    exact ⟨y, 9, outerBody_combine hs hbr hinc (by omega), hy_inv, hpot⟩

/-- Initial `OuterInv` after the preamble of `SumNums.program`. -/
private theorem outerInv_init {xs : List ℕ} (x : Data 16)
    (hlen : x.regs len = xs.length) (hzero : ZeroAbove x.mem (x.regs fr)) :
    OuterInv (x.regs arrBase) (x.regs ell) (x.regs fr) xs x.mem
      (((((((((x.set outAddr (x.regs fr)).set zero 0).set one 1).set base
        (2 ^ x.regs ell)).write (x.regs fr) 0).set accLen 0).set outerIdx 0).set fr
        (x.regs fr + 1)).set fr (x.regs fr + 1 + 1)) := by
  refine ⟨⟨by wram_simp, by wram_simp [hlen], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp⟩, by wram_simp; exact Nat.zero_le _,
    by wram_simp [List.take_zero, List.sum_nil, numDigits_zero], ?_⟩
  wram_simp [List.take_zero, List.sum_nil]
  refine ⟨Function.update_self _ _ _,
    fun _ hi => by simp only [Nat.digits_zero, List.length_nil] at hi; omega,
    fun p hp => by
      simp only [numDigits_zero, Nat.add_zero] at hp
      rw [Function.update_of_ne (by omega)]
      exact hzero p (by omega), ?_⟩
  rw [numDigits_zero, Nat.add_zero]
  exact (MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update (by omega) (by omega)

/-- `SumNums.program` sums `xs.length` held nonnegative base-`2 ^ ℓ` numbers at the frontier in
amortized linear time `32 * xs.length + 25 * (xs.map (numDigits ℓ)).sum + 15`. -/
theorem exec {w : ℕ} {xs : List ℕ} (x : Data 16)
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hlen : x.regs len = xs.length)
    (harr : ∀ i (hi : i < xs.length),
      HoldsNum x.mem (x.mem (x.regs arrBase + i)) (x.regs ell) (xs[i]'hi) ∧
        x.mem (x.regs arrBase + i) + 2 + numDigits (x.regs ell) (xs[i]'hi) ≤ x.regs fr)
    (hdisjArr : x.regs arrBase + xs.length ≤ x.regs fr)
    (hzero : ZeroAbove x.mem (x.regs fr))
    (hfit : Fits w (x.regs fr + 2 + numDigits (x.regs ell) xs.sum)) :
    ∃ y, ExecWithin w program x y
        (32 * xs.length + 25 * (xs.map (numDigits (x.regs ell))).sum + 15) ∧
      Spec x y xs := by
  have hshl : 1 <<< x.regs ell = 2 ^ x.regs ell := by rw [Nat.shiftLeft_eq, one_mul]
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
  have hff2 : Fits w (x.regs fr + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold program
  wram_exec [hshl, hf_pow, hf1, hff1, hff2]
  refine WP.of_spec (ExecWithin.loop_potential (w := w) (cond := .lt outerIdx len)
    (body := outerBody) (OuterInv (x.regs arrBase) (x.regs ell) (x.regs fr) xs x.mem)
    (outerPot (x.regs ell) xs) (fun t ht hc =>
      outerBody_step hℓ hf_pow harr hdisjArr hfit ht
        (by simpa only [Cond.holds_lt, ht.fixed.len_eq] using hc))
    (outerInv_init x hlen hzero)) fun z ⟨hPz, hstop⟩ => ?_
  have hidx_end : z.regs outerIdx = xs.length := by
    have hle := hPz.idx_le
    simp only [Cond.holds_lt, hPz.fixed.len_eq, not_lt] at hstop; omega
  have hacc_end : AccState (x.regs ell) (x.regs fr) x.mem z.mem xs.sum := by
    have := hPz.acc_state; rwa [hidx_end, List.take_length] at this
  have halen_end : z.regs accLen = numDigits (x.regs ell) xs.sum := by
    have := hPz.accLen_eq; rwa [hidx_end, List.take_length] at this
  wram_exec [hPz.fixed.out_eq, hPz.fixed.one_eq, hPz.fixed.fr_eq, halen_end, hff1]
  have hpot0 : outerPot (x.regs ell) xs
      (((((((((x.set outAddr (x.regs fr)).set zero 0).set one 1).set base
          (2 ^ x.regs ell)).write (x.regs fr) 0).set accLen 0).set outerIdx 0).set fr
          (x.regs fr + 1)).set fr (x.regs fr + 1 + 1)) =
      32 * xs.length + 25 * (xs.map (numDigits (x.regs ell))).sum := by
    simp only [outerPot]
    wram_simp [List.drop_zero, List.take_zero, List.sum_nil, digitSum_zero, Nat.zero_div]
  refine ⟨by omega, ⟨?_, by wram_simp [hPz.fixed.out_eq], by wram_simp [hPz.fixed.arr_eq],
    by wram_simp [hPz.fixed.len_eq, hlen], by wram_simp [hPz.fixed.ell_eq],
    by wram_simp [hPz.fixed.fr_eq, halen_end], ?_⟩⟩
  · rw [holdsNum_iff]
    refine ⟨by wram_simp; exact hacc_end.sign_eq, by wram_simp, fun i hi => ?_⟩
    simp only [Data.set, Data.write]
    rw [Function.update_of_ne (show x.regs fr + 2 + i ≠ x.regs fr + 1 by omega)]
    exact hacc_end.dig_eq i hi
  · wram_simp; exact hacc_end.frame.update (by omega) (by omega)

end SumNums

end Papers.arxiv_2608_30945.RAM.Lib
