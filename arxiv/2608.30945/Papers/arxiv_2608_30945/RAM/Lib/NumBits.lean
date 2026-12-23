/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.WordRAM.NatLog
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Bit-length, scanning, and prefix-sum routines on the word RAM

This file provides structured word-RAM routines (`Cslib.WordRAM.Code .standard`) with `ExecWithin`
specifications for:

* `IntBitsCode`: compute `numBits z.natAbs` and `MinCostFlow.intBits z` of a held base-`2 ^ ℓ`
  integer without modifying memory;
* `ScanNumAddrs`: scan a contiguous list of `count` held integers in `O(count + 1)` time, storing
  each integer's starting address into an output array;
* `PrefixSum`: compute prefix sums of a word array in `O(len + 1)` time.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM

/-! ## Binary logarithm of the most significant digit -/

/-- The binary logarithm of the most significant base-`2 ^ ℓ` digit of `n` (`0` for `n = 0`). -/
@[expose] def topDigitLog (ℓ n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else Nat.log 2 ((Nat.digits (2 ^ ℓ) n)[numDigits ℓ n - 1]'(by
    have hpos : 0 < numDigits ℓ n := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp h)
    dsimp only [numDigits] at hpos ⊢
    omega))

theorem topDigitLog_zero (ℓ : ℕ) : topDigitLog ℓ 0 = 0 := by
  simp only [topDigitLog, ↓reduceDIte]

theorem topDigitLog_le_log {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) : topDigitLog ℓ n ≤ Nat.log 2 n := by
  by_cases hn : n = 0
  · subst hn; simp only [topDigitLog_zero, Nat.zero_le]
  · simp only [topDigitLog, hn, ↓reduceDIte]
    rw [log_two_eq_of_digits hℓ hn]
    exact Nat.le_add_left _ _

theorem topDigitLog_lt_ell {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) : topDigitLog ℓ n < ℓ := by
  by_cases hn : n = 0
  · subst hn; rw [topDigitLog_zero]; omega
  · simp only [topDigitLog, hn, ↓reduceDIte]
    have hpos : 0 < numDigits ℓ n := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hn)
    have hlt : (Nat.digits (2 ^ ℓ) n)[numDigits ℓ n - 1]'(by
      dsimp only [numDigits] at hpos ⊢; omega) < 2 ^ ℓ :=
      Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem _)
    have hne := digits_last_ne_zero (ℓ := ℓ) hn
    exact Nat.log_lt_of_lt_pow hne hlt

/-! ## Compute `numBits` and `intBits` of a held integer -/

namespace IntBitsCode

/-- Address of the held integer (preserved). -/
abbrev addr : Fin 11 := 0
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 11 := 1
/-- Output register: `numBits z.natAbs`. -/
abbrev bits : Fin 11 := 2
/-- Output register: `MinCostFlow.intBits z = numBits z.natAbs + 1`. -/
abbrev ibits : Fin 11 := 3
/-- Constant `0`. -/
abbrev zero : Fin 11 := 4
/-- Constant `1`. -/
abbrev one : Fin 11 := 5
/-- Scratch pointer. -/
abbrev p : Fin 11 := 6
/-- Digit count / `d - 1`. -/
abbrev d : Fin 11 := 7
/-- Scratch argument register for `NatLog`. -/
abbrev top : Fin 11 := 8
/-- Scratch result register for `NatLog`. -/
abbrev logRes : Fin 11 := 9
/-- Scratch constant `2` register for `NatLog`. -/
abbrev two : Fin 11 := 10

/-- Register bank placing `NatLog.program` on `(top, logRes, one, two)`. -/
@[expose] def logBank : Fin 4 → Fin 11
  | ⟨0, _⟩ => top
  | ⟨1, _⟩ => logRes
  | ⟨2, _⟩ => one
  | ⟨3, _⟩ => two

theorem logBank_injective : logBank.Injective := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp only [logBank] at h <;> first | rfl | contradiction

/-- Compute `numBits z.natAbs` in `bits` and `MinCostFlow.intBits z` in `ibits`. -/
@[expose] def program : Code .standard 11 := ram[
  zero ← #0;
  one ← #1;
  p ← addr + one;
  d ← *p;
  if zero < d then [
    d ← d - one;
    p ← p + one;
    p ← p + d;
    top ← *p;
    ⟪NatLog.program.rename logBank⟫;
    bits ← d * ell;
    bits ← bits + logRes;
    bits ← bits + one
  ] else [
    bits ← #1
  ];
  ibits ← bits + one ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `IntBitsCode.program`. -/
structure Spec (x y : Data 11) (z : ℤ) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `bits` holds `numBits z.natAbs`. -/
  bits_eq : y.regs bits = numBits z.natAbs
  /-- `ibits` holds `MinCostFlow.intBits z`. -/
  ibits_eq : y.regs ibits = MinCostFlow.intBits z
  /-- `addr` is preserved. -/
  addr_eq : y.regs addr = x.regs addr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell

/-- Helper: nonzero tail of `IntBitsCode.program` after loading the top digit into `top`. -/
private theorem intBits_nonzero_tail {w : ℕ} {z : ℤ} {x s : Data 11}
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hfit_bits : Fits w (MinCostFlow.intBits z))
    (hpos : 0 < intDigits (x.regs ell) z)
    (hsm : s.mem = x.mem) (hsa : s.regs addr = x.regs addr) (hse : s.regs ell = x.regs ell)
    (hsd : s.regs d = intDigits (x.regs ell) z - 1)
    (hstop : s.regs top = (Nat.digits (2 ^ x.regs ell) z.natAbs)[intDigits (x.regs ell) z - 1]'(by
      simp only [intDigits] at hpos ⊢; omega))
    (Q : Data 11 → ℕ → Prop)
    (hQ : ∀ y T, T ≤ 4 * topDigitLog (x.regs ell) z.natAbs + 11 → Spec x y z → Q y T) :
    WP w (Code.rename logBank NatLog.program) s fun z₁ T₁ =>
      WP w (ram[bits ← d * ell; bits ← bits + logRes; bits ← bits + one] : Code .standard 11) z₁
        fun z₂ T₂ =>
          WP w (ram[ibits ← bits + one] : Code .standard 11) z₂
            fun z₃ T₃ => Q z₃ (T₃ + (T₂ + T₁)) := by
  have hz_ne : z ≠ 0 := fun h0 => by subst h0; rw [intDigits_zero] at hpos; omega
  have hz_abs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz_ne
  have hlt_d : intDigits (x.regs ell) z - 1 < (Nat.digits (2 ^ x.regs ell) z.natAbs).length := by
    simp only [intDigits] at hpos ⊢; omega
  have htop_lt : (Nat.digits (2 ^ x.regs ell) z.natAbs)[intDigits (x.regs ell) z - 1]'hlt_d <
      2 ^ x.regs ell := Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem _)
  have hlog_eq : Nat.log 2
      ((Nat.digits (2 ^ x.regs ell) z.natAbs)[intDigits (x.regs ell) z - 1]'hlt_d) =
      topDigitLog (x.regs ell) z.natAbs := by
    simp only [topDigitLog, hz_abs, ↓reduceDIte, intDigits, numDigits]
  have hnb : (intDigits (x.regs ell) z - 1) * x.regs ell +
      topDigitLog (x.regs ell) z.natAbs + 1 = numBits z.natAbs := by
    rw [numBits_eq_of_digits hℓ hz_abs]
    simp only [topDigitLog, hz_abs, ↓reduceDIte, intDigits, numDigits]
  have hib : numBits z.natAbs + 1 = MinCostFlow.intBits z := (intBits_eq_numBits_succ z).symm
  have hf_bits2 : Fits w 2 := hfit_bits.of_le (by simp only [MinCostFlow.intBits]; omega)
  have hf_top : Fits w ((s.comap logBank).regs NatLog.arg) := by
    dsimp only [Data.comap, Function.comp_apply, logBank, NatLog.arg]
    rw [hstop]; exact hf_pow.of_le htop_lt.le
  have hf_log1 : Fits w (Nat.log 2 ((s.comap logBank).regs NatLog.arg) + 1) := by
    dsimp only [Data.comap, Function.comp_apply, logBank, NatLog.arg]
    rw [hstop, hlog_eq]; exact hfit_bits.of_le (by omega)
  have hnat := ExecWithin.rename_post logBank_injective
    (NatLog.exec (w := w) (s.comap logBank) hf_bits2 hf_top hf_log1)
  refine WP.of_spec hnat fun u ⟨⟨ul, um, u1, _⟩, uframe⟩ => ?_
  have hua : u.regs addr = x.regs addr :=
    (uframe addr fun j => by fin_cases j <;> decide).trans hsa
  have hue : u.regs ell = x.regs ell := (uframe ell fun j => by fin_cases j <;> decide).trans hse
  have hud : u.regs d = intDigits (x.regs ell) z - 1 :=
    (uframe d fun j => by fin_cases j <;> decide).trans hsd
  have hul : u.regs logRes = topDigitLog (x.regs ell) z.natAbs := by
    simpa only [Data.comap, Function.comp_apply, logBank, NatLog.result, NatLog.arg,
      hstop, hlog_eq] using ul
  have hu1 : u.regs one = 1 := by
    simpa only [Data.comap, Function.comp_apply, logBank, NatLog.one] using u1
  have hum : u.mem = x.mem := um.trans hsm
  have htime_log : Nat.log 2 ((s.comap logBank).regs NatLog.arg) =
      topDigitLog (x.regs ell) z.natAbs := by
    dsimp only [Data.comap, Function.comp_apply, logBank, NatLog.arg]; rw [hstop, hlog_eq]
  have hf_mul : Fits w ((intDigits (x.regs ell) z - 1) * x.regs ell) := hfit_bits.of_le (by omega)
  have hf_add : Fits w ((intDigits (x.regs ell) z - 1) * x.regs ell +
      topDigitLog (x.regs ell) z.natAbs) := hfit_bits.of_le (by omega)
  have hf_nb : Fits w ((intDigits (x.regs ell) z - 1) * x.regs ell +
      topDigitLog (x.regs ell) z.natAbs + 1) := hfit_bits.of_le (by omega)
  have hf_ib : Fits w ((intDigits (x.regs ell) z - 1) * x.regs ell +
      topDigitLog (x.regs ell) z.natAbs + 1 + 1) := hfit_bits.of_le (by omega)
  wram_exec [hud, hue, hul, hu1, hf_mul, hf_add, hf_nb, hf_ib]
  exact hQ _ _ (by omega) ⟨hum, by wram_simp [hnb], by wram_simp [hnb, hib],
    by wram_simp [hua], by wram_simp [hue]⟩

/-- `IntBitsCode.program` computes `numBits z.natAbs` and `MinCostFlow.intBits z` in
`4 * topDigitLog (x.regs ell) z.natAbs + 20` instructions without touching memory. -/
theorem exec {w : ℕ} {z : ℤ} (x : Data 11)
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hz : HoldsInt x.mem (x.regs addr) (x.regs ell) z)
    (hfit_addr : Fits w (x.regs addr + 2 + intDigits (x.regs ell) z))
    (hfit_bits : Fits w (MinCostFlow.intBits z)) :
    ∃ y, ExecWithin w program x y (4 * topDigitLog (x.regs ell) z.natAbs + 20) ∧ Spec x y z := by
  have hlen := hz.len
  have hf_bits2 : Fits w 2 := hfit_bits.of_le (by simp only [MinCostFlow.intBits]; omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hlen, hf_bits2]
  · have hpos : 0 < intDigits (x.regs ell) z := by simpa only [hlen] using hc
    have hlt_d : intDigits (x.regs ell) z - 1 < intDigits (x.regs ell) z := by omega
    have htop : x.mem (x.regs addr + 1 + 1 + (intDigits (x.regs ell) z - 1)) =
        (Nat.digits (2 ^ x.regs ell) z.natAbs)[intDigits (x.regs ell) z - 1]'hlt_d := by
      rw [show x.regs addr + 1 + 1 = x.regs addr + 2 by omega]
      exact hz.digit (intDigits (x.regs ell) z - 1) hlt_d
    refine WP.name fun s hs => ?_
    refine (intBits_nonzero_tail (s := s) hℓ hf_pow hfit_bits hpos
      (by rw [hs]; rfl) (by rw [hs]; wram_simp) (by rw [hs]; wram_simp) (by rw [hs]; wram_simp)
      (by rw [hs]; wram_simp [htop]; rfl)
      (fun y T => T + 9 ≤ 4 * topDigitLog (x.regs ell) z.natAbs + 20 ∧ Spec x y z)
      (fun _ _ hT hsp => ⟨by omega, hsp⟩)).mono fun z₁ T₁ h₁ =>
        h₁.mono fun z₂ T₂ h₂ => h₂.mono fun z₃ T₃ ⟨hT, hsp⟩ => ⟨by omega, hsp⟩
  · have hd0 : intDigits (x.regs ell) z = 0 := by omega
    have hz0 : z = 0 := intDigits_eq_zero_iff.mp hd0
    subst hz0
    exact ⟨rfl, by wram_simp [numBits, Int.natAbs_zero, Nat.log_zero_right],
      by wram_simp [MinCostFlow.intBits, Int.natAbs_zero, Nat.log_zero_right],
      by wram_simp, by wram_simp⟩

end IntBitsCode

/-! ## Scan addresses of contiguous held integers (`O(count + 1)`) -/

namespace ScanNumAddrs

/-- Running pointer into the contiguous encoded integers (advanced to the end). -/
abbrev ptr : Fin 8 := 0
/-- Number of integers to scan (preserved). -/
abbrev count : Fin 8 := 1
/-- Destination array base for the starting addresses (preserved). -/
abbrev dst : Fin 8 := 2
/-- Loop index. -/
abbrev idx : Fin 8 := 3
/-- Constant `1`. -/
abbrev one : Fin 8 := 4
/-- Scratch pointer. -/
abbrev p : Fin 8 := 5
/-- Scratch digit count. -/
abbrev len : Fin 8 := 6
/-- Scratch destination cell address. -/
abbrev q : Fin 8 := 7

/-- One iteration: store `ptr` at `dst + idx`, then skip the held integer at `ptr`. -/
@[expose] def body : Code .standard 8 := ram[
  q ← dst + idx;
  *q ← ptr;
  p ← ptr + one;
  len ← *p;
  ptr ← p + one;
  ptr ← ptr + len;
  idx ← idx + one ]

/-- Scan `count` contiguous held integers starting at `ptr`, writing their addresses to `dst`. -/
@[expose] def program : Code .standard 8 := ram[
  idx ← #0;
  one ← #1;
  while idx < count do [ ⟪body⟫ ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Starting offset of the `i`-th integer inside `zs.flatMap (MinCostFlow.encodeInt ℓ)`. -/
@[expose] def offset (ℓ : ℕ) (zs : List ℤ) (i : ℕ) : ℕ :=
  ((zs.take i).flatMap (MinCostFlow.encodeInt ℓ)).length

theorem offset_zero (ℓ : ℕ) (zs : List ℤ) : offset ℓ zs 0 = 0 := by
  simp only [offset, List.take_zero, List.flatMap_nil, List.length_nil]

theorem offset_length (ℓ : ℕ) (zs : List ℤ) :
    offset ℓ zs zs.length = (zs.flatMap (MinCostFlow.encodeInt ℓ)).length := by
  simp only [offset, List.take_length]

theorem offset_succ {ℓ : ℕ} {zs : List ℤ} {i : ℕ} (hi : i < zs.length) :
    offset ℓ zs (i + 1) = offset ℓ zs i + 2 + intDigits ℓ (zs[i]'hi) := by
  simp only [offset, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    encodeInt_length]
  omega

theorem offset_le_total (ℓ : ℕ) (zs : List ℤ) (i : ℕ) :
    offset ℓ zs i ≤ (zs.flatMap (MinCostFlow.encodeInt ℓ)).length := by
  have h := congrArg (fun l => (l.flatMap (MinCostFlow.encodeInt ℓ)).length)
    (List.take_append_drop i zs)
  simp only [List.flatMap_append, List.length_append] at h
  dsimp only [offset]
  omega

/-- Each element of a contiguous `flatMap encodeInt` block is held at its offset. -/
theorem holdsInt_at_offset {mem : ℕ → ℕ} {base ℓ : ℕ} {zs : List ℤ}
    (h : Block.HoldsList base (zs.flatMap (MinCostFlow.encodeInt ℓ)) mem)
    (i : ℕ) (hi : i < zs.length) :
    HoldsInt mem (base + offset ℓ zs i) ℓ (zs[i]'hi) := by
  have hsplit : zs = zs.take i ++ zs[i]'hi :: zs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, Block.holdsList_append_iff,
    Block.holdsList_append_iff] at h
  obtain ⟨_, hmid, _⟩ := h
  exact hmid

/-- Postcondition of `ScanNumAddrs.program`. -/
structure Spec (x y : Data 8) (ℓ : ℕ) (zs : List ℤ) : Prop where
  /-- `ptr` ends immediately after the contiguous block of encoded integers. -/
  ptr_eq : y.regs ptr = x.regs ptr + (zs.flatMap (MinCostFlow.encodeInt ℓ)).length
  /-- `count` is preserved. -/
  count_eq : y.regs count = x.regs count
  /-- `dst` is preserved. -/
  dst_eq : y.regs dst = x.regs dst
  /-- Entry `i` of the output array holds the starting address of `zs[i]`. -/
  addr_eq : ∀ i, i < zs.length → y.mem (x.regs dst + i) = x.regs ptr + offset ℓ zs i
  /-- Every stored address holds the corresponding integer in `y.mem`. -/
  holds : ∀ i (hi : i < zs.length), HoldsInt y.mem (y.mem (x.regs dst + i)) ℓ (zs[i]'hi)
  /-- Memory outside `[dst, dst + zs.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs dst) (x.regs dst + zs.length)

private structure LoopInv (ℓ base dst₀ : ℕ) (zs : List ℤ) (m₀ : ℕ → ℕ)
    (j : ℕ) (t : Data 8) : Prop where
  ptr_eq : t.regs ptr = base + offset ℓ zs j
  count_eq : t.regs count = zs.length
  dst_eq : t.regs dst = dst₀
  one_eq : t.regs one = 1
  addr_eq : ∀ i, i < j → t.mem (dst₀ + i) = base + offset ℓ zs i
  frame : MemUnchangedOutside m₀ t.mem dst₀ (dst₀ + j)

/-- `ScanNumAddrs.program` scans `zs.length` contiguous held integers in
`9 * zs.length + 4` instructions. -/
theorem exec {w ℓ : ℕ} {zs : List ℤ} (x : Data 8)
    (hblock : Block.HoldsList (x.regs ptr) (zs.flatMap (MinCostFlow.encodeInt ℓ)) x.mem)
    (hcnt : x.regs count = zs.length)
    (hdisj : x.regs ptr + (zs.flatMap (MinCostFlow.encodeInt ℓ)).length ≤ x.regs dst)
    (hfit_dst : Fits w (x.regs dst + zs.length))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w program x y (9 * zs.length + 4) ∧ Spec x y ℓ zs := by
  set base := x.regs ptr
  set dst₀ := x.regs dst
  set totalLen := (zs.flatMap (MinCostFlow.encodeInt ℓ)).length
  have hfit_end : Fits w (base + totalLen) := hfit_dst.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hfit1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := zs.length) (T := 7)
    (index := idx) (limit := count) (body := body) (LoopInv ℓ base dst₀ zs x.mem)
    (fun _ ht => ht.count_eq) (fun t ht hlt => by
      have hi_holds : HoldsInt x.mem (base + offset ℓ zs (t.regs idx)) ℓ (zs[t.regs idx]'hlt) :=
        holdsInt_at_offset hblock (t.regs idx) hlt
      have hsucc := offset_succ (ℓ := ℓ) hlt
      have hle_tot := offset_le_total ℓ zs (t.regs idx + 1)
      have hlen_t : t.mem (base + offset ℓ zs (t.regs idx) + 1) =
          intDigits ℓ (zs[t.regs idx]'hlt) := by
        rw [ht.frame.eq_of_lt (by omega)]
        exact hi_holds.len
      have hf_q : Fits w (dst₀ + t.regs idx) := hfit_dst.of_le (by omega)
      have hf_p1 : Fits w (base + offset ℓ zs (t.regs idx) + 1) := hfit_end.of_le (by omega)
      have hf_p2 : Fits w (base + offset ℓ zs (t.regs idx) + 1 + 1) := hfit_end.of_le (by omega)
      have hf_next : Fits w (base + offset ℓ zs (t.regs idx) + 1 + 1 +
          intDigits ℓ (zs[t.regs idx]'hlt)) := hfit_end.of_le (by omega)
      have hf_i1 : Fits w (t.regs idx + 1) := hfit_dst.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold body
      wram_exec [ht.dst_eq, ht.ptr_eq, ht.one_eq, hf_q, hf_p1, hf_p2, hf_next, hf_i1, hlen_t]
      refine ⟨⟨by wram_simp [hsucc]; omega, by wram_simp [ht.count_eq], by wram_simp [ht.dst_eq],
        by wram_simp [ht.one_eq], ?_, ?_⟩, by wram_simp⟩
      · intro i hi
        simp only [Data.set, Data.write]
        by_cases hic : i = t.regs idx
        · subst hic; rw [Function.update_self]
        · rw [Function.update_of_ne (show dst₀ + i ≠ dst₀ + t.regs idx by omega)]
          exact ht.addr_eq i (by omega)
      · wram_simp
        exact (ht.frame.mono le_rfl (by omega)).update (by omega) (by omega))
    (by wram_simp; exact Nat.zero_le _) ?_) fun y ⟨hPy, _⟩ => ?_
  · refine ⟨by wram_simp [offset_zero]; rfl, by wram_simp [hcnt], by wram_simp; rfl,
      by wram_simp, fun _ hi => by wram_simp at hi, by wram_simp; exact .refl _ _ _⟩
  · refine ⟨by wram_simp; omega, ⟨?_, ?_, ?_, hPy.addr_eq, ?_, hPy.frame⟩⟩
    · rw [hPy.ptr_eq, offset_length]
    · rw [hPy.count_eq, hcnt]
    · exact hPy.dst_eq
    · intro i hi
      rw [hPy.addr_eq i hi]
      have hsucc := offset_succ (ℓ := ℓ) hi
      have hle_tot := offset_le_total ℓ zs (i + 1)
      exact (holdsInt_at_offset hblock i hi).of_memUnchangedOutside_left hPy.frame (by omega)

end ScanNumAddrs

/-! ## Prefix sums of a word array (`O(len + 1)`) -/

namespace PrefixSum

/-- Source array base (preserved). -/
abbrev src : Fin 8 := 0
/-- Length of the source array (preserved). -/
abbrev len : Fin 8 := 1
/-- Destination array base of length `len + 1` (preserved). -/
abbrev dst : Fin 8 := 2
/-- Output register: total sum `xs.sum`. -/
abbrev total : Fin 8 := 3
/-- Loop index. -/
abbrev idx : Fin 8 := 4
/-- Constant `1`. -/
abbrev one : Fin 8 := 5
/-- Scratch address register. -/
abbrev p : Fin 8 := 6
/-- Scratch value register. -/
abbrev v : Fin 8 := 7

/-- One prefix-sum step. -/
@[expose] def body : Code .standard 8 := ram[
  p ← src + idx;
  v ← *p;
  total ← total + v;
  idx ← idx + one;
  p ← dst + idx;
  *p ← total ]

/-- Write the `len + 1` prefix sums of `[mem src, …, mem (src + len - 1)]` at `dst`. -/
@[expose] def program : Code .standard 8 := ram[
  total ← #0;
  idx ← #0;
  one ← #1;
  *dst ← total;
  while idx < len do [ ⟪body⟫ ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `PrefixSum.program`. -/
structure Spec (x y : Data 8) (xs : List ℕ) : Prop where
  /-- `total` holds `xs.sum`. -/
  total_eq : y.regs total = xs.sum
  /-- `src` is preserved. -/
  src_eq : y.regs src = x.regs src
  /-- `len` is preserved. -/
  len_eq : y.regs len = x.regs len
  /-- `dst` is preserved. -/
  dst_eq : y.regs dst = x.regs dst
  /-- Cell `dst + i` holds `(xs.take i).sum` for `0 ≤ i ≤ xs.length`. -/
  prefix_eq : ∀ i, i ≤ xs.length → y.mem (x.regs dst + i) = (xs.take i).sum
  /-- Memory outside `[dst, dst + xs.length + 1)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs dst) (x.regs dst + xs.length + 1)

private structure LoopInv (src₀ dst₀ : ℕ) (xs : List ℕ) (m₀ : ℕ → ℕ)
    (j : ℕ) (t : Data 8) : Prop where
  src_eq : t.regs src = src₀
  len_eq : t.regs len = xs.length
  dst_eq : t.regs dst = dst₀
  one_eq : t.regs one = 1
  total_eq : t.regs total = (xs.take j).sum
  prefix_eq : ∀ i, i ≤ j → t.mem (dst₀ + i) = (xs.take i).sum
  frame : MemUnchangedOutside m₀ t.mem dst₀ (dst₀ + j + 1)

/-- `PrefixSum.program` computes prefix sums in `8 * xs.length + 6` instructions. -/
theorem exec {w : ℕ} {xs : List ℕ} (x : Data 8)
    (hsrc : Block.HoldsList (x.regs src) xs x.mem)
    (hlen : x.regs len = xs.length)
    (hdisj : x.regs src + xs.length ≤ x.regs dst)
    (hfit_dst : Fits w (x.regs dst + xs.length + 1))
    (hfit_sum : Fits w xs.sum) :
    ∃ y, ExecWithin w program x y (8 * xs.length + 6) ∧ Spec x y xs := by
  set src₀ := x.regs src
  set dst₀ := x.regs dst
  have hf1 : Fits w 1 := hfit_dst.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := xs.length) (T := 6)
    (index := idx) (limit := len) (body := body) (LoopInv src₀ dst₀ xs x.mem)
    (fun _ ht => ht.len_eq) (fun t ht hlt => by
      have hread : t.mem (src₀ + t.regs idx) = xs[t.regs idx]'hlt := by
        rw [ht.frame.eq_of_lt (by omega)]
        exact hsrc.get (t.regs idx) hlt
      have htake : (xs.take (t.regs idx + 1)).sum =
          (xs.take (t.regs idx)).sum + xs[t.regs idx]'hlt := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append,
          List.sum_singleton]
      have hsum_le : (xs.take (t.regs idx + 1)).sum ≤ xs.sum :=
        List.Sublist.sum_le_sum (List.take_sublist _ xs) (fun _ _ => Nat.zero_le _)
      have hf_p : Fits w (src₀ + t.regs idx) := hfit_dst.of_le (by omega)
      have hf_tot : Fits w ((xs.take (t.regs idx)).sum + xs[t.regs idx]'hlt) :=
        hfit_sum.of_le (htake ▸ hsum_le)
      have hf_i1 : Fits w (t.regs idx + 1) := hfit_dst.of_le (by omega)
      have hf_d1 : Fits w (dst₀ + (t.regs idx + 1)) := hfit_dst.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold body
      wram_exec [ht.src_eq, ht.total_eq, ht.one_eq, ht.dst_eq, hread, hf_p, hf_tot, hf_i1, hf_d1]
      refine ⟨⟨by wram_simp [ht.src_eq], by wram_simp [ht.len_eq], by wram_simp [ht.dst_eq],
        by wram_simp [ht.one_eq], by wram_simp [htake], ?_, ?_⟩, by wram_simp⟩
      · intro i hi
        simp only [Data.set, Data.write]
        by_cases hic : i = t.regs idx + 1
        · subst hic; rw [Function.update_self, htake]
        · rw [Function.update_of_ne (show dst₀ + i ≠ dst₀ + (t.regs idx + 1) by omega)]
          exact ht.prefix_eq i (by omega)
      · wram_simp
        exact (ht.frame.mono le_rfl (by omega)).update (by omega) (by omega))
    (by wram_simp; exact Nat.zero_le _) ?_) fun y ⟨hPy, _⟩ => ?_
  · refine ⟨by wram_simp; rfl, by wram_simp [hlen], by wram_simp; rfl, by wram_simp,
      by wram_simp [List.take_zero, List.sum_nil], fun i hi => ?_, ?_⟩
    · have hi0 : i = 0 := by wram_simp at hi; omega
      subst hi0; wram_simp [List.take_zero, List.sum_nil]
    · wram_simp
      exact (MemUnchangedOutside.refl x.mem dst₀ (dst₀ + 1)).update (by omega) (by omega)
  · refine ⟨by wram_simp; omega, ⟨?_, hPy.src_eq, ?_, hPy.dst_eq, hPy.prefix_eq, hPy.frame⟩⟩
    · rw [hPy.total_eq, List.take_length]
    · rw [hPy.len_eq, hlen]

end PrefixSum

end Papers.arxiv_2608_30945.RAM.Lib
