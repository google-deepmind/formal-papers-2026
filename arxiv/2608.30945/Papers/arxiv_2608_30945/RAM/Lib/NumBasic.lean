/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Basic word-RAM routines for multiword numbers

This file provides structured word-RAM routines (`Cslib.WordRAM.Code .standard`) with `ExecWithin`
specifications for:

* `SkipNum`: advance past a held integer in `O(1)` time;
* `WriteZero`: write `0` (`[0, 0]`) at the frontier in `O(1)` time;
* `WriteWordNum`: write a word-sized natural number in base `2 ^ ℓ` at the frontier;
* `NegateNum`: write `-(x : ℤ)` at the frontier from a held nonnegative number `x`;
* `ReadWord`: decode a held number known to fit a single word into a register;
* `CompareNum` and `MinAddr`: compare two held nonnegative numbers and select the address of the
  smaller one without touching memory.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

/-! ## Skip a held integer (`O(1)`) -/

namespace SkipNum

/-- Input address of the held integer (preserved). -/
abbrev addr : Fin 4 := 0
/-- Output address immediately after the held integer. -/
abbrev next : Fin 4 := 1
/-- Scratch register holding the digit count. -/
abbrev len : Fin 4 := 2
/-- Scratch register holding `1`. -/
abbrev one : Fin 4 := 3

/-- Advance past a held integer in 5 instructions without modifying memory. -/
@[expose] def program : Code .standard 4 := ram[
  one ← #1;
  next ← addr + one;
  len ← *next;
  next ← next + one;
  next ← next + len ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `SkipNum.program`. -/
structure Spec (x y : Data 4) (ℓ : ℕ) (z : ℤ) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `addr` is preserved. -/
  addr_eq : y.regs addr = x.regs addr
  /-- `next` points immediately after the held integer. -/
  next_eq : y.regs next = x.regs addr + 2 + intDigits ℓ z

/-- `SkipNum.program` advances past a held integer in 5 instructions. -/
theorem exec {w ℓ : ℕ} {z : ℤ} (x : Data 4)
    (hz : HoldsInt x.mem (x.regs addr) ℓ z)
    (hfit : Fits w (x.regs addr + 2 + intDigits ℓ z)) :
    ∃ y, ExecWithin w program x y 5 ∧ Spec x y ℓ z := by
  have hlen := hz.len
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hlen]
  exact ⟨rfl, by wram_simp, by wram_simp⟩

end SkipNum

/-! ## Write zero (`O(1)`) -/

namespace WriteZero

/-- Frontier address (advanced by 2). -/
abbrev fr : Fin 4 := 0
/-- Returned address where `0` is written (initial `fr`). -/
abbrev outAddr : Fin 4 := 1
/-- Scratch register holding `0`. -/
abbrev zero : Fin 4 := 2
/-- Scratch register holding `1`. -/
abbrev one : Fin 4 := 3

/-- Write `encodeNum ℓ 0 = [0, 0]` at the frontier in 7 instructions. -/
@[expose] def program : Code .standard 4 := ram[
  outAddr ← fr;
  zero ← #0;
  one ← #1;
  *fr ← zero;
  fr ← fr + one;
  *fr ← zero;
  fr ← fr + one ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `WriteZero.program`. -/
structure Spec (x y : Data 4) (ℓ : ℕ) : Prop where
  /-- The written address holds `0` in base `2 ^ ℓ`. -/
  holds : HoldsNum y.mem (x.regs fr) ℓ 0
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- Frontier advances by 2. -/
  fr_eq : y.regs fr = x.regs fr + 2
  /-- Memory outside `[fr, fr + 2)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + 2)

/-- `WriteZero.program` writes `0` at the frontier in 7 instructions. -/
theorem exec {w : ℕ} (ℓ : ℕ) (x : Data 4) (hfit : Fits w (x.regs fr + 2)) :
    ∃ y, ExecWithin w program x y 7 ∧ Spec x y ℓ := by
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec
  refine ⟨?_, by wram_simp, by wram_simp, fun a ha => by wram_simp⟩
  rw [holdsNum_iff]
  exact ⟨by wram_simp, by wram_simp [numDigits_zero],
    fun _ hi => by rw [numDigits_zero] at hi; omega⟩

end WriteZero

/-! ## Write a single-word natural number in base `2 ^ ℓ` -/

namespace WriteWordNum

/-- Input word-sized value (consumed). -/
abbrev val : Fin 9 := 0
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 9 := 1
/-- Frontier address (advanced by `2 + numDigits ℓ val`). -/
abbrev fr : Fin 9 := 2
/-- Returned address where the number is written (initial `fr`). -/
abbrev outAddr : Fin 9 := 3
/-- Constant `0`. -/
abbrev zero : Fin 9 := 4
/-- Constant `1`. -/
abbrev one : Fin 9 := 5
/-- Mask `2 ^ ℓ - 1`. -/
abbrev mask : Fin 9 := 6
/-- Digit counter. -/
abbrev cnt : Fin 9 := 7
/-- Scratch digit / address register. -/
abbrev tmp : Fin 9 := 8

/-- Loop body emitting one base-`2 ^ ℓ` digit of `val`. -/
@[expose] def body : Code .standard 9 := ram[
  tmp ← val &&& mask;
  *fr ← tmp;
  val ← val >>> ell;
  fr ← fr + one;
  cnt ← cnt + one ]

/-- Write `encodeNum ℓ val` at the frontier. -/
@[expose] def program : Code .standard 9 := ram[
  outAddr ← fr;
  zero ← #0;
  one ← #1;
  *fr ← zero;
  mask ← one <<< ell;
  mask ← mask - one;
  fr ← fr + one;
  fr ← fr + one;
  cnt ← #0;
  while zero < val do [ ⟪body⟫ ];
  tmp ← outAddr + one;
  *tmp ← cnt ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `WriteWordNum.program`. -/
structure Spec (x y : Data 9) : Prop where
  /-- The written address holds `x.regs val` in base `2 ^ (x.regs ell)`. -/
  holds : HoldsNum y.mem (x.regs fr) (x.regs ell) (x.regs val)
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- Frontier advances by `2 + numDigits (x.regs ell) (x.regs val)`. -/
  fr_eq : y.regs fr = x.regs fr + 2 + numDigits (x.regs ell) (x.regs val)
  /-- Memory outside `[fr, fr + 2 + numDigits ℓ val)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + 2 + numDigits (x.regs ell) (x.regs val))

private structure Inv (w ℓ v₀ f₀ : ℕ) (m₀ : ℕ → ℕ) (s : Data 9) : Prop where
  ell_eq : s.regs ell = ℓ
  out_eq : s.regs outAddr = f₀
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  mask_eq : s.regs mask = 2 ^ ℓ - 1
  fr_eq : s.regs fr = f₀ + 2 + s.regs cnt
  rem_eq : s.regs cnt + numDigits ℓ (s.regs val) = numDigits ℓ v₀
  dig_eq : ∀ i, i < s.regs cnt → (hi : i < (Nat.digits (2 ^ ℓ) v₀).length) →
    s.mem (f₀ + 2 + i) = (Nat.digits (2 ^ ℓ) v₀)[i]'hi
  tail_eq : (Nat.digits (2 ^ ℓ) v₀).drop (s.regs cnt) = Nat.digits (2 ^ ℓ) (s.regs val)
  sign_eq : s.mem f₀ = 0
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 + s.regs cnt)
  val_fit : Fits w (s.regs val)

private theorem writeWord_step {w ℓ v₀ f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hfit_fr : Fits w (f₀ + 2 + numDigits ℓ v₀))
    {s : Data 9} (hs : Inv w ℓ v₀ f₀ m₀ s) (hpos : 0 < s.regs val) :
    ∃ z, ExecWithin w body s z 5 ∧ Inv w ℓ v₀ f₀ m₀ z ∧
      numDigits ℓ (z.regs val) < numDigits ℓ (s.regs val) := by
  have hB : 1 < 2 ^ ℓ := one_lt_two_pow_of_pos hℓ
  have hdef : Nat.digits (2 ^ ℓ) (s.regs val) =
      s.regs val % 2 ^ ℓ :: Nat.digits (2 ^ ℓ) (s.regs val / 2 ^ ℓ) :=
    Nat.digits_def' hB hpos
  have hand : s.regs val &&& (2 ^ ℓ - 1) = s.regs val % 2 ^ ℓ :=
    Nat.and_two_pow_sub_one_eq_mod (s.regs val) ℓ
  have hshr : s.regs val >>> ℓ = s.regs val / 2 ^ ℓ := Nat.shiftRight_eq_div_pow _ _
  have hlen_step : numDigits ℓ (s.regs val) = numDigits ℓ (s.regs val / 2 ^ ℓ) + 1 := by
    simp only [numDigits, hdef, List.length_cons]
  have hrem := hs.rem_eq
  have hfit_dig : Fits w (s.regs val % 2 ^ ℓ) := hf_pow.of_le (Nat.mod_lt _ (Nat.two_pow_pos ℓ)).le
  have hfit_div : Fits w (s.regs val / 2 ^ ℓ) := hs.val_fit.of_le (Nat.div_le_self _ _)
  have hfit_fr1 : Fits w (f₀ + 2 + s.regs cnt + 1) := hfit_fr.of_le (by omega)
  have hfit_cnt1 : Fits w (s.regs cnt + 1) := hfit_fr.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold body
  wram_exec [hs.ell_eq, hs.one_eq, hs.mask_eq, hs.fr_eq, hand, hshr, hfit_dig, hfit_div,
    hfit_fr1, hfit_cnt1]
  refine ⟨⟨by wram_simp [hs.ell_eq], by wram_simp [hs.out_eq], by wram_simp [hs.zero_eq],
    by wram_simp [hs.one_eq], by wram_simp [hs.mask_eq], by wram_simp; omega,
    by wram_simp; omega, ?_, ?_, ?_, ?_, by wram_simp [hfit_div]⟩, by wram_simp; omega⟩
  · intro i hi hlti
    wram_simp at hi
    simp only [Data.set, Data.write]
    by_cases hcur : i = s.regs cnt
    · subst hcur
      rw [Function.update_self]
      have hget := congrArg (·[0]?) hs.tail_eq
      rw [hdef, List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at hget
      rw [List.getElem?_eq_getElem hlti] at hget
      exact (Option.some.inj hget).symm
    · rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 2 + s.regs cnt by omega)]
      exact hs.dig_eq i (by omega) hlti
  · wram_simp
    rw [← List.drop_drop, hs.tail_eq, hdef, List.drop_one, List.tail_cons]
  · wram_simp
    exact hs.sign_eq
  · wram_simp
    exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)

/-- `WriteWordNum.program` writes `encodeNum ℓ val` at the frontier in
`7 * numDigits ℓ val + 13` instructions. -/
theorem exec {w : ℕ} (x : Data 9)
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hval : Fits w (x.regs val))
    (hfit : Fits w (x.regs fr + 2 + numDigits (x.regs ell) (x.regs val))) :
    ∃ y, ExecWithin w program x y (7 * numDigits (x.regs ell) (x.regs val) + 13) ∧ Spec x y := by
  have hshl : 1 <<< x.regs ell = 2 ^ x.regs ell := by rw [Nat.shiftLeft_eq, one_mul]
  have hfit_mask : Fits w (2 ^ x.regs ell - 1) := hf_pow.of_le (Nat.sub_le _ _)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hshl, hf_pow, hfit_mask]
  refine WP.of_spec (ExecWithin.loop_invariant (w := w) (cond := .lt zero val) (body := body)
    (T := 5) (Inv w (x.regs ell) (x.regs val) (x.regs fr) x.mem)
    (fun s => numDigits (x.regs ell) (s.regs val)) (fun s hs hc =>
      writeWord_step hℓ hf_pow hfit hs (by simpa only [Cond.holds_lt, hs.zero_eq] using hc)) ?_)
    fun s ⟨hs, hstop⟩ => ?_
  · refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hshl], by wram_simp, by wram_simp,
      fun _ hi _ => by wram_simp at hi,
      by wram_simp [List.drop_zero], by wram_simp, ?_, by wram_simp [hval]⟩
    wram_simp
    exact (MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update (by omega) (by omega)
  · have hv0 : s.regs val = 0 := by
      simp only [Cond.holds_lt, hs.zero_eq, not_lt] at hstop; omega
    have hcnt : s.regs cnt = numDigits (x.regs ell) (x.regs val) := by
      have := hs.rem_eq; rw [hv0, numDigits_zero, add_zero] at this; exact this
    have hfit_f1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
    wram_exec [hs.out_eq, hs.one_eq, hfit_f1]
    refine ⟨?_, by wram_simp [hs.out_eq], by wram_simp [hs.ell_eq],
      by wram_simp [hs.fr_eq, hcnt], ?_⟩
    · rw [holdsNum_iff]
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · wram_simp; exact hs.sign_eq
      · wram_simp [hcnt]
      · wram_simp
        exact hs.dig_eq i (by omega) hi
    · wram_simp
      have hf := hs.frame
      rw [hcnt] at hf
      exact hf.update (by omega) (by omega)

end WriteWordNum

/-! ## Negate a held nonnegative number -/

namespace NegateNum

/-- Address of the input nonnegative number (preserved). -/
abbrev src : Fin 10 := 0
/-- Frontier address (advanced by `2 + numDigits ℓ x`). -/
abbrev fr : Fin 10 := 1
/-- Returned address where `-x` is written (initial `fr`). -/
abbrev outAddr : Fin 10 := 2
/-- Constant `0`. -/
abbrev zero : Fin 10 := 3
/-- Constant `1`. -/
abbrev one : Fin 10 := 4
/-- Digit count of the input number. -/
abbrev len : Fin 10 := 5
/-- Loop index. -/
abbrev idx : Fin 10 := 6
/-- Source digit base `src + 2`. -/
abbrev p : Fin 10 := 7
/-- Scratch address register. -/
abbrev q : Fin 10 := 8
/-- Scratch value register. -/
abbrev val : Fin 10 := 9

/-- Copy one digit from `p + idx` to `fr + idx`. -/
@[expose] def body : Code .standard 10 := ram[
  q ← p + idx;
  val ← *q;
  q ← fr + idx;
  *q ← val;
  idx ← idx + one ]

/-- Write `encodeInt ℓ (-(x : ℤ))` at the frontier. -/
@[expose] def program : Code .standard 10 := ram[
  outAddr ← fr;
  zero ← #0;
  one ← #1;
  p ← src + one;
  len ← *p;
  if zero < len then [ *fr ← one ] else [ *fr ← zero ];
  fr ← fr + one;
  *fr ← len;
  fr ← fr + one;
  p ← p + one;
  idx ← #0;
  while idx < len do [ ⟪body⟫ ];
  fr ← fr + len ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `NegateNum.program`. -/
structure Spec (x y : Data 10) (ℓ v : ℕ) : Prop where
  /-- The written address holds `-(v : ℤ)` in base `2 ^ ℓ`. -/
  holds : HoldsInt y.mem (x.regs fr) ℓ (-(v : ℤ))
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `src` is preserved. -/
  src_eq : y.regs src = x.regs src
  /-- Frontier advances by `2 + numDigits ℓ v`. -/
  fr_eq : y.regs fr = x.regs fr + 2 + numDigits ℓ v
  /-- Memory outside `[fr, fr + 2 + numDigits ℓ v)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + 2 + numDigits ℓ v)

private structure LoopInv (ℓ v a f₀ : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (t : Data 10) : Prop where
  src_eq : t.regs src = a
  out_eq : t.regs outAddr = f₀
  one_eq : t.regs one = 1
  len_eq : t.regs len = numDigits ℓ v
  fr_eq : t.regs fr = f₀ + 2
  p_eq : t.regs p = a + 2
  sign_eq : t.mem f₀ = if (-(v : ℤ)) < 0 then 1 else 0
  mlen_eq : t.mem (f₀ + 1) = numDigits ℓ v
  dig_eq : ∀ i, i < j → (hi : i < (Nat.digits (2 ^ ℓ) v).length) →
    t.mem (f₀ + 2 + i) = (Nat.digits (2 ^ ℓ) v)[i]'hi
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + j)

private theorem negate_loop {w ℓ v a f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hv : HoldsNum m₀ a ℓ v)
    (hdisj : a + 2 + numDigits ℓ v ≤ f₀)
    (hfit : Fits w (f₀ + 2 + numDigits ℓ v))
    {s : Data 10}
    (hsrc : s.regs src = a) (hout : s.regs outAddr = f₀)
    (h1 : s.regs one = 1) (hlen : s.regs len = numDigits ℓ v)
    (hfr : s.regs fr = f₀ + 2) (hp : s.regs p = a + 2)
    (hidx : s.regs idx = 0)
    (hsign : s.mem f₀ = if (-(v : ℤ)) < 0 then 1 else 0)
    (hmlen : s.mem (f₀ + 1) = numDigits ℓ v)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2)) :
    ∃ z, ExecWithin w (.loop (.lt idx len) body) s z (7 * numDigits ℓ v + 2) ∧
      LoopInv ℓ v a f₀ m₀ (numDigits ℓ v) z := by
  have hloop := ExecWithin.loop_count (w := w) (N := numDigits ℓ v) (T := 5)
    (index := idx) (limit := len) (body := body) (LoopInv ℓ v a f₀ m₀)
    (fun _ ht => ht.len_eq) (fun t ht hlt => by
      have hlt' : t.regs idx < (Nat.digits (2 ^ ℓ) v).length := hlt
      have hread : t.mem (a + 2 + t.regs idx) = (Nat.digits (2 ^ ℓ) v)[t.regs idx]'hlt' := by
        rw [ht.frame.eq_of_lt (by omega)]
        exact hv.digit (t.regs idx) hlt
      have hf1 : Fits w (a + 2 + t.regs idx) := hfit.of_le (by omega)
      have hf2 : Fits w (f₀ + 2 + t.regs idx) := hfit.of_le (by omega)
      have hf3 : Fits w (t.regs idx + 1) := hfit.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold body
      wram_exec [ht.p_eq, ht.fr_eq, ht.one_eq, hread, hf1, hf2, hf3]
      refine ⟨⟨by wram_simp [ht.src_eq], by wram_simp [ht.out_eq], by wram_simp [ht.one_eq],
        by wram_simp [ht.len_eq], by wram_simp [ht.fr_eq], by wram_simp [ht.p_eq],
        by wram_simp; exact ht.sign_eq, by wram_simp; exact ht.mlen_eq,
        ?_, ?_⟩, by wram_simp⟩
      · intro i hi hlti
        simp only [Data.set, Data.write]
        by_cases hic : i = t.regs idx
        · subst hic; rw [Function.update_self]
        · rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 2 + t.regs idx by omega)]
          exact ht.dig_eq i (by omega) hlti
      · wram_simp
        exact (ht.frame.mono le_rfl (by omega)).update (by omega) (by omega))
    (by rw [hidx]; exact Nat.zero_le _)
    ⟨hsrc, hout, h1, hlen, hfr, hp, hsign, hmlen, fun _ hi _ => by omega,
      by rw [hidx, add_zero]; exact hframe⟩
  obtain ⟨z, hz, hPz, _⟩ := hloop
  rw [hidx, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hPz⟩

private theorem negate_finish {w ℓ v : ℕ} {x z : Data 10}
    (hfit : Fits w (x.regs fr + 2 + numDigits ℓ v))
    (hPz : LoopInv ℓ v (x.regs src) (x.regs fr) x.mem (numDigits ℓ v) z) :
    WP w (ram[ fr ← fr + len ] : Code .standard 10) z
      (fun y T => T ≤ 1 ∧ Spec x y ℓ v) := by
  wram_exec [hPz.fr_eq, hPz.len_eq, hfit]
  refine ⟨?_, by wram_simp [hPz.out_eq], by wram_simp [hPz.src_eq],
    by wram_simp [hPz.fr_eq, hPz.len_eq], hPz.frame⟩
  rw [holdsInt_iff]
  have hdig_abs : intDigits ℓ (-(v : ℤ)) = numDigits ℓ v := by
    simp only [intDigits, numDigits, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨hPz.sign_eq, hdig_abs ▸ hPz.mlen_eq, fun i hi => ?_⟩
  wram_simp
  have hi' : i < (Nat.digits (2 ^ ℓ) v).length := by
    simpa only [intDigits, Int.natAbs_neg, Int.natAbs_natCast] using hi
  have hdig := hPz.dig_eq i hi' hi'
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hdig

/-- `NegateNum.program` writes `-(v : ℤ)` at the frontier in `7 * numDigits ℓ v + 16`
instructions. -/
theorem exec {w ℓ v : ℕ} (x : Data 10)
    (hv : HoldsNum x.mem (x.regs src) ℓ v)
    (hdisj : x.regs src + 2 + numDigits ℓ v ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + 2 + numDigits ℓ v)) :
    ∃ y, ExecWithin w program x y (7 * numDigits ℓ v + 16) ∧ Spec x y ℓ v := by
  set a := x.regs src
  set f₀ := x.regs fr
  have hlen := hv.len
  have hsign_eq : (if 0 < numDigits ℓ v then 1 else 0) = if (-(v : ℤ)) < 0 then 1 else 0 := by
    by_cases hv0 : v = 0
    · subst hv0; simp only [numDigits_zero, lt_self_iff_false, ↓reduceIte, Int.natCast_zero,
        neg_zero]
    · have hpos : 0 < numDigits ℓ v := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hv0)
      have hneg : (-(v : ℤ)) < 0 := by omega
      simp only [hpos, hneg, ↓reduceIte]
  have hf_src1 : Fits w (a + 1) := hfit.of_le (by omega)
  have hf_src2 : Fits w (a + 2) := hfit.of_le (by omega)
  have hf_fr1 : Fits w (f₀ + 1) := hfit.of_le (by omega)
  have hf_fr2 : Fits w (f₀ + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hlen, hf_src1, hf_src2, hf_fr1, hf_fr2]
  · refine WP.name fun s hs => WP.of_spec
      (negate_loop hv hdisj hfit (s := s) (by rw [hs]; wram_simp; rfl)
        (by rw [hs]; wram_simp; rfl) (by rw [hs]; wram_simp)
        (by rw [hs]; wram_simp; exact hlen) (by rw [hs]; wram_simp; rfl)
        (by rw [hs]; wram_simp; rfl) (by rw [hs]; wram_simp) ?_ ?_ ?_)
      (fun z hz => (negate_finish hfit hz).mono fun y T ⟨hT, hy⟩ => ⟨by omega, hy⟩)
    · rw [hs]; wram_simp
      -- Reduce the branch condition `hc` to `0 < x.mem (a + 1)` before rewriting `hlen`.
      change 0 < x.mem (a + 1) at hc
      rw [hlen] at hc; simpa only [hc, ↓reduceIte] using hsign_eq
    · rw [hs]; wram_simp [Function.update_self]; exact hlen
    · rw [hs]; wram_simp
      exact ((MemUnchangedOutside.refl x.mem f₀ (f₀ + 2)).update (by omega) (by omega)).update
        (by omega) (by omega)
  · refine WP.name fun s hs => WP.of_spec
      (negate_loop hv hdisj hfit (s := s) (by rw [hs]; wram_simp; rfl)
        (by rw [hs]; wram_simp; rfl) (by rw [hs]; wram_simp)
        (by rw [hs]; wram_simp; exact hlen) (by rw [hs]; wram_simp; rfl)
        (by rw [hs]; wram_simp; rfl) (by rw [hs]; wram_simp) ?_ ?_ ?_)
      (fun z hz => (negate_finish hfit hz).mono fun y T ⟨hT, hy⟩ => ⟨by omega, hy⟩)
    · rw [hs]; wram_simp
      -- Reduce the negated branch condition `hc` before rewriting `hlen`.
      change ¬ (0 < x.mem (a + 1)) at hc
      rw [hlen] at hc; simpa only [hc, ↓reduceIte] using hsign_eq
    · rw [hs]; wram_simp [Function.update_self]; exact hlen
    · rw [hs]; wram_simp
      exact ((MemUnchangedOutside.refl x.mem f₀ (f₀ + 2)).update (by omega) (by omega)).update
        (by omega) (by omega)

end NegateNum

/-! ## Read a word-sized held number into one register -/

namespace ReadWord

/-- Address of the held number (preserved). -/
abbrev addr : Fin 8 := 0
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 8 := 1
/-- Output register holding the decoded value. -/
abbrev res : Fin 8 := 2
/-- Reverse digit index. -/
abbrev idx : Fin 8 := 3
/-- Constant `0`. -/
abbrev zero : Fin 8 := 4
/-- Constant `1`. -/
abbrev one : Fin 8 := 5
/-- Digit array base `addr + 2`. -/
abbrev p : Fin 8 := 6
/-- Scratch digit / address register. -/
abbrev dig : Fin 8 := 7

/-- One Horner iteration reading digit `idx - 1`. -/
@[expose] def body : Code .standard 8 := ram[
  idx ← idx - one;
  dig ← p + idx;
  dig ← *dig;
  res ← res <<< ell;
  res ← res + dig ]

/-- Decode a held number known to fit a single word into `res`. -/
@[expose] def program : Code .standard 8 := ram[
  zero ← #0;
  one ← #1;
  res ← #0;
  p ← addr + one;
  idx ← *p;
  p ← p + one;
  while zero < idx do [ ⟪body⟫ ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ReadWord.program`. -/
structure Spec (x y : Data 8) (v : ℕ) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `res` holds `v`. -/
  res_eq : y.regs res = v
  /-- `addr` is preserved. -/
  addr_eq : y.regs addr = x.regs addr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell

/-- `ReadWord.program` decodes a held number `< 2 ^ w` in `7 * numDigits ℓ v + 8` instructions. -/
theorem exec {w v : ℕ} (x : Data 8)
    (hv : HoldsNum x.mem (x.regs addr) (x.regs ell) v)
    (hval : Fits w v)
    (hfit : Fits w (x.regs addr + 2 + numDigits (x.regs ell) v)) :
    ∃ y, ExecWithin w program x y (7 * numDigits (x.regs ell) v + 8) ∧ Spec x y v := by
  set a := x.regs addr
  set ℓ := x.regs ell
  set l := Nat.digits (2 ^ ℓ) v
  have hlen := hv.len
  have hB1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hlen]
  let I (s : Data 8) : Prop :=
    s.mem = x.mem ∧ s.regs addr = a ∧ s.regs ell = ℓ ∧ s.regs zero = 0 ∧ s.regs one = 1 ∧
    s.regs p = a + 2 ∧ s.regs idx ≤ numDigits ℓ v ∧
    s.regs res = Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx))
  refine WP.of_spec (ExecWithin.loop_invariant (w := w) (cond := .lt zero idx) (body := body)
    (T := 5) I (fun s => s.regs idx) (fun s hs hc => by
      obtain ⟨sm, sa, se, s0, s1, sp, sile, sres⟩ := hs
      have hpos : 0 < s.regs idx := by simpa only [Cond.holds_lt, s0] using hc
      have hlt : s.regs idx - 1 < numDigits ℓ v := by omega
      have hdig : s.mem (a + 2 + (s.regs idx - 1)) = l[s.regs idx - 1]'hlt := by
        rw [sm]; exact hv.digit (s.regs idx - 1) hlt
      have hdrop_eq : Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx - 1)) =
          l[s.regs idx - 1]'hlt + 2 ^ ℓ * Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx)) := by
        have := ofDigits_drop_succ (B := 2 ^ ℓ) (l := l) (i := s.regs idx - 1) hlt
        rwa [show s.regs idx - 1 + 1 = s.regs idx by omega] at this
      have hle_v : Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx - 1)) ≤ v := by
        simpa only [l, Nat.ofDigits_digits] using ofDigits_drop_le hB1 l (s.regs idx - 1)
      have hshl : s.regs res <<< ℓ = 2 ^ ℓ * Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx)) := by
        rw [sres, Nat.shiftLeft_eq, Nat.mul_comm]
      have hf_shl : Fits w (2 ^ ℓ * Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx))) :=
        hval.of_le (by omega)
      have hf_add : Fits w (2 ^ ℓ * Nat.ofDigits (2 ^ ℓ) (l.drop (s.regs idx)) +
          l[s.regs idx - 1]'hlt) := hval.of_le (by omega)
      have hf_p : Fits w (a + 2 + (s.regs idx - 1)) := hfit.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold body
      wram_exec [s1, sp, se, hdig, hshl, hf_shl, hf_add, hf_p]
      refine ⟨⟨sm, by wram_simp [sa], by wram_simp [se], by wram_simp [s0],
        by wram_simp [s1], by wram_simp [sp], by wram_simp; omega, ?_⟩, by wram_simp; omega⟩
      wram_simp
      rw [hdrop_eq, Nat.add_comm]) ?_) fun y hy => ?_
  · dsimp only [I]
    wram_simp
    refine ⟨rfl, rfl, rfl, hlen.le, ?_⟩
    rw [hlen, List.drop_eq_nil_of_le (show l.length ≤ numDigits ℓ v from le_rfl), Nat.ofDigits_nil]
  · obtain ⟨⟨ym, ya, ye, y0, _, _, _, yres⟩, hstop⟩ := hy
    have yi0 : y.regs idx = 0 := by simp only [Cond.holds_lt, y0, not_lt] at hstop; omega
    rw [yi0, List.drop_zero, Nat.ofDigits_digits] at yres
    have hmem_len : x.mem (x.regs addr + 1) = numDigits ℓ v := hlen
    exact ⟨by wram_simp [hmem_len]; omega, ⟨ym, yres, ya, ye⟩⟩

end ReadWord

/-! ## Compare two held nonnegative numbers -/

namespace CompareNum

/-- Address of the first number `x` (preserved). -/
abbrev a : Fin 12 := 0
/-- Address of the second number `y` (preserved). -/
abbrev b : Fin 12 := 1
/-- Output register: `0` if `x < y`, `1` if `x = y`, `2` if `x > y`. -/
abbrev cmp : Fin 12 := 2
/-- Constant `0`. -/
abbrev zero : Fin 12 := 3
/-- Constant `1`. -/
abbrev one : Fin 12 := 4
/-- Pointer to digits of `x`. -/
abbrev pa : Fin 12 := 5
/-- Pointer to digits of `y`. -/
abbrev pb : Fin 12 := 6
/-- Digit count of `x`. -/
abbrev da : Fin 12 := 7
/-- Digit count of `y`. -/
abbrev db : Fin 12 := 8
/-- Reverse digit index. -/
abbrev idx : Fin 12 := 9
/-- Scratch digit of `x`. -/
abbrev va : Fin 12 := 10
/-- Scratch digit of `y`. -/
abbrev vb : Fin 12 := 11

/-- One reverse-scan step comparing digits at `idx - 1`. -/
@[expose] def body : Code .standard 12 := ram[
  idx ← idx - one;
  va ← pa + idx;
  va ← *va;
  vb ← pb + idx;
  vb ← *vb;
  if va < vb then [ cmp ← #0; idx ← #0 ] else [
    if vb < va then [ cmp ← #2; idx ← #0 ] else [ idx ← idx ]
  ] ]

/-- Compare two held nonnegative numbers in `O(min (numDigits ℓ u) (numDigits ℓ v) + 1)` time. -/
@[expose] def program : Code .standard 12 := ram[
  zero ← #0;
  one ← #1;
  pa ← a + one;
  da ← *pa;
  pa ← pa + one;
  pb ← b + one;
  db ← *pb;
  pb ← pb + one;
  if da < db then [ cmp ← #0 ] else [
    if db < da then [ cmp ← #2 ] else [
      cmp ← #1;
      idx ← da;
      while zero < idx do [ ⟪body⟫ ]
    ]
  ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- The three-way comparison value of two natural numbers: `0` for `<`, `1` for `=`, `2` for `>`. -/
@[expose] def cmpVal (u v : ℕ) : ℕ :=
  if u < v then 0 else if u = v then 1 else 2

/-- Postcondition of `CompareNum.program`. -/
structure Spec (x y : Data 12) (u v : ℕ) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `cmp` equals `cmpVal u v` (`0` if `u < v`, `1` if `u = v`, `2` if `u > v`). -/
  cmp_eq : y.regs cmp = cmpVal u v
  /-- `a` is preserved. -/
  a_eq : y.regs a = x.regs a
  /-- `b` is preserved. -/
  b_eq : y.regs b = x.regs b

/-- Loop invariant for `CompareNum.body` on two equal-length numbers. -/
private structure CompareLoopInv (ℓ u v addrA addrB : ℕ) (m₀ : ℕ → ℕ)
    (heq_len : (Nat.digits (2 ^ ℓ) u).length = (Nat.digits (2 ^ ℓ) v).length)
    (t : Data 12) : Prop where
  mem_eq : t.mem = m₀
  a_eq : t.regs a = addrA
  b_eq : t.regs b = addrB
  zero_eq : t.regs zero = 0
  one_eq : t.regs one = 1
  pa_eq : t.regs pa = addrA + 2
  pb_eq : t.regs pb = addrB + 2
  idx_le : t.regs idx ≤ (Nat.digits (2 ^ ℓ) u).length
  state : (t.regs cmp = 1 ∧ ∀ j (hj : j < (Nat.digits (2 ^ ℓ) u).length), t.regs idx ≤ j →
      (Nat.digits (2 ^ ℓ) u)[j]'hj = (Nat.digits (2 ^ ℓ) v)[j]'(heq_len ▸ hj)) ∨
    (t.regs idx = 0 ∧ t.regs cmp = cmpVal u v)

/-- One iteration of `CompareNum.body` preserves `CompareLoopInv` and decrements `idx`. -/
private theorem compare_body_step {w ℓ u v addrA addrB : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hu : HoldsNum m₀ addrA ℓ u) (hv : HoldsNum m₀ addrB ℓ v)
    (heq_len : (Nat.digits (2 ^ ℓ) u).length = (Nat.digits (2 ^ ℓ) v).length)
    (hfitA : Fits w (addrA + 2 + numDigits ℓ u))
    (hfitB : Fits w (addrB + 2 + numDigits ℓ v))
    {t : Data 12} (ht : CompareLoopInv ℓ u v addrA addrB m₀ heq_len t)
    (hc : (Cond.lt zero idx).Holds t) :
    ∃ z, ExecWithin w body t z 11 ∧ CompareLoopInv ℓ u v addrA addrB m₀ heq_len z ∧
      z.regs idx < t.regs idx := by
  have hB := one_lt_two_pow_of_pos hℓ
  have hpos : 0 < t.regs idx := by simpa only [Cond.holds_lt, ht.zero_eq] using hc
  rcases ht.state with ⟨tcmp, hhi⟩ | ⟨hi0, _⟩
  · have hk : t.regs idx - 1 < (Nat.digits (2 ^ ℓ) u).length := by have := ht.idx_le; omega
    have hk2 : t.regs idx - 1 < (Nat.digits (2 ^ ℓ) v).length := heq_len ▸ hk
    have hda : t.mem (addrA + 2 + (t.regs idx - 1)) =
        (Nat.digits (2 ^ ℓ) u)[t.regs idx - 1]'hk := by
      rw [ht.mem_eq]; exact hu.digit (t.regs idx - 1) hk
    have hdb : t.mem (addrB + 2 + (t.regs idx - 1)) =
        (Nat.digits (2 ^ ℓ) v)[t.regs idx - 1]'hk2 := by
      rw [ht.mem_eq]; exact hv.digit (t.regs idx - 1) hk2
    have hfa : Fits w (addrA + 2 + (t.regs idx - 1)) :=
      hfitA.of_le (by dsimp only [numDigits] at *; omega)
    have hfb : Fits w (addrB + 2 + (t.regs idx - 1)) :=
      hfitB.of_le (by dsimp only [numDigits] at *; omega)
    have hf2 : Fits w 2 := hfitA.of_le (by omega)
    refine WP.exists_execWithin ?_; unfold body
    wram_exec [ht.one_eq, ht.pa_eq, ht.pb_eq, hda, hdb, hfa, hfb, hf2]
    · have hlt : u < v := by
        have := ofDigits_lt_of_top_diff hB heq_len (fun x hx => Nat.digits_lt_base hB hx)
          (t.regs idx - 1) hk hc (fun j hj hkj => hhi j hj (by omega))
        simpa only [Nat.ofDigits_digits] using this
      exact ⟨⟨ht.mem_eq, by wram_simp [ht.a_eq], by wram_simp [ht.b_eq], by wram_simp [ht.zero_eq],
        by wram_simp [ht.one_eq], by wram_simp [ht.pa_eq], by wram_simp [ht.pb_eq],
        by wram_simp; omega, Or.inr ⟨by wram_simp, by wram_simp [cmpVal, hlt]⟩⟩,
        by wram_simp; omega⟩
    · have hgt : v < u := by
        have := ofDigits_lt_of_top_diff hB heq_len.symm (fun x hx => Nat.digits_lt_base hB hx)
          (t.regs idx - 1) hk2 hc (fun j hj hkj => (hhi j (heq_len.symm ▸ hj) (by omega)).symm)
        simpa only [Nat.ofDigits_digits] using this
      have hnot : ¬ (u < v) := by omega
      have hne : u ≠ v := by omega
      exact ⟨⟨ht.mem_eq, by wram_simp [ht.a_eq], by wram_simp [ht.b_eq], by wram_simp [ht.zero_eq],
        by wram_simp [ht.one_eq], by wram_simp [ht.pa_eq], by wram_simp [ht.pb_eq],
        by wram_simp; omega, Or.inr ⟨by wram_simp, by wram_simp [cmpVal, hnot, hne]⟩⟩,
        by wram_simp; omega⟩
    · have heqd : (Nat.digits (2 ^ ℓ) u)[t.regs idx - 1]'hk =
          (Nat.digits (2 ^ ℓ) v)[t.regs idx - 1]'hk2 := by omega
      refine ⟨⟨ht.mem_eq, by wram_simp [ht.a_eq], by wram_simp [ht.b_eq], by wram_simp [ht.zero_eq],
        by wram_simp [ht.one_eq], by wram_simp [ht.pa_eq], by wram_simp [ht.pb_eq],
        by wram_simp; omega, Or.inl ⟨by wram_simp [tcmp], fun j hj hle => ?_⟩⟩, by wram_simp; omega⟩
      wram_simp at hle
      by_cases hje : j = t.regs idx - 1
      · subst hje; exact heqd
      · exact hhi j hj (by omega)
  · exact absurd hi0 (by omega)

private theorem compare_equal_len_loop {w ℓ u v addrA addrB : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hu : HoldsNum m₀ addrA ℓ u) (hv : HoldsNum m₀ addrB ℓ v)
    (heq_len : numDigits ℓ u = numDigits ℓ v)
    (hfitA : Fits w (addrA + 2 + numDigits ℓ u))
    (hfitB : Fits w (addrB + 2 + numDigits ℓ v))
    (s : Data 12) (hmem : s.mem = m₀)
    (ha : s.regs a = addrA) (hb : s.regs b = addrB)
    (h0 : s.regs zero = 0) (h1 : s.regs one = 1)
    (hpa : s.regs pa = addrA + 2) (hpb : s.regs pb = addrB + 2)
    (hcmp : s.regs cmp = 1) (hidx : s.regs idx = numDigits ℓ u) :
    ∃ y, ExecWithin w (.loop (.lt zero idx) body) s y (13 * numDigits ℓ u + 2) ∧
      y.mem = m₀ ∧ y.regs cmp = cmpVal u v ∧ y.regs a = addrA ∧ y.regs b = addrB := by
  have hinit : CompareLoopInv ℓ u v addrA addrB m₀ heq_len s :=
    ⟨hmem, ha, hb, h0, h1, hpa, hpb, by rw [hidx]; exact le_rfl,
      Or.inl ⟨hcmp, fun _ hj hle => by dsimp only [numDigits] at hidx; omega⟩⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt zero idx)
    (body := body) (T := 11) (x := s) (CompareLoopInv ℓ u v addrA addrB m₀ heq_len)
    (fun t => t.regs idx)
    (fun _ ht hc => compare_body_step hℓ hu hv heq_len hfitA hfitB ht hc) hinit
  have yi0 : y.regs idx = 0 := by simp only [Cond.holds_lt, hIy.zero_eq, not_lt] at hstop; omega
  have hres : y.regs cmp = cmpVal u v := by
    rcases hIy.state with ⟨ycmp, hhi⟩ | ⟨_, ycmp⟩
    · have hl_eq : Nat.digits (2 ^ ℓ) u = Nat.digits (2 ^ ℓ) v :=
        List.ext_getElem heq_len fun j hj _ => hhi j hj (by omega)
      have huv : u = v := by
        rw [← Nat.ofDigits_digits (2 ^ ℓ) u, ← Nat.ofDigits_digits (2 ^ ℓ) v, hl_eq]
      rw [ycmp, cmpVal, huv]; simp only [lt_self_iff_false, ↓reduceIte]
    · exact ycmp
  rw [hidx] at hy
  exact ⟨y, hy.mono (by omega), hIy.mem_eq, hres, hIy.a_eq, hIy.b_eq⟩

/-- `CompareNum.program` compares two held nonnegative numbers in
`13 * min (numDigits ℓ u) (numDigits ℓ v) + 18` instructions. -/
theorem exec {w ℓ u v : ℕ} (x : Data 12)
    (hℓ : 1 ≤ ℓ) (hu : HoldsNum x.mem (x.regs a) ℓ u) (hv : HoldsNum x.mem (x.regs b) ℓ v)
    (hfitA : Fits w (x.regs a + 2 + numDigits ℓ u))
    (hfitB : Fits w (x.regs b + 2 + numDigits ℓ v)) :
    ∃ y, ExecWithin w program x y (13 * min (numDigits ℓ u) (numDigits ℓ v) + 18) ∧
      Spec x y u v := by
  have hda := hu.len
  have hdb := hv.len
  have hf2 : Fits w 2 := hfitA.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hda, hdb, hf2]
  · have hlt : u < v := lt_of_numDigits_lt hℓ hc
    exact ⟨rfl, by wram_simp [cmpVal, hlt], by wram_simp, by wram_simp⟩
  · have hgt : v < u := lt_of_numDigits_lt hℓ hc
    have hnot : ¬ (u < v) := by omega
    have hne : u ≠ v := by omega
    exact ⟨rfl, by wram_simp [cmpVal, hnot, hne], by wram_simp, by wram_simp⟩
  · have heq : numDigits ℓ u = numDigits ℓ v := by omega
    refine WP.name fun s hs => ?_
    have hloop := compare_equal_len_loop hℓ hu hv heq hfitA hfitB s (by rw [hs]; rfl)
      (by rw [hs]; wram_simp) (by rw [hs]; wram_simp) (by rw [hs]; wram_simp)
      (by rw [hs]; wram_simp) (by rw [hs]; wram_simp) (by rw [hs]; wram_simp)
      (by rw [hs]; wram_simp) (by rw [hs]; wram_simp)
    refine WP.of_spec hloop fun y ⟨h1, h2, h3, h4⟩ => ?_
    exact ⟨by omega, ⟨h1, h2, h3, h4⟩⟩

end CompareNum

/-! ## Address of the minimum of two held nonnegative numbers -/

namespace MinAddr

/-- Address of the first number `x` (preserved). -/
abbrev a : Fin 13 := 0
/-- Address of the second number `y` (preserved). -/
abbrev b : Fin 13 := 1
/-- Scratch comparison register from `CompareNum`. -/
abbrev cmp : Fin 13 := 2
/-- Output register: `a` if `x ≤ y`, else `b`. -/
abbrev res : Fin 13 := 12

/-- Embedding of `CompareNum`'s 12 registers into `Fin 13`. -/
@[expose] def cmpBank : Fin 12 → Fin 13 := Fin.castSucc

theorem cmpBank_injective : cmpBank.Injective := Fin.castSucc_injective 12

/-- Return `a` if `u ≤ v` and `b` otherwise, without touching memory. -/
@[expose] def program : Code .standard 13 :=
  .seq (CompareNum.program.rename cmpBank) <| ram[
    res ← #2;
    if res = cmp then [ res ← b ] else [ res ← a ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `MinAddr.program`. -/
structure Spec (x y : Data 13) (u v : ℕ) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `res` holds `a` if `u ≤ v` and `b` otherwise. -/
  res_eq : y.regs res = if u ≤ v then x.regs a else x.regs b
  /-- `a` is preserved. -/
  a_eq : y.regs a = x.regs a
  /-- `b` is preserved. -/
  b_eq : y.regs b = x.regs b

/-- `MinAddr.program` selects the address of the smaller number in
`13 * min (numDigits ℓ u) (numDigits ℓ v) + 22` instructions. -/
theorem exec {w ℓ u v : ℕ} (x : Data 13)
    (hℓ : 1 ≤ ℓ) (hu : HoldsNum x.mem (x.regs a) ℓ u) (hv : HoldsNum x.mem (x.regs b) ℓ v)
    (hfitA : Fits w (x.regs a + 2 + numDigits ℓ u))
    (hfitB : Fits w (x.regs b + 2 + numDigits ℓ v)) :
    ∃ y, ExecWithin w program x y (13 * min (numDigits ℓ u) (numDigits ℓ v) + 22) ∧
      Spec x y u v := by
  have hf2 : Fits w 2 := hfitA.of_le (by omega)
  have hcmp := CompareNum.exec (w := w) (x.comap cmpBank) hℓ hu hv hfitA hfitB
  obtain ⟨z, hz, hspec, _⟩ := ExecWithin.rename_post cmpBank_injective hcmp
  have hza : z.regs a = x.regs a := hspec.a_eq
  have hzb : z.regs b = x.regs b := hspec.b_eq
  have hzc : z.regs cmp = CompareNum.cmpVal u v := hspec.cmp_eq
  have hzm : z.mem = x.mem := hspec.mem
  have hcont : ∃ y, ExecWithin w
      (ram[ res ← #2; if res = cmp then [ res ← b ] else [ res ← a ] ] :
        Code .standard 13) z y 4 ∧ Spec x y u v := by
    refine WP.exists_execWithin ?_
    wram_exec [hf2, hzc, hza, hzb]
    · have hgt : ¬ (u ≤ v) := by
        simp only [CompareNum.cmpVal] at hc
        split_ifs at hc <;> omega
      exact ⟨hzm, by wram_simp [hgt], by wram_simp [hza], by wram_simp [hzb]⟩
    · have hle : u ≤ v := by
        simp only [CompareNum.cmpVal] at hc
        split_ifs at hc <;> omega
      exact ⟨hzm, by wram_simp [hle], by wram_simp [hza], by wram_simp [hzb]⟩
  obtain ⟨y, hy, hys⟩ := hcont
  exact ⟨y, (hz.seq hy).mono (by omega), hys⟩

end MinAddr

end Papers.arxiv_2608_30945.RAM.Lib
