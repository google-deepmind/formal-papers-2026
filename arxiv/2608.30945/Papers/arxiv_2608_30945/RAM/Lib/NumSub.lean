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
# Multiword subtraction on the word RAM

This file provides the structured word-RAM routine `SubNum` for subtracting two held nonnegative
base-`2 ^ ℓ` numbers (`u ≥ v`) at the frontier in `O(numDigits ℓ u + 1)` time. Leading zeros are
stripped from the output while leaving zero words above the new frontier so `ZeroAbove` is
preserved.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

namespace SubNum

/-- Address of the minuend `u` (preserved). -/
abbrev a : Fin 16 := 0
/-- Address of the subtrahend `v` (preserved). -/
abbrev b : Fin 16 := 1
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 16 := 2
/-- Frontier address (advanced to `fr + 2 + numDigits ℓ (u - v)`). -/
abbrev fr : Fin 16 := 3
/-- Returned address where `u - v` is written (initial `fr`). -/
abbrev outAddr : Fin 16 := 4
/-- Constant `0`. -/
abbrev zero : Fin 16 := 5
/-- Constant `1`. -/
abbrev one : Fin 16 := 6
/-- Radix `2 ^ ℓ` (also scratch address inside loop body). -/
abbrev base : Fin 16 := 7
/-- Digit base pointer for `u`. -/
abbrev pa : Fin 16 := 8
/-- Digit base pointer for `v`. -/
abbrev pb : Fin 16 := 9
/-- Digit count of `u` (then trimmed digit count of `u - v`). -/
abbrev da : Fin 16 := 10
/-- Digit count of `v`. -/
abbrev db : Fin 16 := 11
/-- Loop index. -/
abbrev idx : Fin 16 := 12
/-- Borrow register (`0` or `1`, then loop flag for zero stripping). -/
abbrev borrow : Fin 16 := 13
/-- Scratch register for minuend digit. -/
abbrev va : Fin 16 := 14
/-- Scratch register for subtrahend digit + borrow. -/
abbrev vb : Fin 16 := 15

/-- Step 1 of subtraction loop body: load `u[idx]` into `va` and `v[idx] + borrow` into `vb`. -/
@[expose] def stepLoad : Code .standard 16 := ram[
  va ← pa + idx;
  va ← *va;
  if idx < db then [ vb ← pb + idx; vb ← *vb ] else [ vb ← #0 ];
  vb ← vb + borrow ]

/-- Step 2 of subtraction loop body: compute digit and new borrow, store digit, advance `idx`. -/
@[expose] def stepStore : Code .standard 16 := ram[
  if va < vb then [
    va ← va + base;
    va ← va - vb;
    borrow ← #1
  ] else [
    va ← va - vb;
    borrow ← #0
  ];
  base ← fr + idx;
  *base ← va;
  base ← one <<< ell;
  idx ← idx + one ]

/-- Full subtraction loop body. -/
@[expose] def subBody : Code .standard 16 :=
  .seq stepLoad stepStore

/-- One zero-stripping iteration (`borrow` acts as the loop flag). -/
@[expose] def stripBody : Code .standard 16 := ram[
  if zero < da then [
    va ← da - one;
    vb ← fr + va;
    vb ← *vb;
    if vb = zero then [ da ← va ] else [ borrow ← #0 ]
  ] else [
    borrow ← #0
  ] ]

/-- Zero-stripping loop plus writing the trimmed length and advancing the frontier. -/
@[expose] def stripAndFinish : Code .standard 16 := ram[
  borrow ← #1;
  while zero < borrow do [ ⟪stripBody⟫ ];
  va ← outAddr + one;
  *va ← da;
  fr ← fr + da ]

/-- Subtract `v` from `u` (`u ≥ v`) in base `2 ^ ℓ`, writing `u - v` at the frontier. -/
@[expose] def program : Code .standard 16 := ram[
  outAddr ← fr;
  zero ← #0;
  one ← #1;
  base ← one <<< ell;
  *fr ← zero;
  pa ← a + one;
  da ← *pa;
  pa ← pa + one;
  pb ← b + one;
  db ← *pb;
  pb ← pb + one;
  borrow ← #0;
  idx ← #0;
  fr ← fr + one;
  fr ← fr + one;
  while idx < da do [ ⟪subBody⟫ ];
  ⟪stripAndFinish⟫ ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `SubNum.program`. Stripped cells in
`[fr + 2 + numDigits ℓ (u - v), fr + 2 + numDigits ℓ u)` hold `0`, preserving `ZeroAbove`. -/
structure Spec (x y : Data 16) (u v : ℕ) : Prop where
  /-- The written address holds `u - v` in base `2 ^ (x.regs ell)`. -/
  holds : HoldsNum y.mem (x.regs fr) (x.regs ell) (u - v)
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `a` is preserved. -/
  a_eq : y.regs a = x.regs a
  /-- `b` is preserved. -/
  b_eq : y.regs b = x.regs b
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- Frontier advances by `2 + numDigits (x.regs ell) (u - v)`. -/
  fr_eq : y.regs fr = x.regs fr + 2 + numDigits (x.regs ell) (u - v)
  /-- Memory outside `[fr, fr + 2 + numDigits ℓ u)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + 2 + numDigits (x.regs ell) u)
  /-- Every cell stripped above the new frontier holds `0`. -/
  stripped_zero : ∀ p, x.regs fr + 2 + numDigits (x.regs ell) (u - v) ≤ p →
    p < x.regs fr + 2 + numDigits (x.regs ell) u → y.mem p = 0

/-- `SubNum.program` preserves `ZeroAbove` at the returned frontier. -/
theorem Spec.zeroAbove {x y : Data 16} {u v : ℕ} (h : Spec x y u v)
    (hz : ZeroAbove x.mem (x.regs fr)) : ZeroAbove y.mem (y.regs fr) := by
  rw [h.fr_eq]
  intro p hp
  by_cases hlt : p < x.regs fr + 2 + numDigits (x.regs ell) u
  · exact h.stripped_zero p hp hlt
  · rw [h.frame.eq_of_ge (by omega)]
    exact hz p (by omega)

private structure SubFixed (ℓ u v addrA addrB f₀ : ℕ) (t : Data 16) : Prop where
  a_eq : t.regs a = addrA
  b_eq : t.regs b = addrB
  ell_eq : t.regs ell = ℓ
  out_eq : t.regs outAddr = f₀
  fr_eq : t.regs fr = f₀ + 2
  zero_eq : t.regs zero = 0
  one_eq : t.regs one = 1
  base_eq : t.regs base = 2 ^ ℓ
  pa_eq : t.regs pa = addrA + 2
  pb_eq : t.regs pb = addrB + 2
  da_eq : t.regs da = numDigits ℓ u
  db_eq : t.regs db = numDigits ℓ v

private structure SubInv (ℓ u v addrA addrB f₀ : ℕ) (m₀ : ℕ → ℕ)
    (j : ℕ) (t : Data 16) : Prop where
  fixed : SubFixed ℓ u v addrA addrB f₀ t
  borrow_le : t.regs borrow ≤ 1
  sign_eq : t.mem f₀ = 0
  dig_lt : ∀ i < j, t.mem (f₀ + 2 + i) < 2 ^ ℓ
  val_eq : Nat.ofDigits (2 ^ ℓ) (memSlice t.mem (f₀ + 2) j) +
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) v).take j) =
    Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take j) + (2 ^ ℓ) ^ j * t.regs borrow
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + j)

private theorem sub_val_step_borrow {B j bor dA dB prevU prevV prevOut : ℕ}
    (hprev : prevOut + prevV = prevU + B ^ j * bor)
    (hdB : dB < B) (hbor : bor ≤ 1) :
    (prevOut + B ^ j * (dA + B - (dB + bor))) + (prevV + B ^ j * dB) =
      (prevU + B ^ j * dA) + B ^ (j + 1) * 1 := by
  rw [Nat.mul_one, Nat.pow_succ]
  have hrel : (dA + B - (dB + bor)) + dB + bor = dA + B := by omega
  have hmul := congrArg (B ^ j * ·) hrel
  nlinarith

private theorem sub_val_step_noborrow {B j bor dA dB prevU prevV prevOut : ℕ}
    (hprev : prevOut + prevV = prevU + B ^ j * bor) (hge : dB + bor ≤ dA) :
    (prevOut + B ^ j * (dA - (dB + bor))) + (prevV + B ^ j * dB) =
      (prevU + B ^ j * dA) + B ^ (j + 1) * 0 := by
  rw [Nat.mul_zero, Nat.add_zero]
  have hrel : (dA - (dB + bor)) + dB + bor = dA := by omega
  have hmul := congrArg (B ^ j * ·) hrel
  nlinarith

private theorem exec_stepLoad {w ℓ u v addrA addrB f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hu : HoldsNum m₀ addrA ℓ u) (hv : HoldsNum m₀ addrB ℓ v)
    (hdisjA : addrA + 2 + numDigits ℓ u ≤ f₀) (hdisjB : addrB + 2 + numDigits ℓ v ≤ f₀)
    (hfit : Fits w (f₀ + 2 + numDigits ℓ u))
    {t : Data 16} (ht : SubInv ℓ u v addrA addrB f₀ m₀ (t.regs idx) t)
    (hlt : t.regs idx < numDigits ℓ u)
    (hf_sub : Fits w ((Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 + t.regs borrow)) :
    ∃ s, ExecWithin w stepLoad t s 7 ∧
      s.mem = t.mem ∧ SubFixed ℓ u v addrA addrB f₀ s ∧
      s.regs idx = t.regs idx ∧
      s.regs va = (Nat.digits (2 ^ ℓ) u)[t.regs idx]'hlt ∧
      s.regs vb = (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 + t.regs borrow := by
  have hf := ht.fixed
  have hreadA : t.mem (addrA + 2 + t.regs idx) = (Nat.digits (2 ^ ℓ) u)[t.regs idx]'hlt := by
    rw [ht.frame.eq_of_lt (by omega)]; exact hu.digit (t.regs idx) hlt
  have hf_pa : Fits w (addrA + 2 + t.regs idx) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold stepLoad
  wram_exec [hf.pa_eq, hf.pb_eq, hf.db_eq, hf_pa, hreadA]
  · have hreadB : t.mem (addrB + 2 + t.regs idx) = (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 := by
      rw [ht.frame.eq_of_lt (by omega), hv.digit (t.regs idx) hc, List.getD_eq_getElem _ _ hc]
    exact ⟨rfl, ⟨by wram_simp [hf.a_eq], by wram_simp [hf.b_eq], by wram_simp [hf.ell_eq],
      by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
      by wram_simp [hf.one_eq], by wram_simp [hf.base_eq], by wram_simp [hf.pa_eq],
      by wram_simp [hf.pb_eq], by wram_simp [hf.da_eq], by wram_simp [hf.db_eq]⟩,
      by wram_simp, by wram_simp [hreadA], by wram_simp [hreadB]⟩
  · have hdef : (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 = 0 :=
      List.getD_eq_default _ _ (by dsimp only [numDigits] at hc; omega)
    exact ⟨rfl, ⟨by wram_simp [hf.a_eq], by wram_simp [hf.b_eq], by wram_simp [hf.ell_eq],
      by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
      by wram_simp [hf.one_eq], by wram_simp [hf.base_eq], by wram_simp [hf.pa_eq],
      by wram_simp [hf.pb_eq], by wram_simp [hf.da_eq], by wram_simp [hf.db_eq]⟩,
      by wram_simp, by wram_simp [hreadA], by wram_simp [hdef]⟩
  · have hreadB : t.mem (addrB + 2 + t.regs idx) = (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 := by
      rw [ht.frame.eq_of_lt (by omega), hv.digit (t.regs idx) hc, List.getD_eq_getElem _ _ hc]
    rw [hreadB]; exact hf_sub

/-- Post-state invariant for `stepStore`, shared by the borrow and no-borrow branches. -/
private theorem sub_stepStore_inv {ℓ u v addrA addrB f₀ j d bor' : ℕ} {m₀ : ℕ → ℕ}
    (hlt : j < numDigits ℓ u) (hbor' : bor' ≤ 1) (hd_lt : d < 2 ^ ℓ)
    {s z : Data 16} (hsf : SubFixed ℓ u v addrA addrB f₀ s)
    (hsign : s.mem f₀ = 0)
    (hdig : ∀ i < j, s.mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 + j))
    (hval' : Nat.ofDigits (2 ^ ℓ) (memSlice s.mem (f₀ + 2) j) + (2 ^ ℓ) ^ j * d +
        (Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) v).take j) +
          (2 ^ ℓ) ^ j * (Nat.digits (2 ^ ℓ) v).getD j 0) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take j) +
        (2 ^ ℓ) ^ j * (Nat.digits (2 ^ ℓ) u)[j]'hlt + (2 ^ ℓ) ^ (j + 1) * bor')
    (hz_mem : z.mem = Function.update s.mem (f₀ + 2 + j) d)
    (hz_regs : ∀ r, r ≠ base → r ≠ va → r ≠ vb → r ≠ borrow → r ≠ idx → z.regs r = s.regs r)
    (hz_base : z.regs base = 2 ^ ℓ) (hz_bor : z.regs borrow = bor')
    (hz_idx : z.regs idx = j + 1) :
    SubInv ℓ u v addrA addrB f₀ m₀ (j + 1) z ∧ z.regs idx = j + 1 := by
  have htakeU : Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take (j + 1)) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take j) +
        (2 ^ ℓ) ^ j * (Nat.digits (2 ^ ℓ) u)[j]'hlt := by
    simpa only [List.getD_eq_getElem _ _ hlt] using
      ofDigits_take_succ (2 ^ ℓ) (Nat.digits (2 ^ ℓ) u) j
  have hreg : ∀ r, r ≠ base → r ≠ va → r ≠ vb → r ≠ borrow → r ≠ idx → z.regs r = s.regs r :=
    hz_regs
  refine ⟨⟨⟨by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               exact hsf.a_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.b_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.ell_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.out_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.fr_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.zero_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.one_eq,
    hz_base,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.pa_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.pb_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.da_eq,
    by rw [hreg _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsf.db_eq⟩,
    by rw [hz_bor]; exact hbor',
    by rw [hz_mem, Function.update_of_ne (by omega)]; exact hsign, ?_, ?_, ?_⟩, hz_idx⟩
  · intro i hi; rw [hz_mem]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]; exact hd_lt
    · rw [Function.update_of_ne (by omega)]; exact hdig i (by omega)
  · rw [hz_mem, hz_bor, memSlice_update_end, Nat.ofDigits_append, Nat.ofDigits_singleton,
      length_memSlice, htakeU, ofDigits_take_succ]
    exact hval'
  · rw [hz_mem]; exact (hframe.mono le_rfl (by omega)).update (by omega) (by omega)

private theorem exec_stepStore {w ℓ u v addrA addrB f₀ bor j : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hfit : Fits w (f₀ + 2 + numDigits ℓ u)) (hlt : j < numDigits ℓ u)
    (hbor : bor ≤ 1)
    {s : Data 16} (hsf : SubFixed ℓ u v addrA addrB f₀ s)
    (hsign : s.mem f₀ = 0)
    (hdig : ∀ i < j, s.mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval : Nat.ofDigits (2 ^ ℓ) (memSlice s.mem (f₀ + 2) j) +
        Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) v).take j) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take j) + (2 ^ ℓ) ^ j * bor)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 + j))
    (hidx : s.regs idx = j)
    (hva : s.regs va = (Nat.digits (2 ^ ℓ) u)[j]'hlt)
    (hvb : s.regs vb = (Nat.digits (2 ^ ℓ) v).getD j 0 + bor) :
    ∃ z, ExecWithin w stepStore s z 9 ∧
      SubInv ℓ u v addrA addrB f₀ m₀ (j + 1) z ∧ z.regs idx = j + 1 := by
  set dA := (Nat.digits (2 ^ ℓ) u)[j]'hlt
  set dB := (Nat.digits (2 ^ ℓ) v).getD j 0
  have hB := one_lt_two_pow_of_pos hℓ
  have h2pow := two_mul_pow_le_of_fits hf_pow
  have hdA_lt : dA < 2 ^ ℓ := Nat.digits_lt_base hB (List.getElem_mem hlt)
  have hdB_lt : dB < 2 ^ ℓ := by
    by_cases hj : j < (Nat.digits (2 ^ ℓ) v).length
    · rw [show dB = (Nat.digits (2 ^ ℓ) v)[j]'hj from List.getD_eq_getElem _ _ hj]
      exact Nat.digits_lt_base hB (List.getElem_mem hj)
    · rw [show dB = 0 from List.getD_eq_default _ _ (by omega)]; omega
  have hshl : 1 <<< ℓ = 2 ^ ℓ := by rw [Nat.shiftLeft_eq, one_mul]
  have hf_addB : Fits w (dA + 2 ^ ℓ) := by unfold Fits; omega
  have hf_d1 : Fits w (dA + 2 ^ ℓ - (dB + bor)) := hf_addB.of_le (Nat.sub_le _ _)
  have hf_d2 : Fits w (dA - (dB + bor)) := hf_pow.of_le (by omega)
  have hf_frj : Fits w (f₀ + 2 + j) := hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold stepStore
  wram_exec [hva, hvb, hsf.base_eq, hsf.fr_eq, hidx, hsf.one_eq, hsf.ell_eq,
    hshl, hf_pow, hf_addB, hf_d1, hf_d2, hf_frj, hf_j1]
  · exact sub_stepStore_inv hlt le_rfl (by omega) hsf hsign hdig hframe
      (sub_val_step_borrow hval hdB_lt hbor) rfl
      (fun r h1 h2 _ h4 h5 => by
        simp only [Data.set, Data.write, Function.update_of_ne h5, Function.update_of_ne h4,
          Function.update_of_ne h2, Function.update_of_ne h1])
      (by wram_simp [hshl]) (by wram_simp) (by wram_simp)
  · exact sub_stepStore_inv hlt (Nat.zero_le 1) (by omega) hsf hsign hdig hframe
      (sub_val_step_noborrow hval (not_lt.mp hc)) rfl
      (fun r h1 h2 _ h4 h5 => by
        simp only [Data.set, Data.write, Function.update_of_ne h5, Function.update_of_ne h4,
          Function.update_of_ne h2, Function.update_of_ne h1])
      (by wram_simp [hshl]) (by wram_simp) (by wram_simp)

private theorem sub_body_step {w ℓ u v addrA addrB f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hu : HoldsNum m₀ addrA ℓ u) (hv : HoldsNum m₀ addrB ℓ v)
    (hdisjA : addrA + 2 + numDigits ℓ u ≤ f₀) (hdisjB : addrB + 2 + numDigits ℓ v ≤ f₀)
    (hfit : Fits w (f₀ + 2 + numDigits ℓ u))
    {t : Data 16} (ht : SubInv ℓ u v addrA addrB f₀ m₀ (t.regs idx) t)
    (hlt : t.regs idx < numDigits ℓ u) :
    ∃ z, ExecWithin w subBody t z 16 ∧
      SubInv ℓ u v addrA addrB f₀ m₀ (t.regs idx + 1) z ∧ z.regs idx = t.regs idx + 1 := by
  have hB := one_lt_two_pow_of_pos hℓ
  have h2pow := two_mul_pow_le_of_fits hf_pow
  have hdB_lt : (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 < 2 ^ ℓ := by
    by_cases hj : t.regs idx < (Nat.digits (2 ^ ℓ) v).length
    · rw [List.getD_eq_getElem _ _ hj]; exact Nat.digits_lt_base hB (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hbor := ht.borrow_le
  have hf_sub : Fits w ((Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 + t.regs borrow) := by
    unfold Fits; omega
  obtain ⟨s, hs, hsm, hsf, hsidx, hsva, hsvb⟩ :=
    exec_stepLoad hu hv hdisjA hdisjB hfit ht hlt hf_sub
  obtain ⟨z, hz, hinv, hidx⟩ := exec_stepStore hℓ hf_pow hfit hlt hbor hsf
    (hsm ▸ ht.sign_eq) (fun i hi => by rw [hsm]; exact ht.dig_lt i hi) (hsm ▸ ht.val_eq)
    (hsm ▸ ht.frame) hsidx hsva hsvb
  exact ⟨z, (hs.seq hz).mono (by omega), hinv, hidx⟩

private structure StripInv (ℓ u v addrA addrB f₀ : ℕ) (mem_z : ℕ → ℕ) (t : Data 16) : Prop where
  mem_eq : t.mem = mem_z
  a_eq : t.regs a = addrA
  b_eq : t.regs b = addrB
  ell_eq : t.regs ell = ℓ
  out_eq : t.regs outAddr = f₀
  fr_eq : t.regs fr = f₀ + 2
  zero_eq : t.regs zero = 0
  one_eq : t.regs one = 1
  da_le : t.regs da ≤ numDigits ℓ u
  flag_le : t.regs borrow ≤ 1
  zero_tail : ∀ i, t.regs da ≤ i → i < numDigits ℓ u → mem_z (f₀ + 2 + i) = 0
  val_eq : Nat.ofDigits (2 ^ ℓ) (memSlice mem_z (f₀ + 2) (t.regs da)) = u - v
  stopped : t.regs borrow = 0 → 0 < t.regs da → mem_z (f₀ + 2 + (t.regs da - 1)) ≠ 0

private theorem borrow_zero_of_le {ℓ u v f₀ : ℕ} {mem : ℕ → ℕ} {bor : ℕ}
    (hℓ : 1 ≤ ℓ) (hge : v ≤ u)
    (hdig : ∀ i < numDigits ℓ u, mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval : Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) (numDigits ℓ u)) +
        Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) v).take (numDigits ℓ u)) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take (numDigits ℓ u)) +
        (2 ^ ℓ) ^ numDigits ℓ u * bor) :
    Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) (numDigits ℓ u)) = u - v := by
  have hB := one_lt_two_pow_of_pos hℓ
  have hdv_le : numDigits ℓ v ≤ numDigits ℓ u := numDigits_le_of_le hℓ hge
  rw [List.take_of_length_le hdv_le,
    List.take_of_length_le (show (Nat.digits (2 ^ ℓ) u).length ≤ numDigits ℓ u from le_rfl),
    Nat.ofDigits_digits, Nat.ofDigits_digits] at hval
  have hlt_slice : Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) (numDigits ℓ u)) <
      (2 ^ ℓ) ^ numDigits ℓ u := by
    have h := Nat.ofDigits_lt_base_pow_length hB (l := memSlice mem (f₀ + 2) (numDigits ℓ u))
      (fun d hd => by
        rw [memSlice, List.mem_map] at hd
        obtain ⟨i, hi, rfl⟩ := hd
        rw [List.mem_range] at hi
        exact hdig i hi)
    rwa [length_memSlice] at h
  have hbor0 : bor = 0 := by
    by_contra hne
    have h1 : 1 ≤ bor := Nat.pos_of_ne_zero hne
    have hmul : (2 ^ ℓ) ^ numDigits ℓ u ≤ (2 ^ ℓ) ^ numDigits ℓ u * bor :=
      Nat.le_mul_of_pos_right _ h1
    omega
  rw [hbor0, Nat.mul_zero, Nat.add_zero] at hval
  omega

private theorem strip_step {w ℓ u v addrA addrB f₀ : ℕ} {mem_z : ℕ → ℕ}
    (hfit : Fits w (f₀ + 2 + numDigits ℓ u))
    {t : Data 16} (ht : StripInv ℓ u v addrA addrB f₀ mem_z t)
    (hc : (Cond.lt zero borrow).Holds t) :
    ∃ s, ExecWithin w stripBody t s 8 ∧
      StripInv ℓ u v addrA addrB f₀ mem_z s ∧
      s.regs da + s.regs borrow < t.regs da + t.regs borrow := by
  have hbor1 : 0 < t.regs borrow := by simpa only [Cond.holds_lt, ht.zero_eq] using hc
  have hf_da1 : Fits w (t.regs da - 1) := hfit.of_le (by have := ht.da_le; omega)
  have hf_addr : Fits w (f₀ + 2 + (t.regs da - 1)) := hfit.of_le (by have := ht.da_le; omega)
  refine WP.exists_execWithin ?_
  unfold stripBody
  wram_exec [ht.zero_eq, ht.one_eq, ht.fr_eq, hf_da1, hf_addr]
  · have hsplit : memSlice mem_z (f₀ + 2) (t.regs da) =
        memSlice mem_z (f₀ + 2) (t.regs da - 1) ++ [mem_z (f₀ + 2 + (t.regs da - 1))] := by
      rw [← memSlice_succ, Nat.sub_add_cancel (by omega)]
    have hzero_d : mem_z (f₀ + 2 + (t.regs da - 1)) = 0 := by rw [← ht.mem_eq]; exact hc
    have hval' : Nat.ofDigits (2 ^ ℓ) (memSlice mem_z (f₀ + 2) (t.regs da - 1)) = u - v := by
      have := ht.val_eq
      rw [hsplit, hzero_d, Nat.ofDigits_append, Nat.ofDigits_singleton,
        Nat.mul_zero, Nat.add_zero] at this
      exact this
    refine ⟨⟨ht.mem_eq, by wram_simp [ht.a_eq], by wram_simp [ht.b_eq],
      by wram_simp [ht.ell_eq], by wram_simp [ht.out_eq], by wram_simp [ht.fr_eq],
      by wram_simp [ht.zero_eq], by wram_simp [ht.one_eq],
      by wram_simp; have := ht.da_le; omega, by wram_simp [ht.flag_le], ?_,
      by wram_simp [hval'], fun h0 => by wram_simp at h0; omega⟩, by wram_simp; omega⟩
    intro i hi1 hi2
    wram_simp at hi1
    by_cases hi_eq : i = t.regs da - 1
    · subst hi_eq; exact hzero_d
    · exact ht.zero_tail i (by omega) hi2
  · have hne_d : mem_z (f₀ + 2 + (t.regs da - 1)) ≠ 0 := by rw [← ht.mem_eq]; exact hc
    refine ⟨⟨ht.mem_eq, by wram_simp [ht.a_eq], by wram_simp [ht.b_eq],
      by wram_simp [ht.ell_eq], by wram_simp [ht.out_eq], by wram_simp [ht.fr_eq],
      by wram_simp [ht.zero_eq], by wram_simp [ht.one_eq],
      by wram_simp [ht.da_le], by wram_simp, by wram_simp; exact ht.zero_tail,
      by wram_simp [ht.val_eq], fun _ _ => by wram_simp; exact hne_d⟩, by wram_simp; omega⟩
  · refine ⟨⟨ht.mem_eq, by wram_simp [ht.a_eq], by wram_simp [ht.b_eq],
      by wram_simp [ht.ell_eq], by wram_simp [ht.out_eq], by wram_simp [ht.fr_eq],
      by wram_simp [ht.zero_eq], by wram_simp [ht.one_eq],
      by wram_simp [ht.da_le], by wram_simp, by wram_simp; exact ht.zero_tail,
      by wram_simp [ht.val_eq], fun _ hpos => by wram_simp at hpos; omega⟩,
      by wram_simp; omega⟩

private theorem exec_stripAndFinish {w u v : ℕ} {x z : Data 16}
    (hℓ : 1 ≤ x.regs ell) (hge : v ≤ u)
    (hfit : Fits w (x.regs fr + 2 + numDigits (x.regs ell) u))
    (hz : SubInv (x.regs ell) u v (x.regs a) (x.regs b) (x.regs fr) x.mem
      (numDigits (x.regs ell) u) z) :
    ∃ y, ExecWithin w stripAndFinish z y (10 * numDigits (x.regs ell) u + 16) ∧ Spec x y u v := by
  have hval_diff := borrow_zero_of_le hℓ hge hz.dig_lt hz.val_eq
  have hf := hz.fixed
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold stripAndFinish
  wram_exec [hf1]
  refine WP.of_spec (ExecWithin.loop_invariant (w := w) (cond := .lt zero borrow)
    (body := stripBody) (T := 8)
    (StripInv (x.regs ell) u v (x.regs a) (x.regs b) (x.regs fr) z.mem)
    (fun t => t.regs da + t.regs borrow) (fun t ht hc => strip_step hfit ht hc) ?_)
    fun s ⟨hPs, hstop⟩ => ?_
  · exact ⟨rfl, by wram_simp [hf.a_eq], by wram_simp [hf.b_eq], by wram_simp [hf.ell_eq],
      by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
      by wram_simp [hf.one_eq], by wram_simp [hf.da_eq]; exact le_rfl, by wram_simp,
      fun _ h1 h2 => by wram_simp [hf.da_eq] at h1; omega,
      by wram_simp [hf.da_eq, hval_diff], fun h0 => by wram_simp at h0⟩
  · have hb0 : s.regs borrow = 0 := by
      simp only [Cond.holds_lt, hPs.zero_eq, not_lt] at hstop; omega
    have hf_fd : Fits w (x.regs fr + 2 + s.regs da) := hfit.of_le (by have := hPs.da_le; omega)
    wram_exec [hPs.out_eq, hPs.one_eq, hPs.fr_eq, hff1, hf_fd]
    have hholds : HoldsNum (Function.update z.mem (x.regs fr + 1) (s.regs da))
        (x.regs fr) (x.regs ell) (u - v) := by
      refine holdsNum_of_memSlice (k := s.regs da) hℓ
        (by rw [Function.update_of_ne (by omega)]; exact hz.sign_eq)
        (Function.update_self _ _ _) ?_ ?_ ?_
      · intro i hi
        rw [Function.update_of_ne (show x.regs fr + 2 + i ≠ x.regs fr + 1 by omega)]
        exact hz.dig_lt i (lt_of_lt_of_le hi hPs.da_le)
      · intro hpos
        rw [Function.update_of_ne (show x.regs fr + 2 + (s.regs da - 1) ≠ x.regs fr + 1 by omega)]
        exact hPs.stopped hb0 hpos
      · rw [memSlice_update_outside _ _ _ _ _ (by omega)]
        exact hPs.val_eq
    have hnd : numDigits (x.regs ell) (u - v) = s.regs da := by
      have := hholds.len; rw [Function.update_self] at this; exact this.symm
    refine ⟨by wram_simp [hf.da_eq]; omega,
      ⟨by simpa only [Data.set, Data.write, hPs.mem_eq] using hholds,
      by wram_simp [hPs.out_eq], by wram_simp [hPs.a_eq], by wram_simp [hPs.b_eq],
      by wram_simp [hPs.ell_eq], by wram_simp [hnd], ?_, ?_⟩⟩
    · wram_simp; rw [hPs.mem_eq]
      exact hz.frame.update (by omega) (by omega)
    · intro p hp1 hp2
      simp only [Data.set, Data.write, hPs.mem_eq]
      rw [Function.update_of_ne (by omega)]
      have hp_eq : p = x.regs fr + 2 + (p - (x.regs fr + 2)) := by omega
      rw [hp_eq]
      exact hPs.zero_tail (p - (x.regs fr + 2)) (by omega) (by omega)

/-- `SubNum.program` subtracts `v` from `u` (`u ≥ v`) at the frontier in
`28 * numDigits ℓ u + 36` instructions. -/
theorem exec {w u v : ℕ} (x : Data 16)
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hge : v ≤ u)
    (hu : HoldsNum x.mem (x.regs a) (x.regs ell) u)
    (hv : HoldsNum x.mem (x.regs b) (x.regs ell) v)
    (hdisjA : x.regs a + 2 + numDigits (x.regs ell) u ≤ x.regs fr)
    (hdisjB : x.regs b + 2 + numDigits (x.regs ell) v ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + 2 + numDigits (x.regs ell) u)) :
    ∃ y, ExecWithin w program x y (28 * numDigits (x.regs ell) u + 36) ∧ Spec x y u v := by
  have hshl : 1 <<< x.regs ell = 2 ^ x.regs ell := by rw [Nat.shiftLeft_eq, one_mul]
  have hda := hu.len
  have hdb := hv.len
  have hfa1 : Fits w (x.regs a + 1) := hfit.of_le (by omega)
  have hfa2 : Fits w (x.regs a + 2) := hfit.of_le (by omega)
  have hfb1 : Fits w (x.regs b + 1) := hfit.of_le (by omega)
  have hfb2 : Fits w (x.regs b + 2) := hfit.of_le (by omega)
  have hff1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
  have hff2 : Fits w (x.regs fr + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hshl, hf_pow, hda, hdb, hfa1, hfa2, hfb1, hfb2, hff1, hff2]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := numDigits (x.regs ell) u) (T := 16)
    (index := idx) (limit := da) (body := subBody)
    (SubInv (x.regs ell) u v (x.regs a) (x.regs b) (x.regs fr) x.mem)
    (fun _ ht => ht.fixed.da_eq)
    (fun t ht hlt => sub_body_step hℓ hf_pow hu hv hdisjA hdisjB hfit ht hlt)
    (by wram_simp; exact Nat.zero_le _) ?_) fun z ⟨hPz, _⟩ => ?_
  · refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hshl], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩, by wram_simp, by wram_simp, fun _ hi => by wram_simp at hi,
      by wram_simp [memSlice_zero, List.take_zero, Nat.ofDigits_nil, Nat.mul_zero], ?_⟩
    wram_simp
    exact (MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
      (by omega) (by omega)
  · refine WP.of_spec (exec_stripAndFinish hℓ hge hfit hPz) fun y hy => ⟨by wram_simp; omega, hy⟩

end SubNum

end Papers.arxiv_2608_30945.RAM.Lib
