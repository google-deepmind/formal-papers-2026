/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Multiword addition and memory-slice digit lemmas on the word RAM

This file provides `memSlice` lemmas connecting memory arrays to `Nat.ofDigits`, and the structured
word-RAM routine `AddNum` for adding two held nonnegative base-`2 ^ ℓ` numbers at the frontier in
`O(max (numDigits ℓ u) (numDigits ℓ v) + 1)` time.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

/-! ## Memory-slice digit helpers -/

/-- Extending a digit-list prefix by one position adds `B ^ j * l.getD j 0`. -/
theorem ofDigits_take_succ (B : ℕ) (l : List ℕ) (j : ℕ) :
    Nat.ofDigits B (l.take (j + 1)) = Nat.ofDigits B (l.take j) + B ^ j * l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_take, min_eq_left hj.le,
      List.getD_eq_getElem _ _ hj]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.getD_eq_default _ _ (by omega), Nat.mul_zero, Nat.add_zero]

/-- Read the list of `k` words stored starting at `base`. -/
@[expose] def memSlice (mem : ℕ → ℕ) (base k : ℕ) : List ℕ :=
  (List.range k).map fun i => mem (base + i)

theorem length_memSlice (mem : ℕ → ℕ) (base k : ℕ) : (memSlice mem base k).length = k := by
  simp only [memSlice, List.length_map, List.length_range]

theorem getElem_memSlice (mem : ℕ → ℕ) (base k i : ℕ) (hi : i < (memSlice mem base k).length) :
    (memSlice mem base k)[i] = mem (base + i) := by
  simp only [memSlice, List.getElem_map, List.getElem_range]

theorem memSlice_zero (mem : ℕ → ℕ) (base : ℕ) : memSlice mem base 0 = [] := by
  simp only [memSlice, List.range_zero, List.map_nil]

theorem memSlice_succ (mem : ℕ → ℕ) (base k : ℕ) :
    memSlice mem base (k + 1) = memSlice mem base k ++ [mem (base + k)] := by
  simp only [memSlice, List.range_succ, List.map_append, List.map_singleton]

theorem memSlice_update_end (mem : ℕ → ℕ) (base k v : ℕ) :
    memSlice (Function.update mem (base + k) v) base (k + 1) = memSlice mem base k ++ [v] := by
  rw [memSlice_succ, Function.update_self]
  congr 1
  refine List.ext_getElem (by simp only [length_memSlice]) fun i hi _ => ?_
  rw [length_memSlice] at hi
  rw [getElem_memSlice, getElem_memSlice, Function.update_of_ne (by omega)]

theorem memSlice_update_outside (mem : ℕ → ℕ) (base k p v : ℕ)
    (hp : ¬(base ≤ p ∧ p < base + k)) :
    memSlice (Function.update mem p v) base k = memSlice mem base k := by
  refine List.ext_getElem (by simp only [length_memSlice]) fun i hi _ => ?_
  rw [length_memSlice] at hi
  rw [getElem_memSlice, getElem_memSlice, Function.update_of_ne (by omega)]

/-- If `mem` holds the digits of `z.natAbs` in base `2 ^ ℓ` at `base + 2` (with length `k`,
nonzero last digit if `0 < k`, and sign at `base`), then `HoldsInt mem base ℓ z`. -/
theorem holdsInt_of_memSlice {mem : ℕ → ℕ} {base ℓ k : ℕ} {z : ℤ} (hℓ : 1 ≤ ℓ)
    (hsign : mem base = if z < 0 then 1 else 0) (hlen : mem (base + 1) = k)
    (hlt : ∀ i < k, mem (base + 2 + i) < 2 ^ ℓ)
    (hlast : 0 < k → mem (base + 2 + (k - 1)) ≠ 0)
    (hval : Nat.ofDigits (2 ^ ℓ) (memSlice mem (base + 2) k) = z.natAbs) :
    HoldsInt mem base ℓ z := by
  have hB := one_lt_two_pow_of_pos hℓ
  have hdig : Nat.digits (2 ^ ℓ) z.natAbs = memSlice mem (base + 2) k := by
    refine digits_eq_of_ofDigits hB ?_ ?_ hval
    · intro d hd
      rw [memSlice, List.mem_map] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      rw [List.mem_range] at hi
      exact hlt i hi
    · intro hne
      have hk : 0 < k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, memSlice_zero] at hne
        exact hne rfl
      rw [List.getLast_eq_getElem, getElem_memSlice, length_memSlice]
      exact hlast hk
  rw [holdsInt_iff]
  have hnd : intDigits ℓ z = k := by rw [intDigits, hdig, length_memSlice]
  refine ⟨hsign, hnd ▸ hlen, fun i hi => ?_⟩
  have hik : i < k := hnd ▸ hi
  have hget : (Nat.digits (2 ^ ℓ) z.natAbs)[i]'hi = (memSlice mem (base + 2) k)[i]'(by
      rw [length_memSlice]; exact hik) := by
    congr 1
  rw [hget, getElem_memSlice]

/-- If `mem` holds `l` at `base + 2` (with all digits `< 2 ^ ℓ`, last digit nonzero if nonempty,
and `Nat.ofDigits (2 ^ ℓ) l = v`), `mem base = 0`, and `mem (base + 1) = k`, then `HoldsNum`. -/
theorem holdsNum_of_memSlice {mem : ℕ → ℕ} {base ℓ k v : ℕ} (hℓ : 1 ≤ ℓ)
    (hsign : mem base = 0) (hlen : mem (base + 1) = k)
    (hlt : ∀ i < k, mem (base + 2 + i) < 2 ^ ℓ)
    (hlast : 0 < k → mem (base + 2 + (k - 1)) ≠ 0)
    (hval : Nat.ofDigits (2 ^ ℓ) (memSlice mem (base + 2) k) = v) :
    HoldsNum mem base ℓ v :=
  (holdsNum_iff_holdsInt mem base ℓ v).mpr
    (holdsInt_of_memSlice (z := (v : ℤ)) hℓ
      (by simpa only [show ¬ ((v : ℤ) < 0) by omega, ↓reduceIte] using hsign)
      hlen hlt hlast (by simpa only [Int.natAbs_natCast] using hval))

/-- Whenever `Fits w (2 ^ ℓ)`, `2 * 2 ^ ℓ ≤ 2 ^ w` (so `a + b + 1 < 2 ^ w` for digits `< 2 ^ ℓ`). -/
theorem two_mul_pow_le_of_fits {w ℓ : ℕ} (hf : Fits w (2 ^ ℓ)) : 2 ^ ℓ + 2 ^ ℓ ≤ 2 ^ w := by
  have hltw : ℓ < w := by
    by_contra hge; push Not at hge
    have : 2 ^ w ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hge
    exact absurd hf (by unfold Fits; omega)
  have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show ℓ + 1 ≤ w by omega)
  rw [Nat.pow_succ, Nat.mul_two] at h
  exact h

/-! ## Multiword addition (`AddNum`) -/

namespace AddNum

/-- Address of the first summand `u` (preserved). -/
abbrev a : Fin 16 := 0
/-- Address of the second summand `v` (preserved). -/
abbrev b : Fin 16 := 1
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 16 := 2
/-- Frontier address (advanced to `fr + 2 + numDigits ℓ (u + v)`). -/
abbrev fr : Fin 16 := 3
/-- Returned address where `u + v` is written (initial `fr`). -/
abbrev outAddr : Fin 16 := 4
/-- Constant `0`. -/
abbrev zero : Fin 16 := 5
/-- Constant `1`. -/
abbrev one : Fin 16 := 6
/-- Radix `2 ^ ℓ`. -/
abbrev base : Fin 16 := 7
/-- Digit base pointer for `u`. -/
abbrev pa : Fin 16 := 8
/-- Digit base pointer for `v`. -/
abbrev pb : Fin 16 := 9
/-- Digit count of `u`. -/
abbrev da : Fin 16 := 10
/-- Digit count of `v`. -/
abbrev db : Fin 16 := 11
/-- `max da db`, then final digit count. -/
abbrev m : Fin 16 := 12
/-- Loop index. -/
abbrev idx : Fin 16 := 13
/-- Carry register (`0` or `1`). -/
abbrev carry : Fin 16 := 14
/-- Scratch digit / address register. -/
abbrev tmp : Fin 16 := 15

/-- Step 1 of addition loop body: add digit `u[idx]` (or `0`) into `carry`. -/
@[expose] def stepLoadA : Code .standard 16 := ram[
  if idx < da then [ tmp ← pa + idx; tmp ← *tmp ] else [ tmp ← #0 ];
  carry ← carry + tmp ]

/-- Step 2 of addition loop body: add digit `v[idx]` (or `0`) into `carry`,
leaving total in `tmp`. -/
@[expose] def stepLoadB : Code .standard 16 := ram[
  if idx < db then [ tmp ← pb + idx; tmp ← *tmp ] else [ tmp ← #0 ];
  tmp ← carry + tmp ]

/-- Step 3 of addition loop body: reduce `tmp` modulo `2 ^ ℓ`, write digit, advance `idx`. -/
@[expose] def stepStore : Code .standard 16 := ram[
  if tmp < base then [ carry ← #0 ] else [ tmp ← tmp - base; carry ← #1 ];
  base ← fr + idx;
  *base ← tmp;
  base ← one <<< ell;
  idx ← idx + one ]

/-- Full addition loop body. -/
@[expose] def body : Code .standard 16 :=
  .seq stepLoadA (.seq stepLoadB stepStore)

/-- Post-loop finalization: emit final carry digit if nonzero, write length, update frontier. -/
@[expose] def finishCode : Code .standard 16 := ram[
  if zero < carry then [
    tmp ← fr + m;
    *tmp ← one;
    m ← m + one
  ] else [
    m ← m
  ];
  tmp ← outAddr + one;
  *tmp ← m;
  fr ← fr + m ]

/-- Main loop plus finalization. -/
@[expose] def loopAndFinish : Code .standard 16 :=
  .seq (.loop (.lt idx m) body) finishCode

/-- Add two held nonnegative base-`2 ^ ℓ` numbers and write their sum at the frontier. -/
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
  if da < db then [ m ← db ] else [ m ← da ];
  carry ← #0;
  idx ← #0;
  fr ← fr + one;
  fr ← fr + one;
  ⟪loopAndFinish⟫ ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `AddNum.program`. -/
structure Spec (x y : Data 16) (u v : ℕ) : Prop where
  /-- The written address holds `u + v` in base `2 ^ (x.regs ell)`. -/
  holds : HoldsNum y.mem (x.regs fr) (x.regs ell) (u + v)
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `a` is preserved. -/
  a_eq : y.regs a = x.regs a
  /-- `b` is preserved. -/
  b_eq : y.regs b = x.regs b
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- Frontier advances by `2 + numDigits (x.regs ell) (u + v)`. -/
  fr_eq : y.regs fr = x.regs fr + 2 + numDigits (x.regs ell) (u + v)
  /-- Memory outside `[fr, fr + 2 + numDigits ℓ (u + v))` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + 2 + numDigits (x.regs ell) (u + v))

/-- Shared constant-register invariant preserved throughout `AddNum`'s loop. -/
private structure AddFixed (ℓ u v addrA addrB f₀ : ℕ) (t : Data 16) : Prop where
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
  m_eq : t.regs m = max (numDigits ℓ u) (numDigits ℓ v)

private structure AddInv (ℓ u v addrA addrB f₀ : ℕ) (m₀ : ℕ → ℕ)
    (j : ℕ) (t : Data 16) : Prop where
  fixed : AddFixed ℓ u v addrA addrB f₀ t
  carry_le : t.regs carry ≤ 1
  sign_eq : t.mem f₀ = 0
  dig_lt : ∀ i < j, t.mem (f₀ + 2 + i) < 2 ^ ℓ
  val_eq : Nat.ofDigits (2 ^ ℓ) (memSlice t.mem (f₀ + 2) j) + (2 ^ ℓ) ^ j * t.regs carry =
    Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take j) +
    Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) v).take j)
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + j)

private theorem exec_stepLoadA {w ℓ u v addrA addrB f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hu : HoldsNum m₀ addrA ℓ u) (hdisjA : addrA + 2 + numDigits ℓ u ≤ f₀)
    (hfit : Fits w (f₀ + 3 + max (numDigits ℓ u) (numDigits ℓ v)))
    {t : Data 16} (ht : AddInv ℓ u v addrA addrB f₀ m₀ (t.regs idx) t)
    (hf_cv : Fits w (t.regs carry + (Nat.digits (2 ^ ℓ) u).getD (t.regs idx) 0)) :
    ∃ s, ExecWithin w stepLoadA t s 5 ∧
      s.mem = t.mem ∧ AddFixed ℓ u v addrA addrB f₀ s ∧
      s.regs idx = t.regs idx ∧
      s.regs carry = t.regs carry + (Nat.digits (2 ^ ℓ) u).getD (t.regs idx) 0 := by
  set j := t.regs idx
  have hf := ht.fixed
  refine WP.exists_execWithin ?_
  unfold stepLoadA
  wram_exec [hf.da_eq, hf.pa_eq]
  · have hread : t.mem (addrA + 2 + j) = (Nat.digits (2 ^ ℓ) u).getD j 0 := by
      rw [ht.frame.eq_of_lt (by omega), hu.digit j hc, List.getD_eq_getElem _ _ hc]
    exact ⟨rfl, ⟨by wram_simp [hf.a_eq], by wram_simp [hf.b_eq], by wram_simp [hf.ell_eq],
      by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
      by wram_simp [hf.one_eq], by wram_simp [hf.base_eq], by wram_simp [hf.pa_eq],
      by wram_simp [hf.pb_eq], by wram_simp [hf.da_eq], by wram_simp [hf.db_eq],
      by wram_simp [hf.m_eq]⟩, by wram_simp; rfl, by wram_simp; exact congrArg _ hread⟩
  · have hdef : (Nat.digits (2 ^ ℓ) u).getD j 0 = 0 :=
      List.getD_eq_default _ _ (by dsimp only [numDigits] at hc; omega)
    exact ⟨rfl, ⟨by wram_simp [hf.a_eq], by wram_simp [hf.b_eq], by wram_simp [hf.ell_eq],
      by wram_simp [hf.out_eq], by wram_simp [hf.fr_eq], by wram_simp [hf.zero_eq],
      by wram_simp [hf.one_eq], by wram_simp [hf.base_eq], by wram_simp [hf.pa_eq],
      by wram_simp [hf.pb_eq], by wram_simp [hf.da_eq], by wram_simp [hf.db_eq],
      by wram_simp [hf.m_eq]⟩, by wram_simp; rfl, by wram_simp [hdef]⟩
  · have hread : t.mem (addrA + 2 + j) = (Nat.digits (2 ^ ℓ) u).getD j 0 := by
      rw [ht.frame.eq_of_lt (by omega), hu.digit j hc, List.getD_eq_getElem _ _ hc]
    -- Reduce the register/memory lookups in the `Fits` goal before rewriting `hread`.
    change Fits w (t.regs carry + t.mem (addrA + 2 + j))
    rw [hread]; exact hf_cv

private theorem exec_stepLoadB {w ℓ u v addrA addrB f₀ c₀ j : ℕ} {m₀ : ℕ → ℕ}
    (hv : HoldsNum m₀ addrB ℓ v) (hdisjB : addrB + 2 + numDigits ℓ v ≤ f₀)
    (hfit : Fits w (f₀ + 3 + max (numDigits ℓ u) (numDigits ℓ v)))
    {s : Data 16} (hsf : AddFixed ℓ u v addrA addrB f₀ s)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 + j))
    (hidx : s.regs idx = j) (hcar : s.regs carry = c₀)
    (hf_tot : Fits w (c₀ + (Nat.digits (2 ^ ℓ) v).getD j 0)) :
    ∃ r, ExecWithin w stepLoadB s r 5 ∧
      r.mem = s.mem ∧ AddFixed ℓ u v addrA addrB f₀ r ∧
      r.regs idx = j ∧
      r.regs tmp = c₀ + (Nat.digits (2 ^ ℓ) v).getD j 0 := by
  refine WP.exists_execWithin ?_
  unfold stepLoadB
  wram_exec [hsf.db_eq, hsf.pb_eq, hidx, hcar]
  · have hread : s.mem (addrB + 2 + j) = (Nat.digits (2 ^ ℓ) v).getD j 0 := by
      rw [hframe.eq_of_lt (by omega), hv.digit j hc, List.getD_eq_getElem _ _ hc]
    exact ⟨rfl, ⟨by wram_simp [hsf.a_eq], by wram_simp [hsf.b_eq], by wram_simp [hsf.ell_eq],
      by wram_simp [hsf.out_eq], by wram_simp [hsf.fr_eq], by wram_simp [hsf.zero_eq],
      by wram_simp [hsf.one_eq], by wram_simp [hsf.base_eq], by wram_simp [hsf.pa_eq],
      by wram_simp [hsf.pb_eq], by wram_simp [hsf.da_eq], by wram_simp [hsf.db_eq],
      by wram_simp [hsf.m_eq]⟩, by wram_simp [hidx], by wram_simp [hread]⟩
  · have hdef : (Nat.digits (2 ^ ℓ) v).getD j 0 = 0 :=
      List.getD_eq_default _ _ (by dsimp only [numDigits] at hc; omega)
    exact ⟨rfl, ⟨by wram_simp [hsf.a_eq], by wram_simp [hsf.b_eq], by wram_simp [hsf.ell_eq],
      by wram_simp [hsf.out_eq], by wram_simp [hsf.fr_eq], by wram_simp [hsf.zero_eq],
      by wram_simp [hsf.one_eq], by wram_simp [hsf.base_eq], by wram_simp [hsf.pa_eq],
      by wram_simp [hsf.pb_eq], by wram_simp [hsf.da_eq], by wram_simp [hsf.db_eq],
      by wram_simp [hsf.m_eq]⟩, by wram_simp [hidx], by wram_simp [hdef]⟩
  · have hread : s.mem (addrB + 2 + j) = (Nat.digits (2 ^ ℓ) v).getD j 0 := by
      rw [hframe.eq_of_lt (by omega), hv.digit j hc, List.getD_eq_getElem _ _ hc]
    rw [hread]; exact hf_tot

private theorem add_val_step_no_carry {B j c va vb prevU prevV prevOut : ℕ}
    (hprev : prevOut + B ^ j * c = prevU + prevV) :
    prevOut + B ^ j * (c + va + vb) + B ^ (j + 1) * 0 =
      (prevU + B ^ j * va) + (prevV + B ^ j * vb) := by
  nlinarith

private theorem add_val_step_carry {B j c va vb prevU prevV prevOut : ℕ}
    (hprev : prevOut + B ^ j * c = prevU + prevV) (hge : B ≤ c + va + vb) :
    prevOut + B ^ j * (c + va + vb - B) + B ^ (j + 1) * 1 =
      (prevU + B ^ j * va) + (prevV + B ^ j * vb) := by
  rw [Nat.mul_one, Nat.pow_succ]
  have hsp : (c + va + vb - B) + B = c + va + vb := by omega
  have hmul := congrArg (B ^ j * ·) hsp
  nlinarith

private theorem exec_stepStore {w ℓ u v addrA addrB f₀ c_old j : ℕ} {m₀ : ℕ → ℕ}
    (hf_pow : Fits w (2 ^ ℓ))
    (hfit : Fits w (f₀ + 3 + max (numDigits ℓ u) (numDigits ℓ v)))
    (hlt : j < max (numDigits ℓ u) (numDigits ℓ v))
    {r : Data 16} (hrf : AddFixed ℓ u v addrA addrB f₀ r)
    (hsign : r.mem f₀ = 0)
    (hdig : ∀ i < j, r.mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval : Nat.ofDigits (2 ^ ℓ) (memSlice r.mem (f₀ + 2) j) + (2 ^ ℓ) ^ j * c_old =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) u).take j) +
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) v).take j))
    (hframe : MemUnchangedOutside m₀ r.mem f₀ (f₀ + 2 + j))
    (hidx : r.regs idx = j)
    (htmp : r.regs tmp = c_old + (Nat.digits (2 ^ ℓ) u).getD j 0 +
      (Nat.digits (2 ^ ℓ) v).getD j 0)
    (hlt2 : r.regs tmp < 2 ^ ℓ + 2 ^ ℓ) :
    ∃ z, ExecWithin w stepStore r z 9 ∧
      AddInv ℓ u v addrA addrB f₀ m₀ (j + 1) z ∧ z.regs idx = j + 1 := by
  set tot := c_old + (Nat.digits (2 ^ ℓ) u).getD j 0 + (Nat.digits (2 ^ ℓ) v).getD j 0
  have hshl : 1 <<< ℓ = 2 ^ ℓ := by rw [Nat.shiftLeft_eq, one_mul]
  have hf_frj : Fits w (f₀ + 2 + j) := hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  have hf_sub : Fits w (tot - 2 ^ ℓ) := hf_pow.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold stepStore
  wram_exec [htmp, hrf.base_eq, hrf.fr_eq, hidx, hrf.one_eq, hrf.ell_eq,
    hshl, hf_pow, hf_frj, hf_j1, hf_sub]
  · refine ⟨⟨⟨by wram_simp [hrf.a_eq], by wram_simp [hrf.b_eq], by wram_simp [hrf.ell_eq],
      by wram_simp [hrf.out_eq], by wram_simp [hrf.fr_eq], by wram_simp [hrf.zero_eq],
      by wram_simp [hrf.one_eq], by wram_simp [hshl], by wram_simp [hrf.pa_eq],
      by wram_simp [hrf.pb_eq], by wram_simp [hrf.da_eq], by wram_simp [hrf.db_eq],
      by wram_simp [hrf.m_eq]⟩, by wram_simp, by wram_simp; exact hsign, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · intro i hi
      simp only [Data.set, Data.write]
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 2 + j by omega)]
        exact hdig i (by omega)
    · wram_simp
      rw [memSlice_update_end, Nat.ofDigits_append, Nat.ofDigits_singleton, length_memSlice,
        ofDigits_take_succ, ofDigits_take_succ]
      exact add_val_step_no_carry hval
    · wram_simp
      exact (hframe.mono le_rfl (by omega)).update (by omega) (by omega)
  · refine ⟨⟨⟨by wram_simp [hrf.a_eq], by wram_simp [hrf.b_eq], by wram_simp [hrf.ell_eq],
      by wram_simp [hrf.out_eq], by wram_simp [hrf.fr_eq], by wram_simp [hrf.zero_eq],
      by wram_simp [hrf.one_eq], by wram_simp [hshl], by wram_simp [hrf.pa_eq],
      by wram_simp [hrf.pb_eq], by wram_simp [hrf.da_eq], by wram_simp [hrf.db_eq],
      by wram_simp [hrf.m_eq]⟩, by wram_simp, by wram_simp; exact hsign, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · intro i hi
      simp only [Data.set, Data.write]
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; omega
      · rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 2 + j by omega)]
        exact hdig i (by omega)
    · wram_simp
      rw [memSlice_update_end, Nat.ofDigits_append, Nat.ofDigits_singleton, length_memSlice,
        ofDigits_take_succ, ofDigits_take_succ]
      exact add_val_step_carry hval (not_lt.mp hc)
    · wram_simp
      exact (hframe.mono le_rfl (by omega)).update (by omega) (by omega)

private theorem add_body_step {w ℓ u v addrA addrB f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (hu : HoldsNum m₀ addrA ℓ u) (hv : HoldsNum m₀ addrB ℓ v)
    (hdisjA : addrA + 2 + numDigits ℓ u ≤ f₀)
    (hdisjB : addrB + 2 + numDigits ℓ v ≤ f₀)
    (hfit : Fits w (f₀ + 3 + max (numDigits ℓ u) (numDigits ℓ v)))
    {t : Data 16} (ht : AddInv ℓ u v addrA addrB f₀ m₀ (t.regs idx) t)
    (hlt : t.regs idx < max (numDigits ℓ u) (numDigits ℓ v)) :
    ∃ z, ExecWithin w body t z 19 ∧
      AddInv ℓ u v addrA addrB f₀ m₀ (t.regs idx + 1) z ∧ z.regs idx = t.regs idx + 1 := by
  have hB := one_lt_two_pow_of_pos hℓ
  have h2pow := two_mul_pow_le_of_fits hf_pow
  have hva_lt : (Nat.digits (2 ^ ℓ) u).getD (t.regs idx) 0 < 2 ^ ℓ := by
    by_cases hj : t.regs idx < (Nat.digits (2 ^ ℓ) u).length
    · rw [List.getD_eq_getElem _ _ hj]; exact Nat.digits_lt_base hB (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hvb_lt : (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0 < 2 ^ ℓ := by
    by_cases hj : t.regs idx < (Nat.digits (2 ^ ℓ) v).length
    · rw [List.getD_eq_getElem _ _ hj]; exact Nat.digits_lt_base hB (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hcle := ht.carry_le
  have hf_tot : Fits w (t.regs carry + (Nat.digits (2 ^ ℓ) u).getD (t.regs idx) 0 +
      (Nat.digits (2 ^ ℓ) v).getD (t.regs idx) 0) := by unfold Fits; omega
  obtain ⟨s, hs, hsm, hsf, hsidx, hscar⟩ :=
    exec_stepLoadA hu hdisjA hfit ht (hf_tot.of_le (by omega))
  obtain ⟨r, hr, hrm, hrf, hridx, hrtmp⟩ :=
    exec_stepLoadB hv hdisjB hfit hsf (hsm ▸ ht.frame) hsidx hscar hf_tot
  have hrm_t : r.mem = t.mem := hrm.trans hsm
  obtain ⟨z, hz, hinv, hidx⟩ := exec_stepStore hf_pow hfit hlt hrf (hrm_t ▸ ht.sign_eq)
    (fun i hi => by rw [hrm_t]; exact ht.dig_lt i hi) (hrm_t ▸ ht.val_eq) (hrm_t ▸ ht.frame)
    hridx hrtmp (by rw [hrtmp]; omega)
  exact ⟨z, (hs.seq (hr.seq hz)).mono (by omega), hinv, hidx⟩

private theorem add_finish_carry {ℓ u v : ℕ} {x z : Data 16}
    (hℓ : 1 ≤ ℓ) (hz : AddInv ℓ u v (x.regs a) (x.regs b) (x.regs fr) x.mem
      (max (numDigits ℓ u) (numDigits ℓ v)) z)
    (hval_m : Nat.ofDigits (2 ^ ℓ) (memSlice z.mem (x.regs fr + 2)
      (max (numDigits ℓ u) (numDigits ℓ v))) +
      (2 ^ ℓ) ^ max (numDigits ℓ u) (numDigits ℓ v) * z.regs carry = u + v)
    (hc : 0 < z.regs carry) :
    numDigits ℓ (u + v) = max (numDigits ℓ u) (numDigits ℓ v) + 1 := by
  set m₀ := max (numDigits ℓ u) (numDigits ℓ v)
  have hc1 : z.regs carry = 1 := by have := hz.carry_le; omega
  have hge : (2 ^ ℓ) ^ m₀ ≤ u + v := by rw [← hval_m, hc1, Nat.mul_one]; omega
  have hle := numDigits_add_le (ℓ := ℓ) (x := u) (y := v) hℓ
  have hgt : m₀ < numDigits ℓ (u + v) := by
    by_contra hnot; push Not at hnot
    have hlt2 := (lt_base_pow_numDigits (ℓ := ℓ) (x := u + v) hℓ).trans_le
      (Nat.pow_le_pow_right Nat.one_le_two_pow hnot)
    omega
  omega

private theorem add_finish_nocarry_last {ℓ u v f₀ : ℕ} {mem : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hdig : ∀ i < max (numDigits ℓ u) (numDigits ℓ v), mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval0 : Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) (max (numDigits ℓ u) (numDigits ℓ v))) =
      u + v)
    (hmpos : 0 < max (numDigits ℓ u) (numDigits ℓ v)) :
    mem (f₀ + 2 + (max (numDigits ℓ u) (numDigits ℓ v) - 1)) ≠ 0 := by
  set m₀ := max (numDigits ℓ u) (numDigits ℓ v)
  intro hzero
  have hB := one_lt_two_pow_of_pos hℓ
  have hge : (2 ^ ℓ) ^ (m₀ - 1) ≤ u + v := by
    by_cases hdu : numDigits ℓ u = m₀
    · have hu_ne : u ≠ 0 := fun h0 => by rw [h0, numDigits_zero] at hdu; omega
      have := base_pow_pred_numDigits_le (ℓ := ℓ) hu_ne
      rw [hdu] at this; omega
    · have hdv : numDigits ℓ v = m₀ := by omega
      have hv_ne : v ≠ 0 := fun h0 => by rw [h0, numDigits_zero] at hdv; omega
      have := base_pow_pred_numDigits_le (ℓ := ℓ) hv_ne
      rw [hdv] at this; omega
  have hsplit : memSlice mem (f₀ + 2) m₀ =
      memSlice mem (f₀ + 2) (m₀ - 1) ++ [mem (f₀ + 2 + (m₀ - 1))] := by
    rw [← memSlice_succ, Nat.sub_add_cancel hmpos]
  rw [hsplit, hzero, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.mul_zero,
    Nat.add_zero] at hval0
  have hlt := Nat.ofDigits_lt_base_pow_length hB (l := memSlice mem (f₀ + 2) (m₀ - 1))
    (fun d hd => by
      rw [memSlice, List.mem_map] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      rw [List.mem_range] at hi
      exact hdig i (by omega))
  rw [length_memSlice, hval0] at hlt
  omega

/-- Helper: `HoldsNum` after writing the carry digit `1` and length `m₀ + 1` in `add_finish`. -/
private theorem add_finish_holds_carry {ℓ u v f₀ : ℕ} {mem : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hsign : mem f₀ = 0)
    (hdig : ∀ i < max (numDigits ℓ u) (numDigits ℓ v), mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval_m : Nat.ofDigits (2 ^ ℓ) (memSlice mem (f₀ + 2) (max (numDigits ℓ u) (numDigits ℓ v))) +
      (2 ^ ℓ) ^ max (numDigits ℓ u) (numDigits ℓ v) * 1 = u + v) :
    let m₀ := max (numDigits ℓ u) (numDigits ℓ v)
    HoldsNum (Function.update (Function.update mem (f₀ + 2 + m₀) 1) (f₀ + 1) (m₀ + 1)) f₀ ℓ
      (u + v) := by
  intro m₀
  have hB := one_lt_two_pow_of_pos hℓ
  refine holdsNum_of_memSlice (k := m₀ + 1) hℓ
    (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hsign)
    (Function.update_self _ _ _) ?_ ?_ ?_
  · intro i hi
    rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 1 by omega)]
    by_cases hij : i = m₀
    · subst hij; rw [Function.update_self]; exact hB
    · rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 2 + m₀ by omega)]; exact hdig i (by omega)
  · intro _
    rw [Nat.add_sub_cancel, Function.update_of_ne (show f₀ + 2 + m₀ ≠ f₀ + 1 by omega),
      Function.update_self]; omega
  · rw [memSlice_update_outside _ _ _ _ _ (by omega), memSlice_update_end,
      Nat.ofDigits_append, Nat.ofDigits_singleton, length_memSlice, ← hval_m, Nat.mul_one]

/-- Helper: `HoldsNum` after writing length `m₀` (no top carry) in `add_finish`. -/
private theorem add_finish_holds_nocarry {ℓ u v f₀ : ℕ} {mem : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hsign : mem f₀ = 0)
    (hdig : ∀ i < max (numDigits ℓ u) (numDigits ℓ v), mem (f₀ + 2 + i) < 2 ^ ℓ)
    (hval0 : Nat.ofDigits (2 ^ ℓ)
      (memSlice mem (f₀ + 2) (max (numDigits ℓ u) (numDigits ℓ v))) = u + v) :
    let m₀ := max (numDigits ℓ u) (numDigits ℓ v)
    HoldsNum (Function.update mem (f₀ + 1) m₀) f₀ ℓ (u + v) := by
  intro m₀
  refine holdsNum_of_memSlice (k := m₀) hℓ
    (by rw [Function.update_of_ne (by omega)]; exact hsign) (Function.update_self _ _ _) ?_ ?_ ?_
  · intro i hi
    rw [Function.update_of_ne (show f₀ + 2 + i ≠ f₀ + 1 by omega)]; exact hdig i hi
  · intro hmpos
    rw [Function.update_of_ne (show f₀ + 2 + (m₀ - 1) ≠ f₀ + 1 by omega)]
    exact add_finish_nocarry_last hℓ hdig hval0 hmpos
  · rw [memSlice_update_outside _ _ _ _ _ (by omega)]; exact hval0

private theorem add_finish {w u v : ℕ} {x z : Data 16}
    (hℓ : 1 ≤ x.regs ell)
    (hfit : Fits w (x.regs fr + 3 + max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v)))
    (hz : AddInv (x.regs ell) u v (x.regs a) (x.regs b) (x.regs fr) x.mem
      (max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v)) z) :
    ∃ y, ExecWithin w finishCode z y 9 ∧ Spec x y u v := by
  set ℓ := x.regs ell; set f₀ := x.regs fr; set m₀ := max (numDigits ℓ u) (numDigits ℓ v)
  have hf := hz.fixed
  have hval_m : Nat.ofDigits (2 ^ ℓ) (memSlice z.mem (f₀ + 2) m₀) +
      (2 ^ ℓ) ^ m₀ * z.regs carry = u + v := by
    have hv := hz.val_eq
    rw [List.take_of_length_le (show (Nat.digits (2 ^ ℓ) u).length ≤ m₀ from le_max_left _ _),
      List.take_of_length_le (show (Nat.digits (2 ^ ℓ) v).length ≤ m₀ from le_max_right _ _),
      Nat.ofDigits_digits, Nat.ofDigits_digits] at hv
    exact hv
  have hf_fm : Fits w (f₀ + 2 + m₀) := hfit.of_le (by omega)
  have hf_m1 : Fits w (m₀ + 1) := hfit.of_le (by omega)
  have hf_f1 : Fits w (f₀ + 1) := hfit.of_le (by omega)
  have hf_fr_m1 : Fits w (f₀ + 2 + (m₀ + 1)) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold finishCode
  wram_exec [hf.zero_eq, hf.fr_eq, hf.m_eq, hf.one_eq, hf.out_eq, hf_fm, hf_m1, hf_f1, hf_fr_m1]
  · have hc1 : z.regs carry = 1 := by have := hz.carry_le; omega
    have hnd : numDigits ℓ (u + v) = m₀ + 1 := add_finish_carry hℓ hz hval_m hc
    have hholds := add_finish_holds_carry hℓ hz.sign_eq hz.dig_lt (hc1 ▸ hval_m)
    refine ⟨by simpa only [Data.set, Data.write] using hholds,
      by wram_simp [hf.out_eq]; rfl, by wram_simp [hf.a_eq], by wram_simp [hf.b_eq],
      by wram_simp [hf.ell_eq]; rfl, by wram_simp; exact congrArg (f₀ + 2 + ·) hnd.symm, ?_⟩
    wram_simp; rw [show numDigits (x.regs ell) (u + v) = m₀ + 1 from hnd]
    exact ((hz.frame.mono le_rfl (show f₀ + 2 + m₀ ≤ f₀ + 2 + (m₀ + 1) by omega)).update
      (show f₀ ≤ f₀ + 2 + m₀ by omega) (show f₀ + 2 + m₀ < f₀ + 2 + (m₀ + 1) by omega)).update
      (show f₀ ≤ f₀ + 1 by omega) (show f₀ + 1 < f₀ + 2 + (m₀ + 1) by omega)
  · have hc0 : z.regs carry = 0 := by omega
    have hval0 : Nat.ofDigits (2 ^ ℓ) (memSlice z.mem (f₀ + 2) m₀) = u + v := by
      simpa only [hc0, Nat.mul_zero, Nat.add_zero] using hval_m
    have hholds := add_finish_holds_nocarry hℓ hz.sign_eq hz.dig_lt hval0
    have hnd : numDigits ℓ (u + v) = m₀ := by
      have := hholds.len; rw [Function.update_self] at this; exact this.symm
    refine ⟨by simpa only [Data.set, Data.write] using hholds,
      by wram_simp [hf.out_eq]; rfl, by wram_simp [hf.a_eq], by wram_simp [hf.b_eq],
      by wram_simp [hf.ell_eq]; rfl, by wram_simp; exact congrArg (f₀ + 2 + ·) hnd.symm, ?_⟩
    wram_simp; rw [show numDigits (x.regs ell) (u + v) = m₀ from hnd]
    exact hz.frame.update (show f₀ ≤ f₀ + 1 by omega) (show f₀ + 1 < f₀ + 2 + m₀ by omega)

private theorem exec_loopAndFinish {w u v : ℕ} {x s : Data 16}
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hu : HoldsNum x.mem (x.regs a) (x.regs ell) u)
    (hv : HoldsNum x.mem (x.regs b) (x.regs ell) v)
    (hdisjA : x.regs a + 2 + numDigits (x.regs ell) u ≤ x.regs fr)
    (hdisjB : x.regs b + 2 + numDigits (x.regs ell) v ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + 3 + max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v)))
    (hinv0 : AddInv (x.regs ell) u v (x.regs a) (x.regs b) (x.regs fr) x.mem 0 s)
    (hidx0 : s.regs idx = 0) :
    ∃ y, ExecWithin w loopAndFinish s y
        (21 * max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v) + 11) ∧
      Spec x y u v := by
  have hloop := ExecWithin.loop_count (w := w)
    (N := max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v)) (T := 19)
    (index := idx) (limit := m) (body := body)
    (AddInv (x.regs ell) u v (x.regs a) (x.regs b) (x.regs fr) x.mem)
    (fun _ ht => ht.fixed.m_eq)
    (fun t ht hlt => add_body_step hℓ hf_pow hu hv hdisjA hdisjB hfit ht hlt)
    (by rw [hidx0]; exact Nat.zero_le _) (hidx0 ▸ hinv0)
  obtain ⟨z, hz, hPz, _⟩ := hloop
  rw [hidx0, Nat.sub_zero] at hz
  obtain ⟨y, hy, hys⟩ := add_finish hℓ hfit hPz
  exact ⟨y, (hz.seq hy).mono (by omega), hys⟩

/-- `AddNum.program` adds two held nonnegative base-`2 ^ ℓ` numbers at the frontier in
`21 * max (numDigits ℓ u) (numDigits ℓ v) + 30` instructions. -/
theorem exec {w u v : ℕ} (x : Data 16)
    (hℓ : 1 ≤ x.regs ell) (hf_pow : Fits w (2 ^ x.regs ell))
    (hu : HoldsNum x.mem (x.regs a) (x.regs ell) u)
    (hv : HoldsNum x.mem (x.regs b) (x.regs ell) v)
    (hdisjA : x.regs a + 2 + numDigits (x.regs ell) u ≤ x.regs fr)
    (hdisjB : x.regs b + 2 + numDigits (x.regs ell) v ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + 3 + max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v))) :
    ∃ y, ExecWithin w program x y
        (21 * max (numDigits (x.regs ell) u) (numDigits (x.regs ell) v) + 30) ∧
      Spec x y u v := by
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
  · refine WP.name fun s hs => WP.of_spec
      (exec_loopAndFinish hℓ hf_pow hu hv hdisjA hdisjB hfit (s := s) ?_ (by rw [hs]; wram_simp))
      fun y hy => ⟨by omega, hy⟩
    rw [hs]
    refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hshl], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [max_eq_right hc.le]⟩, by wram_simp,
      by wram_simp, fun _ hi => by omega,
      by wram_simp [memSlice_zero, List.take_zero, Nat.ofDigits_nil, Nat.mul_zero], ?_⟩
    wram_simp
    exact (MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
      (by omega) (by omega)
  · refine WP.name fun s hs => WP.of_spec
      (exec_loopAndFinish hℓ hf_pow hu hv hdisjA hdisjB hfit (s := s) ?_ (by rw [hs]; wram_simp))
      fun y hy => ⟨by omega, hy⟩
    rw [hs]
    refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hshl], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [max_eq_left (not_lt.mp hc)]⟩, by wram_simp,
      by wram_simp, fun _ hi => by omega,
      by wram_simp [memSlice_zero, List.take_zero, Nat.ofDigits_nil, Nat.mul_zero], ?_⟩
    wram_simp
    exact (MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
      (by omega) (by omega)

end AddNum

end Papers.arxiv_2608_30945.RAM.Lib
