/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_30945.RAM.Lib.NumAdd

/-!
# Multiword base conversion on the word RAM

This file implements `ConvertInt`, a structured word-RAM routine converting a signed integer held in
base `2 ^ ℓ` (`MinCostFlow.encodeInt ℓ z`) into base `2 ^ ℓ'` (`MinCostFlow.encodeInt ℓ' z`) at the
frontier in time `17 * intDigits ℓ z + 8 * intDigits ℓ' z + 15`.

The algorithm streams the base-`2 ^ ℓ` digits of `|z|` through a bit buffer `(buf, bits)` with
`bits < ℓ'` and `buf < 2 ^ bits`. Each of the lower `d - 1` digits either merges into the buffer
(when `bits + ℓ < ℓ'`) or emits one combined digit followed by draining any full `ℓ'`-bit chunks.
The final nonzero digit `digits[d - 1]` emits one combined digit and drains until `0`, guaranteeing
a nonzero top output digit without any trailing-zero stripping pass.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

namespace ConvertInt

/-- Input: address of the signed base-`2 ^ ℓ` integer (preserved). -/
abbrev src : Fin 20 := 0
/-- Input: source limb width `ℓ` (preserved). -/
abbrev ellIn : Fin 20 := 1
/-- Input: target limb width `ℓ'` (preserved). -/
abbrev ellOut : Fin 20 := 2
/-- Input/output: memory frontier (advanced by `2 + intDigits ℓ' z`). -/
abbrev fr : Fin 20 := 3
/-- Output: address of the written base-`2 ^ ℓ'` integer (`x.regs fr`). -/
abbrev outAddr : Fin 20 := 4
/-- Scratch: constant `0`. -/
abbrev zero : Fin 20 := 5
/-- Scratch: constant `1`. -/
abbrev one : Fin 20 := 6
/-- Scratch: bitmask `2 ^ ℓ' - 1`. -/
abbrev maskOut : Fin 20 := 7
/-- Scratch: `ℓ' - 1` (loop threshold for `ℓ' ≤ rem`). -/
abbrev ellOutPred : Fin 20 := 8
/-- Scratch: source digit count `d = intDigits ℓ z`. -/
abbrev inLen : Fin 20 := 9
/-- Scratch: `d - 1`, number of lower input digits processed in the outer loop. -/
abbrev inLimit : Fin 20 := 10
/-- Scratch: outer loop index `i` over lower input digits. -/
abbrev inIdx : Fin 20 := 11
/-- Scratch: number of base-`2 ^ ℓ'` digits emitted so far. -/
abbrev outCount : Fin 20 := 12
/-- Scratch: buffered low bits (`< 2 ^ bits`). -/
abbrev buf : Fin 20 := 13
/-- Scratch: number of valid bits in `buf` (`< ℓ'`). -/
abbrev bits : Fin 20 := 14
/-- Scratch: current input digit and remaining unemitted bits. -/
abbrev cur : Fin 20 := 15
/-- Scratch: remaining bit count in `cur` (or `bits + ℓ`). -/
abbrev rem : Fin 20 := 16
/-- Scratch: bits needed to complete the next output digit (`ℓ' - bits`). -/
abbrev need : Fin 20 := 17
/-- Scratch temporary register 1. -/
abbrev tmp1 : Fin 20 := 18
/-- Scratch temporary register 2. -/
abbrev tmp2 : Fin 20 := 19

/-- Inner drain loop body while `ℓ' - 1 < rem`: emit one base-`2 ^ ℓ'` digit from `cur`. -/
def drainMidBody : Code .standard 20 := ram[
  tmp1 ← cur &&& maskOut;
  *fr ← tmp1;
  fr ← fr + one;
  outCount ← outCount + one;
  cur ← cur >>> ellOut;
  rem ← rem - ellOut
]

/-- Merge `cur` into `buf` when `bits + ℓ < ℓ'` (no output digit emitted). -/
def stepMerge : Code .standard 20 := ram[
  tmp1 ← cur <<< bits;
  buf ← buf + tmp1;
  bits ← rem
]

/-- Emit one combined digit from `(buf, cur)` and drain remaining full `ℓ'`-bit chunks. -/
def stepEmit : Code .standard 20 := ram[
  need ← ellOut - bits;
  tmp1 ← one <<< need;
  tmp1 ← tmp1 - one;
  tmp2 ← cur &&& tmp1;
  tmp2 ← tmp2 <<< bits;
  tmp2 ← buf + tmp2;
  *fr ← tmp2;
  fr ← fr + one;
  outCount ← outCount + one;
  cur ← cur >>> need;
  rem ← ellIn - need;
  while ellOutPred < rem do [ ⟪drainMidBody⟫ ];
  buf ← cur;
  bits ← rem
]

/-- Outer loop body processing lower input digit `i < d - 1`. -/
def outerBody : Code .standard 20 := ram[
  tmp1 ← src + inIdx;
  tmp1 ← tmp1 + one;
  tmp1 ← tmp1 + one;
  cur ← *tmp1;
  rem ← bits + ellIn;
  if rem < ellOut then [ ⟪stepMerge⟫ ] else [ ⟪stepEmit⟫ ];
  inIdx ← inIdx + one
]

/-- Final drain loop body while `0 < cur`: emit remaining base-`2 ^ ℓ'` digits. -/
def drainFinalBody : Code .standard 20 := ram[
  tmp1 ← cur &&& maskOut;
  *fr ← tmp1;
  fr ← fr + one;
  outCount ← outCount + one;
  cur ← cur >>> ellOut
]

/-- Process the final nonzero input digit `digits[d - 1]` and drain until `0`. -/
def stepFinal : Code .standard 20 := ram[
  tmp1 ← src + inLimit;
  tmp1 ← tmp1 + one;
  tmp1 ← tmp1 + one;
  cur ← *tmp1;
  need ← ellOut - bits;
  tmp1 ← one <<< need;
  tmp1 ← tmp1 - one;
  tmp2 ← cur &&& tmp1;
  tmp2 ← tmp2 <<< bits;
  tmp2 ← buf + tmp2;
  *fr ← tmp2;
  fr ← fr + one;
  outCount ← outCount + one;
  cur ← cur >>> need;
  while zero < cur do [ ⟪drainFinalBody⟫ ]
]

/-- Nonzero conversion body (`0 < intDigits ℓ z`). -/
def convertNonzero : Code .standard 20 := ram[
  tmp1 ← *src;
  *outAddr ← tmp1;
  fr ← fr + one;
  fr ← fr + one;
  inLimit ← inLen - one;
  inIdx ← #0;
  outCount ← #0;
  buf ← #0;
  bits ← #0;
  while inIdx < inLimit do [ ⟪outerBody⟫ ];
  ⟪stepFinal⟫;
  tmp1 ← outAddr + one;
  *tmp1 ← outCount
]

/-- Zero conversion body (`intDigits ℓ z = 0`): write `[0, 0]` and advance `fr` by `2`. -/
def convertZero : Code .standard 20 := ram[
  *fr ← zero;
  fr ← fr + one;
  *fr ← zero;
  fr ← fr + one
]

/-- Convert a signed integer held at `src` in base `2 ^ ellIn` to base `2 ^ ellOut` at `fr`. -/
def program : Code .standard 20 := ram[
  outAddr ← fr;
  zero ← #0;
  one ← #1;
  maskOut ← one <<< ellOut;
  maskOut ← maskOut - one;
  ellOutPred ← ellOut - one;
  tmp1 ← src + one;
  inLen ← *tmp1;
  if zero < inLen then [ ⟪convertNonzero⟫ ] else [ ⟪convertZero⟫ ]
]

/-- `ConvertInt.program` uses no randomness. -/
theorem isRandFree : program.IsRandFree := by
  unfold program convertNonzero convertZero stepFinal drainFinalBody outerBody stepEmit
    stepMerge drainMidBody
  decide

/-- Postcondition of `ConvertInt.program`. -/
structure Spec (x y : Data 20) (z : ℤ) : Prop where
  /-- Memory at `x.regs fr` holds `MinCostFlow.encodeInt (x.regs ellOut) z`. -/
  holds : HoldsInt y.mem (x.regs fr) (x.regs ellOut) z
  /-- `outAddr` returns the starting address `x.regs fr`. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `src` is preserved. -/
  src_eq : y.regs src = x.regs src
  /-- `ellIn` is preserved. -/
  ellIn_eq : y.regs ellIn = x.regs ellIn
  /-- `ellOut` is preserved. -/
  ellOut_eq : y.regs ellOut = x.regs ellOut
  /-- `fr` advances by `2 + intDigits (x.regs ellOut) z`. -/
  fr_eq : y.regs fr = x.regs fr + 2 + intDigits (x.regs ellOut) z
  /-- Memory outside `[x.regs fr, x.regs fr + 2 + intDigits (x.regs ellOut) z)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + 2 + intDigits (x.regs ellOut) z)

/-- `ZeroAbove` at the frontier is preserved across `ConvertInt`. -/
theorem Spec.zeroAbove {x y : Data 20} {z : ℤ} (hs : Spec x y z)
    (hz : ZeroAbove x.mem (x.regs fr)) : ZeroAbove y.mem (y.regs fr) := by
  rw [hs.fr_eq]
  exact hz.of_frontier_step hs.frame (by omega)

/-! ### Arithmetic and digit helpers -/

/-- If `Fits w (2 ^ k)`, then `k < w`. -/
private theorem lt_word_of_fits_two_pow {w k : ℕ} (hf : Fits w (2 ^ k)) : k < w := by
  by_contra hge
  push Not at hge
  have : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
  exact absurd hf (by unfold Fits; omega)

/-- Any sum of two numbers strictly less than `w` fits in a `w`-bit word. -/
private theorem fits_add_of_lt_word {w a b : ℕ} (ha : a < w) (hb : b < w) : Fits w (a + b) := by
  unfold Fits
  have h2w : ∀ n, 1 ≤ n → 2 * (n - 1) < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · decide
      · have := ih (by omega)
        rw [Nat.pow_succ]
        omega
  have hw : 1 ≤ w := by omega
  have := h2w w hw
  omega

/-- Packing `buf < 2 ^ bits` and `lo < 2 ^ need` fits strictly below `2 ^ ℓ'` when
`bits + need ≤ ℓ'`. -/
private theorem pack_lt_two_pow {buf lo bits need ℓ' : ℕ} (hbuf : buf < 2 ^ bits)
    (hlo : lo < 2 ^ need) (hsum : bits + need ≤ ℓ') :
    buf + lo * 2 ^ bits < 2 ^ ℓ' := by
  have h1 : buf + lo * 2 ^ bits < (lo + 1) * 2 ^ bits := by
    have hmul : (lo + 1) * 2 ^ bits = 2 ^ bits + lo * 2 ^ bits := by ring
    omega
  have h2 : (lo + 1) * 2 ^ bits ≤ 2 ^ need * 2 ^ bits := Nat.mul_le_mul_right _ hlo
  rw [← Nat.pow_add] at h2
  have h3 : 2 ^ (need + bits) ≤ 2 ^ ℓ' := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Algebraic step for splitting `a` into its low `need` bits and high `a / 2 ^ need` bits. -/
private theorem emit_val_eq {ℓ' k buf a bits need : ℕ} (hsum : bits + need = ℓ') :
    (2 ^ ℓ') ^ k * (buf + a % 2 ^ need * 2 ^ bits) + (2 ^ ℓ') ^ (k + 1) * (a / 2 ^ need) =
      (2 ^ ℓ') ^ k * buf + (2 ^ ℓ') ^ k * 2 ^ bits * a := by
  have hpow : 2 ^ ℓ' = 2 ^ bits * 2 ^ need := by rw [← hsum, Nat.pow_add]
  have hdiv : a % 2 ^ need + 2 ^ need * (a / 2 ^ need) = a := Nat.mod_add_div a (2 ^ need)
  rw [Nat.pow_succ]
  calc (2 ^ ℓ') ^ k * (buf + a % 2 ^ need * 2 ^ bits) +
        (2 ^ ℓ') ^ k * 2 ^ ℓ' * (a / 2 ^ need)
      = (2 ^ ℓ') ^ k * (buf + a % 2 ^ need * 2 ^ bits) +
        (2 ^ ℓ') ^ k * (2 ^ bits * 2 ^ need) * (a / 2 ^ need) := by rw [hpow]
    _ = (2 ^ ℓ') ^ k * buf +
        (2 ^ ℓ') ^ k * 2 ^ bits * (a % 2 ^ need + 2 ^ need * (a / 2 ^ need)) := by ring
    _ = (2 ^ ℓ') ^ k * buf + (2 ^ ℓ') ^ k * 2 ^ bits * a := by rw [hdiv]

/-- For nonzero `n`, `(numDigits ℓ n - 1) * ℓ < numDigits ℓ' n * ℓ'`. -/
private theorem pred_in_bits_lt_out_bits {ℓ ℓ' n : ℕ} (hℓ' : 1 ≤ ℓ') (hn : n ≠ 0) :
    (numDigits ℓ n - 1) * ℓ < numDigits ℓ' n * ℓ' := by
  have hlo : (2 ^ ℓ) ^ (numDigits ℓ n - 1) ≤ n := base_pow_pred_numDigits_le (ℓ := ℓ) hn
  have hhi : n < (2 ^ ℓ') ^ numDigits ℓ' n := lt_base_pow_numDigits (x := n) hℓ'
  have hlt : 2 ^ ((numDigits ℓ n - 1) * ℓ) < 2 ^ (numDigits ℓ' n * ℓ') := by
    rw [Nat.mul_comm (numDigits ℓ n - 1), Nat.mul_comm (numDigits ℓ' n),
      Nat.pow_mul, Nat.pow_mul]
    exact lt_of_le_of_lt hlo hhi
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
  omega

/-! ### Invariant structures -/

/-- Registers that remain constant throughout the nonzero conversion of `z`. -/
private structure Fixed (s₀ ℓ ℓ' f₀ : ℕ) (z : ℤ) (t : Data 20) : Prop where
  src_eq : t.regs src = s₀
  ellIn_eq : t.regs ellIn = ℓ
  ellOut_eq : t.regs ellOut = ℓ'
  out_eq : t.regs outAddr = f₀
  zero_eq : t.regs zero = 0
  one_eq : t.regs one = 1
  maskOut_eq : t.regs maskOut = 2 ^ ℓ' - 1
  ellOutPred_eq : t.regs ellOutPred = ℓ' - 1
  inLen_eq : t.regs inLen = intDigits ℓ z
  inLimit_eq : t.regs inLimit = intDigits ℓ z - 1

/-- Invariant during `drainMidBody`: draining remaining `rem` bits of `cur` after emitting into
output prefix of length `k = t.regs outCount`. -/
private structure DrainMidInv (s₀ ℓ ℓ' f₀ : ℕ) (z : ℤ) (m₀ : ℕ → ℕ) (idx target : ℕ)
    (t : Data 20) : Prop where
  fixed : Fixed s₀ ℓ ℓ' f₀ z t
  inIdx_eq : t.regs inIdx = idx
  fr_eq : t.regs fr = f₀ + 2 + t.regs outCount
  cur_lt : t.regs cur < 2 ^ t.regs rem
  rem_le : t.regs rem ≤ ℓ
  bit_eq : t.regs outCount * ℓ' + t.regs rem = (idx + 1) * ℓ
  sign_eq : t.mem f₀ = if z < 0 then 1 else 0
  dig_lt : ∀ p < t.regs outCount, t.mem (f₀ + 2 + p) < 2 ^ ℓ'
  val_eq : Nat.ofDigits (2 ^ ℓ') (memSlice t.mem (f₀ + 2) (t.regs outCount)) +
      (2 ^ ℓ') ^ t.regs outCount * t.regs cur = target
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + intDigits ℓ' z)

/-- Outer loop invariant after processing `i = t.regs inIdx ≤ d - 1` lower input digits. -/
private structure OuterInv (s₀ ℓ ℓ' f₀ : ℕ) (z : ℤ) (m₀ : ℕ → ℕ) (t : Data 20) : Prop where
  fixed : Fixed s₀ ℓ ℓ' f₀ z t
  idx_le : t.regs inIdx ≤ intDigits ℓ z - 1
  fr_eq : t.regs fr = f₀ + 2 + t.regs outCount
  bits_lt : t.regs bits < ℓ'
  buf_lt : t.regs buf < 2 ^ t.regs bits
  bit_eq : t.regs outCount * ℓ' + t.regs bits = t.regs inIdx * ℓ
  sign_eq : t.mem f₀ = if z < 0 then 1 else 0
  dig_lt : ∀ p < t.regs outCount, t.mem (f₀ + 2 + p) < 2 ^ ℓ'
  val_eq : Nat.ofDigits (2 ^ ℓ') (memSlice t.mem (f₀ + 2) (t.regs outCount)) +
      (2 ^ ℓ') ^ t.regs outCount * t.regs buf =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) z.natAbs).take (t.regs inIdx))
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + intDigits ℓ' z)

/-- Invariant during `drainFinalBody`: draining `cur` into output digits of `z.natAbs`. -/
private structure DrainFinalInv (s₀ ℓ ℓ' f₀ : ℕ) (z : ℤ) (m₀ : ℕ → ℕ) (t : Data 20) : Prop where
  fixed : Fixed s₀ ℓ ℓ' f₀ z t
  out_pos : 0 < t.regs outCount
  fr_eq : t.regs fr = f₀ + 2 + t.regs outCount
  sign_eq : t.mem f₀ = if z < 0 then 1 else 0
  dig_lt : ∀ p < t.regs outCount, t.mem (f₀ + 2 + p) < 2 ^ ℓ'
  val_eq : Nat.ofDigits (2 ^ ℓ') (memSlice t.mem (f₀ + 2) (t.regs outCount)) +
      (2 ^ ℓ') ^ t.regs outCount * t.regs cur = z.natAbs
  top_nz : t.regs cur = 0 → t.mem (f₀ + 2 + (t.regs outCount - 1)) ≠ 0
  frame : MemUnchangedOutside m₀ t.mem f₀ (f₀ + 2 + intDigits ℓ' z)

/-! ### Subprogram proofs -/

/-- Updating digit `k` in `mem` with `d < 2 ^ ℓ'` preserves `dig_lt` up to `k + 1`. -/
private theorem dig_lt_update {f₀ k ℓ' d : ℕ} {mem : ℕ → ℕ}
    (hdig : ∀ p < k, mem (f₀ + 2 + p) < 2 ^ ℓ') (hd : d < 2 ^ ℓ') :
    ∀ p < k + 1, Function.update mem (f₀ + 2 + k) d (f₀ + 2 + p) < 2 ^ ℓ' := by
  intro p hp
  by_cases hpk : p = k
  · subst hpk; rw [Function.update_self]; exact hd
  · rw [Function.update_of_ne (by omega)]; exact hdig p (by omega)

/-- Output-digit bound during `drainMidBody` when `ℓ' ≤ rem`. -/
private theorem drainMid_outCount_lt {s₀ ℓ ℓ' f₀ idx target : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hz_ne : z.natAbs ≠ 0) (hidx : idx < intDigits ℓ z - 1)
    {s : Data 20} (hs : DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target s) (hle : ℓ' ≤ s.regs rem) :
    s.regs outCount < intDigits ℓ' z := by
  have hbits_lt := pred_in_bits_lt_out_bits (ℓ := ℓ) (ℓ' := ℓ') hℓ' hz_ne
  have h1 : (s.regs outCount + 1) * ℓ' ≤ (idx + 1) * ℓ := by
    have := hs.bit_eq; rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (idx + 1) * ℓ ≤ (numDigits ℓ z.natAbs - 1) * ℓ :=
    Nat.mul_le_mul_right ℓ (by have : intDigits ℓ z = numDigits ℓ z.natAbs := rfl; omega)
  have h3 : (s.regs outCount + 1) * ℓ' < intDigits ℓ' z * ℓ' :=
    lt_of_le_of_lt (h1.trans h2) hbits_lt
  have h4 : s.regs outCount * ℓ' < intDigits ℓ' z * ℓ' := by
    rw [Nat.add_mul, Nat.one_mul] at h3; omega
  exact Nat.lt_of_mul_lt_mul_right h4

/-- One step of `drainMidBody` when `ℓ' ≤ rem`. -/
private theorem drainMidBody_step {w s₀ ℓ ℓ' f₀ idx target : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz_ne : z.natAbs ≠ 0) (hidx : idx < intDigits ℓ z - 1)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target s) (hle : ℓ' ≤ s.regs rem) :
    ∃ t, ExecWithin w drainMidBody s t 6 ∧ DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target t ∧
      t.regs outCount = s.regs outCount + 1 ∧ t.regs rem = s.regs rem - ℓ' := by
  have hk_lt := drainMid_outCount_lt hℓ' hz_ne hidx hs hle
  have hf := hs.fixed
  have hand : s.regs cur &&& (2 ^ ℓ' - 1) = s.regs cur % 2 ^ ℓ' :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  have hshr : s.regs cur >>> ℓ' = s.regs cur / 2 ^ ℓ' := Nat.shiftRight_eq_div_pow _ _
  have hmod_lt : s.regs cur % 2 ^ ℓ' < 2 ^ ℓ' := Nat.mod_lt _ (Nat.two_pow_pos ℓ')
  have hf_mod : Fits w (s.regs cur % 2 ^ ℓ') := hf_pow'.of_le (by omega)
  have hf_fr1 : Fits w (f₀ + 2 + s.regs outCount + 1) := hfit.of_le (by omega)
  have hf_k1 : Fits w (s.regs outCount + 1) := hfit.of_le (by omega)
  have hcur_le : s.regs cur < 2 ^ ℓ :=
    lt_of_lt_of_le hs.cur_lt (Nat.pow_le_pow_right (by decide) hs.rem_le)
  have hf_div : Fits w (s.regs cur / 2 ^ ℓ') :=
    hf_pow.of_le (le_trans (Nat.div_le_self _ _) hcur_le.le)
  have hf_rem : Fits w (s.regs rem - ℓ') :=
    hf_pow.of_le (le_trans (Nat.sub_le _ _) (le_trans hs.rem_le (Nat.lt_two_pow_self.le)))
  refine WP.exists_execWithin ?_
  unfold drainMidBody
  wram_exec [hf.maskOut_eq, hf.one_eq, hf.ellOut_eq, hs.fr_eq, hand, hshr,
    hf_mod, hf_fr1, hf_k1, hf_div, hf_rem]
  refine ⟨⟨⟨by wram_simp [hf.src_eq], by wram_simp [hf.ellIn_eq], by wram_simp [hf.ellOut_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.zero_eq], by wram_simp [hf.one_eq],
    by wram_simp [hf.maskOut_eq], by wram_simp [hf.ellOutPred_eq], by wram_simp [hf.inLen_eq],
    by wram_simp [hf.inLimit_eq]⟩,
    by wram_simp [hs.inIdx_eq], by wram_simp; omega, ?_,
    by wram_simp; have := hs.rem_le; omega, ?_, by wram_simp; exact hs.sign_eq,
    by wram_simp; exact dig_lt_update hs.dig_lt hmod_lt, ?_,
    by wram_simp; exact hs.frame.update (by omega) (by omega)⟩, by wram_simp, by wram_simp⟩
  · wram_simp [hshr]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ℓ'), ← Nat.pow_add, Nat.sub_add_cancel hle]
    exact hs.cur_lt
  · wram_simp; have := hs.bit_eq; rw [Nat.add_mul, Nat.one_mul]; omega
  · wram_simp [hshr]
    rw [memSlice_update_end, Nat.ofDigits_append, Nat.ofDigits_singleton, length_memSlice,
      Nat.pow_succ]
    have hdiv := Nat.mod_add_div (s.regs cur) (2 ^ ℓ')
    have hmul : (2 ^ ℓ') ^ s.regs outCount * (s.regs cur % 2 ^ ℓ') +
        (2 ^ ℓ') ^ s.regs outCount * 2 ^ ℓ' * (s.regs cur / 2 ^ ℓ') =
        (2 ^ ℓ') ^ s.regs outCount * (s.regs cur % 2 ^ ℓ' + 2 ^ ℓ' * (s.regs cur / 2 ^ ℓ')) := by
      ring
    rw [Nat.add_assoc, hmul, hdiv, hs.val_eq]

/-- Full inner drain loop `while ellOutPred < rem do drainMidBody`, taking
`8 * (t.regs outCount - s.regs outCount) + 2` instructions. -/
private theorem exec_drainMid {w s₀ ℓ ℓ' f₀ idx target : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz_ne : z.natAbs ≠ 0) (hidx : idx < intDigits ℓ z - 1)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target s) :
    ∃ t, ExecWithin w (Code.loop (.lt ellOutPred rem) drainMidBody) s t
        (8 * (t.regs outCount - s.regs outCount) + 2) ∧
      DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target t ∧ t.regs rem < ℓ' ∧
      s.regs outCount ≤ t.regs outCount := by
  suffices ∀ R, ∀ {s : Data 20}, DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target s → s.regs rem = R →
      ∃ t, ExecWithin w (Code.loop (.lt ellOutPred rem) drainMidBody) s t
          (8 * (t.regs outCount - s.regs outCount) + 2) ∧
        DrainMidInv s₀ ℓ ℓ' f₀ z m₀ idx target t ∧ t.regs rem < ℓ' ∧
        s.regs outCount ≤ t.regs outCount from
    this (s.regs rem) hs rfl
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro s hs hR
    by_cases hlt : s.regs rem < ℓ'
    · have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := drainMidBody)
        (cond := .lt ellOutPred rem) (x := s)
        (by simp only [Cond.holds_lt, hs.fixed.ellOutPred_eq]; omega)
      exact ⟨s, hexit.mono (by omega), hs, hlt, le_rfl⟩
    · have hle : ℓ' ≤ s.regs rem := not_lt.mp hlt
      have hcond : (Cond.lt ellOutPred rem).Holds s := by
        simp only [Cond.holds_lt, hs.fixed.ellOutPred_eq]; omega
      obtain ⟨u, hu_exec, hu_inv, hu_k, hu_rem⟩ :=
        drainMidBody_step hℓ' hf_pow hf_pow' hz_ne hidx hfit hs hle
      obtain ⟨t, ht_exec, ht_inv, ht_rem, ht_k⟩ := ih (u.regs rem) (by omega) hu_inv rfl
      exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono (by omega),
        ht_inv, ht_rem, by omega⟩

/-- Execution of `stepMerge` when `bits + ℓ < ℓ'`. -/
private theorem exec_stepMerge {w s₀ ℓ ℓ' f₀ i : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow' : Fits w (2 ^ ℓ'))
    (hi : i < intDigits ℓ z - 1)
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s)
    (hidx : s.regs inIdx = i)
    (hcur : s.regs cur = (Nat.digits (2 ^ ℓ) z.natAbs)[i]'(by
      have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega))
    (hrem : s.regs rem = s.regs bits + ℓ) (hmerge : s.regs bits + ℓ < ℓ') :
    ∃ t, ExecWithin w stepMerge s t 3 ∧
      OuterInv s₀ ℓ ℓ' f₀ z m₀ (t.set inIdx (i + 1)) ∧
      t.regs inIdx = i ∧ t.regs outCount = s.regs outCount := by
  have hshl : s.regs cur <<< s.regs bits = s.regs cur * 2 ^ s.regs bits := Nat.shiftLeft_eq _ _
  have hcur_lt : s.regs cur < 2 ^ ℓ := by
    rw [hcur]; exact Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem _)
  have hpack :=
    pack_lt_two_pow hs.buf_lt hcur_lt (show s.regs bits + ℓ ≤ s.regs bits + ℓ from le_rfl)
  have hpack' : s.regs buf + s.regs cur * 2 ^ s.regs bits < 2 ^ ℓ' :=
    lt_of_lt_of_le hpack (Nat.pow_le_pow_right (by decide) hmerge.le)
  have hf_shl : Fits w (s.regs cur * 2 ^ s.regs bits) := hf_pow'.of_le (by omega)
  have hf_add : Fits w (s.regs buf + s.regs cur * 2 ^ s.regs bits) := hf_pow'.of_le (by omega)
  have hf := hs.fixed
  refine WP.exists_execWithin ?_
  unfold stepMerge
  wram_exec [hshl, hf_shl, hf_add]
  refine ⟨⟨⟨by wram_simp [hf.src_eq], by wram_simp [hf.ellIn_eq], by wram_simp [hf.ellOut_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.zero_eq], by wram_simp [hf.one_eq],
    by wram_simp [hf.maskOut_eq], by wram_simp [hf.ellOutPred_eq], by wram_simp [hf.inLen_eq],
    by wram_simp [hf.inLimit_eq]⟩,
    by wram_simp; omega, by wram_simp [hs.fr_eq], by wram_simp [hrem]; omega,
    by wram_simp [hrem, hshl]; exact hpack,
    by wram_simp [hrem]; have := hs.bit_eq; rw [hidx] at this; rw [Nat.add_mul, Nat.one_mul]; omega,
    by wram_simp; exact hs.sign_eq, by wram_simp; exact hs.dig_lt, ?_,
    by wram_simp; exact hs.frame⟩,
    by wram_simp [hidx], by wram_simp⟩
  wram_simp [hshl]
  have hpow : (2 ^ ℓ') ^ s.regs outCount * 2 ^ s.regs bits = (2 ^ ℓ) ^ i := by
    rw [← Nat.pow_mul, Nat.mul_comm ℓ', ← Nat.pow_add, hs.bit_eq, hidx, Nat.mul_comm, Nat.pow_mul]
  have htake : Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) z.natAbs).take (i + 1)) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) z.natAbs).take i) +
      (2 ^ ℓ) ^ i * s.regs cur := by
    rw [ofDigits_take_succ, List.getD_eq_getElem _ _ (by
      have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega), ← hcur]
  rw [htake, ← hpow]
  have hv := hs.val_eq; rw [hidx] at hv
  rw [← hv]
  ring

/-- First phase of `stepEmit` (before the `drainMidBody` loop). -/
private def stepEmitHead : Code .standard 20 := ram[
  need ← ellOut - bits;
  tmp1 ← one <<< need;
  tmp1 ← tmp1 - one;
  tmp2 ← cur &&& tmp1;
  tmp2 ← tmp2 <<< bits;
  tmp2 ← buf + tmp2;
  *fr ← tmp2;
  fr ← fr + one;
  outCount ← outCount + one;
  cur ← cur >>> need;
  rem ← ellIn - need
]

/-- Value identity after emitting the combined digit `buf + (a % 2^need) * 2^bits`. -/
private theorem emit_memSlice_val_eq {s₀ ℓ ℓ' f₀ i a : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hidx : s.regs inIdx = i) :
    let need := ℓ' - s.regs bits
    let d := s.regs buf + a % 2 ^ need * 2 ^ s.regs bits
    Nat.ofDigits (2 ^ ℓ') (memSlice (Function.update s.mem (f₀ + 2 + s.regs outCount) d)
        (f₀ + 2) (s.regs outCount + 1)) +
      (2 ^ ℓ') ^ (s.regs outCount + 1) * (a / 2 ^ need) =
      Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) z.natAbs).take i) + (2 ^ ℓ) ^ i * a := by
  intro need d
  rw [memSlice_update_end, Nat.ofDigits_append, Nat.ofDigits_singleton, length_memSlice]
  have he := emit_val_eq (ℓ' := ℓ') (k := s.regs outCount) (buf := s.regs buf)
    (a := a) (bits := s.regs bits) (need := need) (by have := hs.bits_lt; omega)
  have hpow : (2 ^ ℓ') ^ s.regs outCount * 2 ^ s.regs bits = (2 ^ ℓ) ^ i := by
    rw [← Nat.pow_mul, Nat.mul_comm ℓ', ← Nat.pow_add, hs.bit_eq, hidx, Nat.mul_comm, Nat.pow_mul]
  have hv := hs.val_eq; rw [hidx] at hv
  dsimp only [d]; rw [← hv, ← hpow]; linarith [he]

/-- Word-fit bounds needed to execute `stepEmitHead` (or `stepFinalHead`) on digit `a < 2 ^ ℓ`. -/
private theorem emitHead_fits {w ℓ ℓ' b a : ℕ} (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hbuf_lt : ∀ buf, buf < 2 ^ b → buf + (a % 2 ^ (ℓ' - b)) * 2 ^ b < 2 ^ ℓ')
    (ha_lt : a < 2 ^ ℓ) (buf : ℕ) (hbuf : buf < 2 ^ b) :
    Fits w (ℓ' - b) ∧ Fits w (2 ^ (ℓ' - b)) ∧ Fits w (2 ^ (ℓ' - b) - 1) ∧
      Fits w (a % 2 ^ (ℓ' - b)) ∧ Fits w ((a % 2 ^ (ℓ' - b)) * 2 ^ b) ∧
      Fits w (buf + (a % 2 ^ (ℓ' - b)) * 2 ^ b) ∧ Fits w (a / 2 ^ (ℓ' - b)) := by
  have hneed_le' : ℓ' - b ≤ ℓ' := Nat.sub_le _ _
  have hlo_lt : a % 2 ^ (ℓ' - b) < 2 ^ (ℓ' - b) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hemit_lt : buf + (a % 2 ^ (ℓ' - b)) * 2 ^ b < 2 ^ ℓ' := hbuf_lt buf hbuf
  have hf_pneed : Fits w (2 ^ (ℓ' - b)) :=
    hf_pow'.of_le (Nat.pow_le_pow_right (by decide) hneed_le')
  exact ⟨hf_pow'.of_le (le_trans hneed_le' Nat.lt_two_pow_self.le), hf_pneed,
    hf_pneed.of_le (Nat.sub_le _ _), hf_pneed.of_le (by omega), hf_pow'.of_le (by omega),
    hf_pow'.of_le (by omega), hf_pow.of_le (le_trans (Nat.div_le_self _ _) ha_lt.le)⟩

/-- Proof of `stepEmitHead` when `ℓ' ≤ bits + ℓ`, establishing `DrainMidInv`. -/
private theorem exec_stepEmitHead {w s₀ ℓ ℓ' f₀ i : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz_ne : z.natAbs ≠ 0) (hi : i < intDigits ℓ z - 1)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hidx : s.regs inIdx = i)
    (hcur : s.regs cur = (Nat.digits (2 ^ ℓ) z.natAbs)[i]'(by
      have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega))
    (hle : ℓ' ≤ s.regs bits + ℓ) :
    ∃ u, ExecWithin w stepEmitHead s u 11 ∧
      DrainMidInv s₀ ℓ ℓ' f₀ z m₀ i
        (Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) z.natAbs).take (i + 1))) u ∧
      u.regs outCount = s.regs outCount + 1 := by
  have hk_lt : s.regs outCount < intDigits ℓ' z := by
    have h1 : s.regs outCount * ℓ' ≤ i * ℓ := by have := hs.bit_eq; rw [hidx] at this; omega
    have h2 : i * ℓ ≤ (numDigits ℓ z.natAbs - 1) * ℓ :=
      Nat.mul_le_mul_right ℓ (by have : intDigits ℓ z = numDigits ℓ z.natAbs := rfl; omega)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (h1.trans h2)
      (pred_in_bits_lt_out_bits (ℓ := ℓ) (ℓ' := ℓ') hℓ' hz_ne))
  have hf := hs.fixed
  have hneed_le : ℓ' - s.regs bits ≤ ℓ := by omega
  have hshl1 : 1 <<< (ℓ' - s.regs bits) = 2 ^ (ℓ' - s.regs bits) := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hand : s.regs cur &&& (2 ^ (ℓ' - s.regs bits) - 1) = s.regs cur % 2 ^ (ℓ' - s.regs bits) :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  have hshl2 : (s.regs cur % 2 ^ (ℓ' - s.regs bits)) <<< s.regs bits =
      (s.regs cur % 2 ^ (ℓ' - s.regs bits)) * 2 ^ s.regs bits := Nat.shiftLeft_eq _ _
  have hshr : s.regs cur >>> (ℓ' - s.regs bits) = s.regs cur / 2 ^ (ℓ' - s.regs bits) :=
    Nat.shiftRight_eq_div_pow _ _
  have hcur_lt : s.regs cur < 2 ^ ℓ := by
    rw [hcur]; exact Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem _)
  have hemit_lt : s.regs buf + (s.regs cur % 2 ^ (ℓ' - s.regs bits)) * 2 ^ s.regs bits < 2 ^ ℓ' :=
    pack_lt_two_pow hs.buf_lt (Nat.mod_lt _ (Nat.two_pow_pos _)) (by have := hs.bits_lt; omega)
  obtain ⟨hf_need, hf_pneed, hf_pm1, hf_lo, hf_losh, hf_emit, hf_hi⟩ :=
    emitHead_fits hf_pow hf_pow'
      (fun b hb => pack_lt_two_pow hb (Nat.mod_lt _ (Nat.two_pow_pos _))
        (by have := hs.bits_lt; omega))
      hcur_lt (s.regs buf) hs.buf_lt
  refine WP.exists_execWithin ?_; unfold stepEmitHead
  wram_exec [hf.ellOut_eq, hf.one_eq, hf.ellIn_eq, hs.fr_eq, hshl1, hand, hshl2, hshr,
    hf_need, hf_pneed, hf_pm1, hf_lo, hf_losh, hf_emit,
    hfit.of_le (by omega : f₀ + 2 + s.regs outCount + 1 ≤ _),
    hfit.of_le (by omega : s.regs outCount + 1 ≤ _), hf_hi,
    hf_pow.of_le (le_trans (Nat.sub_le _ _) Nat.lt_two_pow_self.le)]
  refine ⟨⟨⟨by wram_simp [hf.src_eq], by wram_simp [hf.ellIn_eq], by wram_simp [hf.ellOut_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.zero_eq], by wram_simp [hf.one_eq],
    by wram_simp [hf.maskOut_eq], by wram_simp [hf.ellOutPred_eq], by wram_simp [hf.inLen_eq],
    by wram_simp [hf.inLimit_eq]⟩,
    by wram_simp [hidx], by wram_simp; omega, ?_, by wram_simp; omega, ?_,
    by wram_simp; exact hs.sign_eq, by wram_simp; exact dig_lt_update hs.dig_lt hemit_lt, ?_,
    by wram_simp; exact hs.frame.update (by omega) (by omega)⟩, by wram_simp⟩
  · wram_simp [hshr]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hneed_le]
    exact hcur_lt
  · wram_simp; have := hs.bit_eq; rw [hidx] at this; have := hs.bits_lt
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
  · wram_simp [hshr]
    rw [emit_memSlice_val_eq hs hidx, ofDigits_take_succ, List.getD_eq_getElem _ _ (by
      have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega), ← hcur]

/-- Execution of `stepEmit` when `ℓ' ≤ bits + ℓ`, taking `8 * (k' - k) + 7` instructions. -/
private theorem exec_stepEmit {w s₀ ℓ ℓ' f₀ i : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz_ne : z.natAbs ≠ 0) (hi : i < intDigits ℓ z - 1)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hidx : s.regs inIdx = i)
    (hcur : s.regs cur = (Nat.digits (2 ^ ℓ) z.natAbs)[i]'(by
      have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega))
    (hle : ℓ' ≤ s.regs bits + ℓ) :
    ∃ t, ExecWithin w stepEmit s t (8 * (t.regs outCount - s.regs outCount) + 7) ∧
      OuterInv s₀ ℓ ℓ' f₀ z m₀ (t.set inIdx (i + 1)) ∧
      t.regs inIdx = i ∧ s.regs outCount + 1 ≤ t.regs outCount := by
  obtain ⟨u, hu_exec, hu_inv, hu_k⟩ :=
    exec_stepEmitHead hℓ hℓ' hf_pow hf_pow' hz_ne hi hfit hs hidx hcur hle
  obtain ⟨v, hv_exec, hv_inv, hv_rem, hv_k⟩ :=
    exec_drainMid hℓ' hf_pow hf_pow' hz_ne hi hfit hu_inv
  let t := (v.set buf (v.regs cur)).set bits (v.regs rem)
  have htail : ExecWithin w (ram[ buf ← cur; bits ← rem ] : Code .standard 20) v t 2 :=
    ExecWithin.copy.seq ExecWithin.copy
  have hcomb : ExecWithin w stepEmit s t (8 * (t.regs outCount - s.regs outCount) + 7) := by
    have htk : t.regs outCount = v.regs outCount := by dsimp only [t]; wram_simp
    obtain ⟨n₁, hn₁, he₁⟩ := hu_exec
    obtain ⟨n₂, hn₂, he₂⟩ := hv_exec
    obtain ⟨n₃, hn₃, he₃⟩ := htail
    cases he₁ with
    | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
      cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
      cases h6 with | seq h6 h7 => cases h7 with | seq h7 h8 =>
      cases h8 with | seq h8 h9 => cases h9 with | seq h9 h10 =>
      cases h10 with | seq h10 h11 =>
      exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq
        (h8.seq (h9.seq (h10.seq (h11.seq (he₂.seq he₃)))))))))))⟩
  have hf := hv_inv.fixed
  refine ⟨t, hcomb, ⟨⟨by dsimp only [t]; wram_simp [hf.src_eq],
    by dsimp only [t]; wram_simp [hf.ellIn_eq], by dsimp only [t]; wram_simp [hf.ellOut_eq],
    by dsimp only [t]; wram_simp [hf.out_eq], by dsimp only [t]; wram_simp [hf.zero_eq],
    by dsimp only [t]; wram_simp [hf.one_eq], by dsimp only [t]; wram_simp [hf.maskOut_eq],
    by dsimp only [t]; wram_simp [hf.ellOutPred_eq], by dsimp only [t]; wram_simp [hf.inLen_eq],
    by dsimp only [t]; wram_simp [hf.inLimit_eq]⟩,
    by dsimp only [t]; wram_simp; omega, by dsimp only [t]; wram_simp [hv_inv.fr_eq],
    by dsimp only [t]; wram_simp; exact hv_rem, by dsimp only [t]; wram_simp; exact hv_inv.cur_lt,
    by dsimp only [t]; wram_simp; exact hv_inv.bit_eq,
    by dsimp only [t]; wram_simp; exact hv_inv.sign_eq,
    by dsimp only [t]; wram_simp; exact hv_inv.dig_lt,
    by dsimp only [t]; wram_simp; exact hv_inv.val_eq,
    by dsimp only [t]; wram_simp; exact hv_inv.frame⟩,
    by dsimp only [t]; wram_simp [hv_inv.inIdx_eq], by dsimp only [t]; wram_simp; omega⟩

/-- Five-instruction preamble of `outerBody`: load input digit `cur` and set `rem ← bits + ℓ`. -/
private theorem exec_outerBody_pre {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hlt : s.regs inIdx < intDigits ℓ z - 1) :
    ∃ u, ExecWithin w (ram[
        tmp1 ← src + inIdx; tmp1 ← tmp1 + one; tmp1 ← tmp1 + one;
        cur ← *tmp1; rem ← bits + ellIn ] : Code .standard 20) s u 5 ∧
      OuterInv s₀ ℓ ℓ' f₀ z m₀ u ∧ u.regs inIdx = s.regs inIdx ∧
      u.regs outCount = s.regs outCount ∧
      u.regs cur = (Nat.digits (2 ^ ℓ) z.natAbs)[s.regs inIdx]'(by
        have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega) ∧
      u.regs rem = u.regs bits + ℓ := by
  have hi_lt : s.regs inIdx < (Nat.digits (2 ^ ℓ) z.natAbs).length := by
    have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega
  have hf := hs.fixed
  have hread : s.mem (s₀ + s.regs inIdx + 1 + 1) =
      (Nat.digits (2 ^ ℓ) z.natAbs)[s.regs inIdx]'hi_lt := by
    rw [hs.frame.eq_of_lt (by omega),
      show s₀ + s.regs inIdx + 1 + 1 = s₀ + 2 + s.regs inIdx by omega]
    exact hz.digit _ hi_lt
  have hf_rem : Fits w (s.regs bits + ℓ) :=
    fits_add_of_lt_word (lt_trans hs.bits_lt (lt_word_of_fits_two_pow hf_pow'))
      (lt_word_of_fits_two_pow hf_pow)
  have hf_si : Fits w (s₀ + s.regs inIdx) := hfit.of_le (by omega)
  have hf_si1 : Fits w (s₀ + s.regs inIdx + 1) := hfit.of_le (by omega)
  have hf_si2 : Fits w (s₀ + s.regs inIdx + 1 + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hf.src_eq, hf.one_eq, hf.ellIn_eq, hread, hf_si, hf_si1, hf_si2, hf_rem]
  refine ⟨⟨⟨by wram_simp [hf.src_eq], by wram_simp [hf.ellIn_eq], by wram_simp [hf.ellOut_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.zero_eq], by wram_simp [hf.one_eq],
    by wram_simp [hf.maskOut_eq], by wram_simp [hf.ellOutPred_eq], by wram_simp [hf.inLen_eq],
    by wram_simp [hf.inLimit_eq]⟩,
    by wram_simp; omega, by wram_simp [hs.fr_eq], by wram_simp; exact hs.bits_lt,
    by wram_simp; exact hs.buf_lt, by wram_simp; exact hs.bit_eq,
    by wram_simp; exact hs.sign_eq, by wram_simp; exact hs.dig_lt,
    by wram_simp; exact hs.val_eq, by wram_simp; exact hs.frame⟩,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- One outer-loop step processing digit `i < d - 1`, taking `8 * (k' - k) + 15` instructions. -/
private theorem outerBody_step {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hlt : s.regs inIdx < intDigits ℓ z - 1) :
    ∃ y, ExecWithin w outerBody s y (8 * (y.regs outCount - s.regs outCount) + 15) ∧
      OuterInv s₀ ℓ ℓ' f₀ z m₀ y ∧ y.regs inIdx = s.regs inIdx + 1 ∧
      s.regs outCount ≤ y.regs outCount := by
  have hz_ne : z.natAbs ≠ 0 := by
    intro h0
    have : intDigits ℓ z = 0 := by simp only [intDigits, h0, Nat.digits_zero, List.length_nil]
    omega
  obtain ⟨u, hu_exec, hu_inv, hu_idx, hu_k, hu_cur, hu_rem⟩ :=
    exec_outerBody_pre hf_pow hf_pow' hz hdisj hfit hs hlt
  have hbr : ∃ t, ExecWithin w
      (Code.branch (.lt rem ellOut) stepMerge stepEmit) u t
        (8 * (t.regs outCount - u.regs outCount) + 9) ∧
      OuterInv s₀ ℓ ℓ' f₀ z m₀ (t.set inIdx (s.regs inIdx + 1)) ∧
      t.regs inIdx = s.regs inIdx ∧ u.regs outCount ≤ t.regs outCount := by
    by_cases hmerge : u.regs bits + ℓ < ℓ'
    · obtain ⟨t, ht_exec, ht_inv, ht_idx, ht_k⟩ :=
        exec_stepMerge hℓ hf_pow' hlt hu_inv hu_idx hu_cur hu_rem hmerge
      exact ⟨t, (ExecWithin.branch_pos
        (by simp only [Cond.holds_lt, hu_rem, hu_inv.fixed.ellOut_eq]; exact hmerge)
        ht_exec).mono (by omega), ht_inv, ht_idx, by omega⟩
    · obtain ⟨t, ht_exec, ht_inv, ht_idx, ht_k⟩ :=
        exec_stepEmit hℓ hℓ' hf_pow hf_pow' hz_ne hlt hfit hu_inv hu_idx hu_cur (not_lt.mp hmerge)
      exact ⟨t, (ExecWithin.branch_neg
        (by simp only [Cond.holds_lt, hu_rem, hu_inv.fixed.ellOut_eq]; exact hmerge)
        ht_exec).mono (by omega), ht_inv, ht_idx, by omega⟩
  obtain ⟨t, ht_exec, ht_inv, ht_idx, ht_k⟩ := hbr
  let y := t.set inIdx (s.regs inIdx + 1)
  have ht_one : t.regs one = 1 := by
    have := ht_inv.fixed.one_eq; wram_simp at this; exact this
  have hf_i1 : Fits w (s.regs inIdx + 1) := hfit.of_le (by omega)
  have hinc : ExecWithin w (ram[ inIdx ← inIdx + one ] : Code .standard 20) t y 1 := by
    simpa only [BinOp.eval, ht_idx, ht_one] using
      ExecWithin.bin (w := w) (f := .add) (d := inIdx) (i := inIdx) (j := one) (x := t)
        (by simpa only [BinOp.eval, ht_idx, ht_one] using hf_i1)
  have hcomb : ExecWithin w outerBody s y (8 * (y.regs outCount - s.regs outCount) + 15) := by
    have hyk : y.regs outCount = t.regs outCount := by dsimp only [y]; wram_simp
    obtain ⟨n₁, hn₁, he₁⟩ := hu_exec
    obtain ⟨n₂, hn₂, he₂⟩ := ht_exec
    obtain ⟨n₃, hn₃, he₃⟩ := hinc
    cases he₁ with
    | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
      cases h4 with | seq h4 h5 =>
      exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (he₂.seq he₃)))))⟩
  exact ⟨y, hcomb, ht_inv, by dsimp only [y]; wram_simp, by dsimp only [y]; wram_simp; omega⟩

/-- Full outer loop over lower input digits `0 .. d - 2`, taking
`17 * (d - 1 - s.regs inIdx) + 8 * (t.regs outCount - s.regs outCount) + 2` instructions. -/
private theorem exec_outerLoop {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) :
    ∃ t, ExecWithin w (Code.loop (.lt inIdx inLimit) outerBody) s t
        (17 * (intDigits ℓ z - 1 - s.regs inIdx) +
          8 * (t.regs outCount - s.regs outCount) + 2) ∧
      OuterInv s₀ ℓ ℓ' f₀ z m₀ t ∧ t.regs inIdx = intDigits ℓ z - 1 ∧
      s.regs outCount ≤ t.regs outCount := by
  suffices ∀ R, ∀ {s : Data 20}, OuterInv s₀ ℓ ℓ' f₀ z m₀ s →
      intDigits ℓ z - 1 - s.regs inIdx = R →
      ∃ t, ExecWithin w (Code.loop (.lt inIdx inLimit) outerBody) s t
          (17 * R + 8 * (t.regs outCount - s.regs outCount) + 2) ∧
        OuterInv s₀ ℓ ℓ' f₀ z m₀ t ∧ t.regs inIdx = intDigits ℓ z - 1 ∧
        s.regs outCount ≤ t.regs outCount from
    this _ hs rfl
  intro R
  induction R with
  | zero =>
    intro s hs hR
    have heq : s.regs inIdx = intDigits ℓ z - 1 := by have := hs.idx_le; omega
    have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := outerBody)
      (cond := .lt inIdx inLimit) (x := s)
      (by simp only [Cond.holds_lt, hs.fixed.inLimit_eq]; omega)
    exact ⟨s, hexit.mono (by omega), hs, heq, le_rfl⟩
  | succ R ih =>
    intro s hs hR
    have hlt : s.regs inIdx < intDigits ℓ z - 1 := by have := hs.idx_le; omega
    have hcond : (Cond.lt inIdx inLimit).Holds s := by
      simp only [Cond.holds_lt, hs.fixed.inLimit_eq]; exact hlt
    obtain ⟨u, hu_exec, hu_inv, hu_idx, hu_k⟩ :=
      outerBody_step hℓ hℓ' hf_pow hf_pow' hz hdisj hfit hs hlt
    obtain ⟨t, ht_exec, ht_inv, ht_idx, ht_k⟩ := ih hu_inv (by omega)
    exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono (by omega),
      ht_inv, ht_idx, by omega⟩

/-- Arithmetic value preservation for one step of `drainFinalBody`. -/
private theorem drainFinal_val_eq {ℓ' f₀ k c : ℕ} {mem : ℕ → ℕ} {z : ℤ}
    (hval : Nat.ofDigits (2 ^ ℓ') (memSlice mem (f₀ + 2) k) + (2 ^ ℓ') ^ k * c = z.natAbs) :
    Nat.ofDigits (2 ^ ℓ') (memSlice (Function.update mem (f₀ + 2 + k) (c % 2 ^ ℓ')) (f₀ + 2)
      (k + 1)) + (2 ^ ℓ') ^ (k + 1) * (c / 2 ^ ℓ') = z.natAbs := by
  rw [memSlice_update_end, Nat.ofDigits_append, Nat.ofDigits_singleton, length_memSlice,
    Nat.pow_succ]
  have hdiv := Nat.mod_add_div c (2 ^ ℓ')
  have hmul : (2 ^ ℓ') ^ k * (c % 2 ^ ℓ') + (2 ^ ℓ') ^ k * 2 ^ ℓ' * (c / 2 ^ ℓ') =
      (2 ^ ℓ') ^ k * (c % 2 ^ ℓ' + 2 ^ ℓ' * (c / 2 ^ ℓ')) := by ring
  rw [Nat.add_assoc, hmul, hdiv, hval]

/-- One step of `drainFinalBody` when `0 < cur`. -/
private theorem drainFinalBody_step {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hf_pow' : Fits w (2 ^ ℓ')) (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ s) (hpos : 0 < s.regs cur)
    (hcur_fit : Fits w (s.regs cur)) :
    ∃ t, ExecWithin w drainFinalBody s t 5 ∧ DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ t ∧
      t.regs outCount = s.regs outCount + 1 ∧ t.regs cur = s.regs cur / 2 ^ ℓ' ∧
      t.regs cur < s.regs cur := by
  have hk_lt : s.regs outCount < intDigits ℓ' z := by
    have hlo : (2 ^ ℓ') ^ s.regs outCount ≤ z.natAbs := by
      have := Nat.mul_le_mul_left ((2 ^ ℓ') ^ s.regs outCount) hpos; have := hs.val_eq; omega
    have hhi : z.natAbs < (2 ^ ℓ') ^ intDigits ℓ' z := lt_base_pow_numDigits (x := z.natAbs) hℓ'
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (Nat.two_pow_pos ℓ') hge; omega
  have hf := hs.fixed
  have hand : s.regs cur &&& (2 ^ ℓ' - 1) = s.regs cur % 2 ^ ℓ' :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  have hshr : s.regs cur >>> ℓ' = s.regs cur / 2 ^ ℓ' := Nat.shiftRight_eq_div_pow _ _
  have hmod_lt : s.regs cur % 2 ^ ℓ' < 2 ^ ℓ' := Nat.mod_lt _ (Nat.two_pow_pos ℓ')
  have hlt_cur : s.regs cur / 2 ^ ℓ' < s.regs cur :=
    Nat.div_lt_self hpos (one_lt_two_pow_of_pos hℓ')
  refine WP.exists_execWithin ?_; unfold drainFinalBody
  wram_exec [hf.maskOut_eq, hf.one_eq, hf.ellOut_eq, hs.fr_eq, hand, hshr,
    hf_pow'.of_le (by omega : s.regs cur % 2 ^ ℓ' ≤ _),
    hfit.of_le (by omega : f₀ + 2 + s.regs outCount + 1 ≤ _),
    hfit.of_le (by omega : s.regs outCount + 1 ≤ _), hcur_fit.of_le (Nat.div_le_self _ _)]
  refine ⟨⟨⟨by wram_simp [hf.src_eq], by wram_simp [hf.ellIn_eq], by wram_simp [hf.ellOut_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.zero_eq], by wram_simp [hf.one_eq],
    by wram_simp [hf.maskOut_eq], by wram_simp [hf.ellOutPred_eq], by wram_simp [hf.inLen_eq],
    by wram_simp [hf.inLimit_eq]⟩,
    by wram_simp, by wram_simp; omega, by wram_simp; exact hs.sign_eq, ?_, ?_, ?_,
    by wram_simp; exact hs.frame.update (by omega) (by omega)⟩,
    by wram_simp, by wram_simp [hshr], by wram_simp [hshr]; exact hlt_cur⟩
  · intro p hp; wram_simp at hp ⊢; simp only [Data.set, Data.write]
    by_cases hpk : p = s.regs outCount
    · subst hpk; rw [Function.update_self]; exact hmod_lt
    · rw [Function.update_of_ne (show f₀ + 2 + p ≠ f₀ + 2 + s.regs outCount by omega)]
      exact hs.dig_lt p (by omega)
  · wram_simp [hshr]; exact drainFinal_val_eq hs.val_eq
  · intro hc0; wram_simp [hshr] at hc0 ⊢
    have hdiv := Nat.mod_add_div (s.regs cur) (2 ^ ℓ')
    rw [hc0, Nat.mul_zero, Nat.add_zero] at hdiv; omega

/-- Full final drain loop `while zero < cur do drainFinalBody`, taking
`7 * (t.regs outCount - s.regs outCount) + 2` instructions. -/
private theorem exec_drainFinal {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hf_pow' : Fits w (2 ^ ℓ')) (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ s) (hcur_fit : Fits w (s.regs cur)) :
    ∃ t, ExecWithin w (Code.loop (.lt zero cur) drainFinalBody) s t
        (7 * (t.regs outCount - s.regs outCount) + 2) ∧
      DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ t ∧ t.regs cur = 0 ∧
      s.regs outCount ≤ t.regs outCount := by
  suffices ∀ C, ∀ {s : Data 20}, DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ s →
      Fits w (s.regs cur) → s.regs cur = C →
      ∃ t, ExecWithin w (Code.loop (.lt zero cur) drainFinalBody) s t
          (7 * (t.regs outCount - s.regs outCount) + 2) ∧
        DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ t ∧ t.regs cur = 0 ∧
        s.regs outCount ≤ t.regs outCount from
    this (s.regs cur) hs hcur_fit rfl
  intro C
  induction C using Nat.strong_induction_on with
  | ind C ih =>
    intro s hs hcf hC
    by_cases h0 : s.regs cur = 0
    · have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := drainFinalBody)
        (cond := .lt zero cur) (x := s)
        (by simp only [Cond.holds_lt, hs.fixed.zero_eq]; omega)
      exact ⟨s, hexit.mono (by omega), hs, h0, le_rfl⟩
    · have hpos : 0 < s.regs cur := Nat.pos_of_ne_zero h0
      have hcond : (Cond.lt zero cur).Holds s := by
        simp only [Cond.holds_lt, hs.fixed.zero_eq]; exact hpos
      obtain ⟨u, hu_exec, hu_inv, hu_k, hu_div, hu_lt⟩ :=
        drainFinalBody_step hℓ' hf_pow' hfit hs hpos hcf
      obtain ⟨t, ht_exec, ht_inv, ht_c0, ht_k⟩ :=
        ih (u.regs cur) (by omega) hu_inv (hcf.of_le hu_lt.le) rfl
      exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono (by omega),
        ht_inv, ht_c0, by omega⟩

/-- First phase of `stepFinal` (before the `drainFinalBody` loop). -/
private def stepFinalHead : Code .standard 20 := ram[
  tmp1 ← src + inLimit;
  tmp1 ← tmp1 + one;
  tmp1 ← tmp1 + one;
  cur ← *tmp1;
  need ← ellOut - bits;
  tmp1 ← one <<< need;
  tmp1 ← tmp1 - one;
  tmp2 ← cur &&& tmp1;
  tmp2 ← tmp2 <<< bits;
  tmp2 ← buf + tmp2;
  *fr ← tmp2;
  fr ← fr + one;
  outCount ← outCount + one;
  cur ← cur >>> need
]

/-- Value and nonzero-top-digit properties after emitting the top input digit in `stepFinalHead`. -/
private theorem stepFinalHead_val_and_top {s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hpos : 0 < intDigits ℓ z) (hz_ne : z.natAbs ≠ 0)
    (hd_lt : intDigits ℓ z - 1 < (Nat.digits (2 ^ ℓ) z.natAbs).length)
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hidx : s.regs inIdx = intDigits ℓ z - 1) :
    let a := (Nat.digits (2 ^ ℓ) z.natAbs)[intDigits ℓ z - 1]'hd_lt
    let need := ℓ' - s.regs bits
    let d := s.regs buf + a % 2 ^ need * 2 ^ s.regs bits
    (Nat.ofDigits (2 ^ ℓ') (memSlice (Function.update s.mem (f₀ + 2 + s.regs outCount) d)
        (f₀ + 2) (s.regs outCount + 1)) +
      (2 ^ ℓ') ^ (s.regs outCount + 1) * (a / 2 ^ need) = z.natAbs) ∧
    (a / 2 ^ need = 0 → d ≠ 0) := by
  intro a need d
  have ha_pos : 0 < a := by
    have hne : Nat.digits (2 ^ ℓ) z.natAbs ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hd_lt; omega
    have hlast := Nat.getLast_digit_ne_zero (2 ^ ℓ) hz_ne
    have : a = (Nat.digits (2 ^ ℓ) z.natAbs).getLast hne := by rw [List.getLast_eq_getElem]; rfl
    omega
  refine ⟨?_, fun hc0 => ?_⟩
  · rw [emit_memSlice_val_eq hs hidx]
    have h1 := ofDigits_take_succ (2 ^ ℓ) (Nat.digits (2 ^ ℓ) z.natAbs) (intDigits ℓ z - 1)
    rw [Nat.sub_add_cancel hpos, List.getD_eq_getElem _ _ hd_lt,
      List.take_of_length_le
        (show (Nat.digits (2 ^ ℓ) z.natAbs).length ≤ intDigits ℓ z from le_rfl),
      Nat.ofDigits_digits] at h1
    exact h1.symm
  · have hdiv := Nat.mod_add_div a (2 ^ need)
    rw [hc0, Nat.mul_zero, Nat.add_zero] at hdiv
    have : 1 * 1 ≤ a * 2 ^ s.regs bits := Nat.mul_le_mul ha_pos (Nat.two_pow_pos _)
    dsimp only [d]; rw [hdiv]; omega

/-- Proof of `stepFinalHead`: emits the combined digit for `digits[d - 1]` and sets up
`DrainFinalInv`. -/
private theorem exec_stepFinalHead {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hpos : 0 < intDigits ℓ z) (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hidx : s.regs inIdx = intDigits ℓ z - 1) :
    ∃ u, ExecWithin w stepFinalHead s u 14 ∧ DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ u ∧
      u.regs outCount = s.regs outCount + 1 ∧ Fits w (u.regs cur) := by
  have hz_ne : z.natAbs ≠ 0 := fun h0 => by
    have : intDigits ℓ z = 0 := by simp only [intDigits, h0, Nat.digits_zero, List.length_nil]
    omega
  have hk_lt : s.regs outCount < intDigits ℓ' z := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
    (by have := hs.bit_eq; rw [hidx] at this; dsimp only [intDigits, numDigits] at this ⊢; omega)
    (pred_in_bits_lt_out_bits (ℓ := ℓ) (ℓ' := ℓ') hℓ' hz_ne))
  have hd_lt : intDigits ℓ z - 1 < (Nat.digits (2 ^ ℓ) z.natAbs).length := by
    have : intDigits ℓ z = (Nat.digits (2 ^ ℓ) z.natAbs).length := rfl; omega
  have hf := hs.fixed
  let a := (Nat.digits (2 ^ ℓ) z.natAbs)[intDigits ℓ z - 1]'hd_lt
  have ha_lt : a < 2 ^ ℓ := Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem _)
  have hread : s.mem (s₀ + (intDigits ℓ z - 1) + 1 + 1) = a := by
    rw [hs.frame.eq_of_lt (by omega),
      show s₀ + (intDigits ℓ z - 1) + 1 + 1 = s₀ + 2 + (intDigits ℓ z - 1) by omega]
    exact hz.digit _ hd_lt
  have hshl1 : 1 <<< (ℓ' - s.regs bits) = 2 ^ (ℓ' - s.regs bits) := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hand : a &&& (2 ^ (ℓ' - s.regs bits) - 1) = a % 2 ^ (ℓ' - s.regs bits) :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  have hshl2 : (a % 2 ^ (ℓ' - s.regs bits)) <<< s.regs bits =
      (a % 2 ^ (ℓ' - s.regs bits)) * 2 ^ s.regs bits := Nat.shiftLeft_eq _ _
  have hshr : a >>> (ℓ' - s.regs bits) = a / 2 ^ (ℓ' - s.regs bits) :=
    Nat.shiftRight_eq_div_pow _ _
  have hemit_lt : s.regs buf + (a % 2 ^ (ℓ' - s.regs bits)) * 2 ^ s.regs bits < 2 ^ ℓ' :=
    pack_lt_two_pow hs.buf_lt (Nat.mod_lt _ (Nat.two_pow_pos _)) (by have := hs.bits_lt; omega)
  obtain ⟨hf_need, hf_pneed, hf_pm1, hf_lo, hf_losh, hf_emit, hf_hi⟩ :=
    emitHead_fits hf_pow hf_pow'
      (fun b hb => pack_lt_two_pow hb (Nat.mod_lt _ (Nat.two_pow_pos _))
        (by have := hs.bits_lt; omega))
      ha_lt (s.regs buf) hs.buf_lt
  have ⟨hval_eq, htop_nz⟩ := stepFinalHead_val_and_top hpos hz_ne hd_lt hs hidx
  refine WP.exists_execWithin ?_; unfold stepFinalHead
  wram_exec [hf.src_eq, hf.inLimit_eq, hf.one_eq, hf.ellOut_eq, hs.fr_eq, hread, hshl1, hand,
    hshl2, hshr, hfit.of_le (by omega : s₀ + (intDigits ℓ z - 1) ≤ _),
    hfit.of_le (by omega : s₀ + (intDigits ℓ z - 1) + 1 ≤ _),
    hfit.of_le (by omega : s₀ + (intDigits ℓ z - 1) + 1 + 1 ≤ _), hf_need, hf_pneed, hf_pm1,
    hf_lo, hf_losh, hf_emit, hfit.of_le (by omega : f₀ + 2 + s.regs outCount + 1 ≤ _),
    hfit.of_le (by omega : s.regs outCount + 1 ≤ _), hf_hi]
  exact ⟨⟨⟨by wram_simp [hf.src_eq], by wram_simp [hf.ellIn_eq], by wram_simp [hf.ellOut_eq],
    by wram_simp [hf.out_eq], by wram_simp [hf.zero_eq], by wram_simp [hf.one_eq],
    by wram_simp [hf.maskOut_eq], by wram_simp [hf.ellOutPred_eq], by wram_simp [hf.inLen_eq],
    by wram_simp [hf.inLimit_eq]⟩,
    by wram_simp, by wram_simp; omega, by wram_simp; exact hs.sign_eq,
    by wram_simp; exact dig_lt_update hs.dig_lt hemit_lt,
    by wram_simp [hshr]; exact hval_eq,
    fun hc0 => by wram_simp [hshr] at hc0 ⊢; exact htop_nz hc0,
    by wram_simp; exact hs.frame.update (by omega) (by omega)⟩,
    by wram_simp, by wram_simp [hshr]; exact hf_hi⟩

/-- Execution of `stepFinal`, finishing all `intDigits ℓ' z` output digits in
`7 * (intDigits ℓ' z - s.regs outCount) + 9` instructions. -/
private theorem exec_stepFinal {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hpos : 0 < intDigits ℓ z) (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hs : OuterInv s₀ ℓ ℓ' f₀ z m₀ s) (hidx : s.regs inIdx = intDigits ℓ z - 1) :
    ∃ t, ExecWithin w stepFinal s t (7 * (intDigits ℓ' z - s.regs outCount) + 9) ∧
      DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ t ∧ t.regs cur = 0 ∧
      t.regs outCount = intDigits ℓ' z := by
  obtain ⟨u, hu_exec, hu_inv, hu_k, hu_cf⟩ :=
    exec_stepFinalHead hℓ hℓ' hf_pow hf_pow' hz hdisj hpos hfit hs hidx
  obtain ⟨t, ht_exec, ht_inv, ht_c0, ht_k⟩ := exec_drainFinal hℓ' hf_pow' hfit hu_inv hu_cf
  have hval0 : Nat.ofDigits (2 ^ ℓ') (memSlice t.mem (f₀ + 2) (t.regs outCount)) = z.natAbs := by
    have := ht_inv.val_eq; rwa [ht_c0, Nat.mul_zero, Nat.add_zero] at this
  have hdig : Nat.digits (2 ^ ℓ') z.natAbs = memSlice t.mem (f₀ + 2) (t.regs outCount) := by
    refine digits_eq_of_ofDigits (one_lt_two_pow_of_pos hℓ') ?_ ?_ hval0
    · intro d hd
      rw [memSlice, List.mem_map] at hd
      obtain ⟨p, hp, rfl⟩ := hd
      rw [List.mem_range] at hp
      exact ht_inv.dig_lt p hp
    · intro _
      rw [List.getLast_eq_getElem, getElem_memSlice, length_memSlice]
      exact ht_inv.top_nz ht_c0
  have ht_cnt : t.regs outCount = intDigits ℓ' z := by
    rw [intDigits, hdig, length_memSlice]
  have hcomb : ExecWithin w stepFinal s t (7 * (intDigits ℓ' z - s.regs outCount) + 9) := by
    obtain ⟨n₁, hn₁, he₁⟩ := hu_exec
    obtain ⟨n₂, hn₂, he₂⟩ := ht_exec
    cases he₁ with
    | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
      cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
      cases h6 with | seq h6 h7 => cases h7 with | seq h7 h8 =>
      cases h8 with | seq h8 h9 => cases h9 with | seq h9 h10 =>
      cases h10 with | seq h10 h11 => cases h11 with | seq h11 h12 =>
      cases h12 with | seq h12 h13 => cases h13 with | seq h13 h14 =>
      exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq
        (h9.seq (h10.seq (h11.seq (h12.seq (h13.seq (h14.seq he₂)))))))))))))⟩
  exact ⟨t, hcomb, ht_inv, ht_c0, ht_cnt⟩

/-- Preamble of `convertNonzero`: copy sign word and initialize `OuterInv`. -/
private theorem exec_convertNonzero_init {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hm : s.mem = m₀)
    (hsrc : s.regs src = s₀) (hℓin : s.regs ellIn = ℓ) (hℓout : s.regs ellOut = ℓ')
    (hfr : s.regs fr = f₀) (hout : s.regs outAddr = f₀) (hzero : s.regs zero = 0)
    (hone : s.regs one = 1) (hmask : s.regs maskOut = 2 ^ ℓ' - 1)
    (hpred : s.regs ellOutPred = ℓ' - 1) (hilen : s.regs inLen = intDigits ℓ z) :
    ∃ u, ExecWithin w (ram[
        tmp1 ← *src; *outAddr ← tmp1; fr ← fr + one; fr ← fr + one;
        inLimit ← inLen - one; inIdx ← #0; outCount ← #0; buf ← #0; bits ← #0 ] : Code .standard 20)
        s u 9 ∧ OuterInv s₀ ℓ ℓ' f₀ z m₀ u ∧ u.regs inIdx = 0 ∧ u.regs outCount = 0 := by
  have hsign_read : s.mem s₀ = if z < 0 then 1 else 0 := by rw [hm]; exact hz.sign
  have hf_f1 : Fits w (f₀ + 1) := hfit.of_le (by omega)
  have hf_f2 : Fits w (f₀ + 1 + 1) := hfit.of_le (by omega)
  have hf_lim : Fits w (intDigits ℓ z - 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hsrc, hout, hfr, hone, hilen, hsign_read, hf_f1, hf_f2, hf_lim]
  refine ⟨⟨⟨by wram_simp [hsrc], by wram_simp [hℓin], by wram_simp [hℓout], by wram_simp [hout],
    by wram_simp [hzero], by wram_simp [hone], by wram_simp [hmask], by wram_simp [hpred],
    by wram_simp [hilen], by wram_simp⟩,
    by wram_simp; exact Nat.zero_le _, by wram_simp, by wram_simp; exact hℓ',
    by wram_simp; exact Nat.two_pow_pos 0, by wram_simp; simp only [Nat.zero_mul],
    by wram_simp, by intro p hp; wram_simp at hp,
    by wram_simp [memSlice_zero, List.take_zero, Nat.ofDigits_nil]; omega,
    by wram_simp; rw [hm]
       exact (MemUnchangedOutside.refl m₀ f₀ (f₀ + 2 + intDigits ℓ' z)).update
         (by omega) (by omega)⟩,
    by wram_simp, by wram_simp⟩

/-- Epilogue of `convertNonzero`: write `outCount` to `outAddr + 1` and produce `HoldsInt`. -/
private theorem exec_convertNonzero_fin {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {t : Data 20} (ht_inv : DrainFinalInv s₀ ℓ ℓ' f₀ z m₀ t)
    (ht_c0 : t.regs cur = 0) (ht_cnt : t.regs outCount = intDigits ℓ' z) :
    ∃ y, ExecWithin w (ram[ tmp1 ← outAddr + one; *tmp1 ← outCount ] : Code .standard 20)
        t y 2 ∧ HoldsInt y.mem f₀ ℓ' z ∧ y.regs outAddr = f₀ ∧ y.regs src = s₀ ∧
      y.regs ellIn = ℓ ∧ y.regs ellOut = ℓ' ∧ y.regs fr = f₀ + 2 + intDigits ℓ' z ∧
      MemUnchangedOutside m₀ y.mem f₀ (f₀ + 2 + intDigits ℓ' z) := by
  have hf_f1 : Fits w (f₀ + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [ht_inv.fixed.out_eq, ht_inv.fixed.one_eq, hf_f1]
  refine ⟨?_, by wram_simp [ht_inv.fixed.out_eq], by wram_simp [ht_inv.fixed.src_eq],
    by wram_simp [ht_inv.fixed.ellIn_eq], by wram_simp [ht_inv.fixed.ellOut_eq],
    by wram_simp [ht_inv.fr_eq, ht_cnt],
    by wram_simp; exact ht_inv.frame.update (by omega) (by omega)⟩
  refine holdsInt_of_memSlice (k := intDigits ℓ' z) hℓ'
    (by wram_simp; exact ht_inv.sign_eq) (by wram_simp; rw [ht_cnt])
    (fun p hp => by wram_simp; exact ht_inv.dig_lt p (ht_cnt ▸ hp))
    (fun _ => by wram_simp; exact ht_cnt ▸ ht_inv.top_nz ht_c0) ?_
  wram_simp; rw [memSlice_update_outside _ _ _ _ _ (by omega)]
  have := ht_inv.val_eq; rwa [ht_cnt, ht_c0, Nat.mul_zero, Nat.add_zero] at this

/-- Execution of `convertNonzero` when `0 < intDigits ℓ z`. -/
private theorem exec_convertNonzero {w s₀ ℓ ℓ' f₀ : ℕ} {z : ℤ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (hz : HoldsInt m₀ s₀ ℓ z) (hdisj : s₀ + 2 + intDigits ℓ z ≤ f₀)
    (hpos : 0 < intDigits ℓ z) (hfit : Fits w (f₀ + 2 + intDigits ℓ' z))
    {s : Data 20} (hm : s.mem = m₀)
    (hsrc : s.regs src = s₀) (hℓin : s.regs ellIn = ℓ) (hℓout : s.regs ellOut = ℓ')
    (hfr : s.regs fr = f₀) (hout : s.regs outAddr = f₀) (hzero : s.regs zero = 0)
    (hone : s.regs one = 1) (hmask : s.regs maskOut = 2 ^ ℓ' - 1)
    (hpred : s.regs ellOutPred = ℓ' - 1) (hilen : s.regs inLen = intDigits ℓ z) :
    ∃ y, ExecWithin w convertNonzero s y (17 * (intDigits ℓ z - 1) + 8 * intDigits ℓ' z + 22) ∧
      HoldsInt y.mem f₀ ℓ' z ∧ y.regs outAddr = f₀ ∧ y.regs src = s₀ ∧
      y.regs ellIn = ℓ ∧ y.regs ellOut = ℓ' ∧ y.regs fr = f₀ + 2 + intDigits ℓ' z ∧
      MemUnchangedOutside m₀ y.mem f₀ (f₀ + 2 + intDigits ℓ' z) := by
  obtain ⟨u, hu_exec, hu_inv, hu_idx, hu_k⟩ :=
    exec_convertNonzero_init hℓ' hz hdisj hfit hm hsrc hℓin hℓout hfr hout hzero hone hmask hpred
      hilen
  obtain ⟨v, hv_exec, hv_inv, hv_idx, _⟩ :=
    exec_outerLoop hℓ hℓ' hf_pow hf_pow' hz hdisj hfit hu_inv
  obtain ⟨t, ht_exec, ht_inv, ht_c0, ht_cnt⟩ :=
    exec_stepFinal hℓ hℓ' hf_pow hf_pow' hz hdisj hpos hfit hv_inv hv_idx
  obtain ⟨y, hy_exec, hy_holds, hy_out, hy_src, hy_in, hy_ell, hy_fr, hy_frame⟩ :=
    exec_convertNonzero_fin hℓ' hfit ht_inv ht_c0 ht_cnt
  have hbd : v.regs outCount ≤ intDigits ℓ' z := by
    have h1 : v.regs outCount * ℓ' ≤ (intDigits ℓ z - 1) * ℓ := by
      have := hv_inv.bit_eq; rw [hv_idx] at this; omega
    have hz_ne : z.natAbs ≠ 0 := by
      intro h0
      have : intDigits ℓ z = 0 := by simp only [intDigits, h0, Nat.digits_zero, List.length_nil]
      omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right
      (lt_of_le_of_lt h1 (pred_in_bits_lt_out_bits (ℓ := ℓ) (ℓ' := ℓ') hℓ' hz_ne)))
  have hcomb : ExecWithin w convertNonzero s y
      (17 * (intDigits ℓ z - 1) + 8 * intDigits ℓ' z + 22) := by
    obtain ⟨n₁, hn₁, he₁⟩ := hu_exec; obtain ⟨n₂, hn₂, he₂⟩ := hv_exec
    obtain ⟨n₃, hn₃, he₃⟩ := ht_exec; obtain ⟨n₄, hn₄, he₄⟩ := hy_exec
    cases he₁ with
    | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
      cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 =>
      cases h6 with | seq h6 h7 => cases h7 with | seq h7 h8 =>
      cases h8 with | seq h8 h9 =>
      exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq
        (h9.seq (he₂.seq (he₃.seq he₄))))))))))⟩
  exact ⟨y, hcomb, hy_holds, hy_out, hy_src, hy_in, hy_ell, hy_fr, hy_frame⟩

/-- `ConvertInt.program` converts a held signed base-`2 ^ ℓ` integer at `src` into base `2 ^ ℓ'`
at the frontier `fr` in `17 * intDigits ℓ z + 8 * intDigits ℓ' z + 15` instructions. -/
theorem exec {w : ℕ} {z : ℤ} (x : Data 20)
    (hℓ : 1 ≤ x.regs ellIn) (hℓ' : 1 ≤ x.regs ellOut)
    (hf_pow : Fits w (2 ^ x.regs ellIn)) (hf_pow' : Fits w (2 ^ x.regs ellOut))
    (hz : HoldsInt x.mem (x.regs src) (x.regs ellIn) z)
    (hdisj : x.regs src + 2 + intDigits (x.regs ellIn) z ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + 2 + intDigits (x.regs ellOut) z)) :
    ∃ y, ExecWithin w program x y
        (17 * intDigits (x.regs ellIn) z + 8 * intDigits (x.regs ellOut) z + 15) ∧
      Spec x y z := by
  have hshl : 1 <<< x.regs ellOut = 2 ^ x.regs ellOut := by rw [Nat.shiftLeft_eq, one_mul]
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_mask : Fits w (2 ^ x.regs ellOut - 1) := hf_pow'.of_le (Nat.sub_le _ _)
  have hf_pred : Fits w (x.regs ellOut - 1) :=
    hf_pow'.of_le (le_trans (Nat.sub_le _ _) Nat.lt_two_pow_self.le)
  have hf_s1 : Fits w (x.regs src + 1) := hfit.of_le (by omega)
  have hf_f1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
  have hf_f2 : Fits w (x.regs fr + 1 + 1) := hfit.of_le (by omega)
  have hlen : x.mem (x.regs src + 1) = intDigits (x.regs ellIn) z := hz.len
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hshl, hlen, hf1, hf_pow', hf_mask, hf_pred, hf_s1]
  · refine WP.of_spec (exec_convertNonzero hℓ hℓ' hf_pow hf_pow' hz hdisj hc hfit
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp [hshl]) (by wram_simp)
        (by wram_simp))
      fun y ⟨hy_holds, hy_out, hy_src, hy_in, hy_ell, hy_fr, hy_frame⟩ =>
        ⟨by omega, ⟨hy_holds, hy_out, hy_src, hy_in, hy_ell, hy_fr, hy_frame⟩⟩
  · have hz0 : z = 0 := by
      have hnd0 : numDigits (x.regs ellIn) z.natAbs = 0 := by
        have : intDigits (x.regs ellIn) z = numDigits (x.regs ellIn) z.natAbs := rfl
        omega
      have : z.natAbs = 0 := (numDigits_eq_zero_iff (ℓ := x.regs ellIn)).mp hnd0
      omega
    subst hz0
    have hd0 : intDigits (x.regs ellOut) 0 = 0 := by
      simp only [intDigits, Int.natAbs_zero, Nat.digits_zero, List.length_nil]
    unfold convertZero
    wram_exec [hf_f1, hf_f2]
    refine ⟨?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hd0], ?_⟩
    · refine holdsInt_of_memSlice (k := 0) hℓ' ?_ ?_ (fun _ hi => by omega) (fun hi => by omega) ?_
      · wram_simp; rfl
      · wram_simp
      · simp only [memSlice_zero, Nat.ofDigits_nil, Int.natAbs_zero]
    · wram_simp [hd0]
      exact ((MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
        (by omega) (by omega)).update (by omega) (by omega)

end ConvertInt

end Papers.arxiv_2608_30945.RAM.Lib
