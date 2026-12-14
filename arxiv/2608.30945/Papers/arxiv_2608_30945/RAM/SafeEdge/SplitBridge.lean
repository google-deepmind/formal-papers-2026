/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.Defs
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Bridge routines between `Criticality`, `SplitCostFromEss`, and `FindSafeEdge`

This file implements four deterministic word-RAM glue routines with zero flow calls:

* `PreEncodeRange`: pre-encodes every integer `0, …, maxVal` into base `2 ^ ℓ` (`HoldsNum`),
  writing a pointer table `numPtr[0 .. maxVal]` at the frontier in
  `O((maxVal + 1) * (Nat.log 2 maxVal + 1))` instructions.
* `FillCostPtrs`: builds the `n × k` multiword cost pointer table `HoldsMultiCosts` from the
  dense `ntLen × k` criticality cost table `HoldsCrtTable` and `numPtr` in `O(ntLen * k + ntLen)`
  instructions.
* `EssTableToCSR`: converts the dense `ntLen × k` essentiality table `HoldsEssTable` into the
  CSR representation `HoldsEssCSR` expected by `SplitCostFromEss` in `O(ntLen * k + ntLen)`
  instructions.
* `ExtractPosTable`: extracts the dense `ntLen × k` positivity table `HoldsPosTable` expected by
  `FindSafeEdge` from `SplitCostFromEss`'s `n × k` positivity matrix `HoldsPosMatrix` in
  `O(ntLen * k + ntLen)` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.SplitCost

/-! ## `PreEncodeRange`: pre-encode `0 .. maxVal` in base `2 ^ ℓ` -/

namespace PreEncodeRange

/-- Input: maximum value `maxVal` to encode (preserved). -/
abbrev rMaxVal : Fin 16 := 0
/-- Input: limb width `ℓ ≥ 1` (preserved). -/
abbrev rEll : Fin 16 := 1
/-- Input/output: memory frontier `fr`. -/
abbrev rFr : Fin 16 := 2
/-- Output: base address of pointer array `numPtr[0 .. maxVal]`. -/
abbrev rNumPtr : Fin 16 := 3
/-- Loop counter `val` from `0` to `maxVal`. -/
abbrev rVal : Fin 16 := 4
/-- Upper limit `maxVal + 1`. -/
abbrev rLim : Fin 16 := 5
/-- Base `2 ^ ℓ`. -/
abbrev rBase : Fin 16 := 6
/-- Current quotient `q`. -/
abbrev rQ : Fin 16 := 7
/-- Current digit `q % 2 ^ ℓ`. -/
abbrev rDig : Fin 16 := 8
/-- Digit count `len`. -/
abbrev rLen : Fin 16 := 9
/-- Write cursor `ptr` inside the current number block. -/
abbrev rPtr : Fin 16 := 10
/-- Start address of the current number block. -/
abbrev rCur : Fin 16 := 11
/-- Constant `0`. -/
abbrev rZero : Fin 16 := 12
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 13
/-- Constant `2`. -/
abbrev rTwo : Fin 16 := 14
/-- Scratch address register. -/
abbrev rAddr : Fin 16 := 15

/-- Inner loop body: emit one base-`2 ^ ℓ` digit of `rQ`. -/
@[expose] def digitBody : Code .standard 16 := ram[
  rDig ← rQ % rBase;
  *rPtr ← rDig;
  rPtr ← rPtr + rOne;
  rLen ← rLen + rOne;
  rQ ← rQ / rBase ]

/-- Outer loop body: encode `rVal` at `rFr`, record its pointer in `numPtr[rVal]`, advance `rFr`.
-/
@[expose] def outerBody : Code .standard 16 := ram[
  rCur ← rFr;
  rAddr ← rNumPtr + rVal;
  *rAddr ← rCur;
  *rCur ← rZero;
  rPtr ← rCur + rTwo;
  rLen ← #0;
  rQ ← rVal;
  while rZero < rQ do [ ⟪digitBody⟫ ];
  rAddr ← rCur + rOne;
  *rAddr ← rLen;
  rFr ← rPtr;
  rVal ← rVal + rOne ]

/-- Word-RAM routine pre-encoding `0, …, maxVal` in base `2 ^ ℓ` at the frontier. -/
@[expose] def program : Code .standard 16 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rBase ← rOne <<< rEll;
  rNumPtr ← rFr;
  rLim ← rMaxVal + rOne;
  rFr ← rFr + rLim;
  rVal ← #0;
  while rVal < rLim do [ ⟪outerBody⟫ ] ]

/-- `PreEncodeRange.program` is deterministic. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Frontier growth upper bound for `PreEncodeRange.program`. -/
@[expose] def memBound (maxVal : ℕ) : ℕ :=
  (maxVal + 1) * (Nat.log 2 maxVal + 4)

/-- Instruction upper bound for `PreEncodeRange.program`. -/
@[expose] def timeBound (maxVal : ℕ) : ℕ :=
  (7 * (Nat.log 2 maxVal + 1) + 17) * (maxVal + 1) + 11

/-- Postcondition of `PreEncodeRange.program`. -/
structure Spec (x y : Data 16) (maxVal ℓ : ℕ) : Prop where
  /-- `rMaxVal` is preserved. -/
  maxVal_eq : y.regs rMaxVal = maxVal
  /-- `rEll` is preserved. -/
  ell_eq : y.regs rEll = ℓ
  /-- `rNumPtr` points to the input frontier `f₀`. -/
  numPtr_eq : y.regs rNumPtr = x.regs rFr
  /-- Pointer array lies below the final frontier. -/
  numPtr_le : x.regs rFr + (maxVal + 1) ≤ y.regs rFr
  /-- Frontier growth stays within `memBound maxVal`. -/
  fr_le : y.regs rFr ≤ x.regs rFr + memBound maxVal
  /-- Every `val ≤ maxVal` has its encoded base-`2 ^ ℓ` number stored at `mem (f₀ + val)`. -/
  holdsNum : ∀ val ≤ maxVal,
    let a := y.mem (x.regs rFr + val)
    HoldsNum y.mem a ℓ val ∧ a + (encodeNum ℓ val).length ≤ y.regs rFr
  /-- Memory outside `[f₀, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr)
  /-- Zero-above invariant is preserved at `fr'`. -/
  zero_above : ZeroAbove y.mem (y.regs rFr)

/-- Base-`2 ^ ℓ` digit count is bounded by `Nat.log 2 x + 1` for `1 ≤ ℓ`
(delegates to `RAM.SplitCost.numDigits_le_numBits`). -/
theorem numDigits_le_log_succ {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) :
    numDigits ℓ x ≤ Nat.log 2 x + 1 :=
  RAM.SplitCost.numDigits_le_numBits hℓ

/-- Inner-loop invariant for writing the `ℓ` base-`2^w` digits of one integer `val`. -/
private structure DigitInv (ℓ cur val : ℕ) (m₀ : ℕ → ℕ) (written : List ℕ)
    (s : Data 16) : Prop where
  base_eq : s.regs rBase = 2 ^ ℓ
  cur_eq : s.regs rCur = cur
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  q_le : s.regs rQ ≤ val
  len_eq : s.regs rLen = written.length
  ptr_eq : s.regs rPtr = cur + 2 + written.length
  digits_eq : Nat.digits (2 ^ ℓ) val = written ++ Nat.digits (2 ^ ℓ) (s.regs rQ)
  holdsWritten : Block.HoldsList (cur + 2) written s.mem
  frame : MemUnchangedOutside m₀ s.mem (cur + 2) (cur + 2 + written.length)

/-- One iteration of the digit-writing loop writes the least-significant word of `val` and shifts
right. -/
private theorem digit_step {w ℓ cur val : ℕ} {m₀ : ℕ → ℕ} {written : List ℕ} {s : Data 16}
    (hℓ : 1 ≤ ℓ) (hfit : Fits w (cur + 2 + numDigits ℓ val)) (hfitVal : Fits w val)
    (hs : DigitInv ℓ cur val m₀ written s) (hq : 0 < s.regs rQ) :
    let q := s.regs rQ
    ∃ z, ExecWithin w digitBody s z 5 ∧
      DigitInv ℓ cur val m₀ (written ++ [q % 2 ^ ℓ]) z ∧
      z.regs rQ = q / 2 ^ ℓ ∧
      (∀ r : Fin 16, r ≠ rDig → r ≠ rPtr → r ≠ rLen → r ≠ rQ → z.regs r = s.regs r) := by
  set q := s.regs rQ with hq_def
  have hb : 1 < 2 ^ ℓ := by
    have h2 : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
    omega
  have hdig := Nat.digits_def' hb hq
  have hlen_lt : written.length < numDigits ℓ val := by
    unfold numDigits
    rw [hs.digits_eq, hdig, List.length_append, List.length_cons]
    omega
  have hf_mod : Fits w (q % 2 ^ ℓ) := hfitVal.of_le (le_trans (Nat.mod_le q _) hs.q_le)
  have hf_div : Fits w (q / 2 ^ ℓ) := hfitVal.of_le (le_trans (Nat.div_le_self q _) hs.q_le)
  have hf_ptr : Fits w (cur + 2 + written.length + 1) := hfit.of_le (by omega)
  have hf_len : Fits w (written.length + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold digitBody
  wram_exec [← hq_def, hs.base_eq, hs.ptr_eq, hs.one_eq, hs.len_eq, hf_mod, hf_div, hf_ptr, hf_len]
  refine ⟨⟨by wram_simp [hs.base_eq], by wram_simp [hs.cur_eq], by wram_simp [hs.zero_eq],
    by wram_simp [hs.one_eq], by wram_simp; exact le_trans (Nat.div_le_self q _) hs.q_le,
    by wram_simp [List.length_append, List.length_singleton],
    by wram_simp [List.length_append, List.length_singleton]; omega,
    by wram_simp; rw [hs.digits_eq, hdig, List.append_assoc]; rfl,
    ?_,
    by rw [List.length_append, List.length_singleton]; wram_simp [Data.write]
       exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)⟩,
    by wram_simp,
    fun r h1 h2 h3 h4 => by
      simp only [Data.set, Data.write, Function.update_of_ne h4, Function.update_of_ne h3,
        Function.update_of_ne h2, Function.update_of_ne h1]⟩
  rw [Block.holdsList_append_iff]
  refine ⟨hs.holdsWritten.frame fun a _ ha => by
    simp only [Data.set, Data.write,
      Function.update_of_ne (by omega : a ≠ cur + 2 + written.length)],
    ?_⟩
  rw [Block.holdsList_cons_iff]
  exact ⟨by simp only [Data.set, Data.write, Function.update_self], Block.holdsList_nil _ _⟩

/-- Specification of the inner digit loop writing `val` in `ℓ`-word `Num` format. -/
private theorem digitLoop_exec {w ℓ cur val : ℕ} {m₀ : ℕ → ℕ} {s : Data 16}
    (hℓ : 1 ≤ ℓ) (hfit : Fits w (cur + 2 + numDigits ℓ val)) (hfitVal : Fits w val)
    (hs : DigitInv ℓ cur val m₀ [] s) :
    ∃ z, ExecWithin w (.loop (.lt rZero rQ) digitBody) s z (7 * numDigits ℓ val + 2) ∧
      DigitInv ℓ cur val m₀ (Nat.digits (2 ^ ℓ) val) z ∧ z.regs rQ = 0 ∧
      (∀ r : Fin 16, r ≠ rDig → r ≠ rPtr → r ≠ rLen → r ≠ rQ → z.regs r = s.regs r) := by
  let I (t : Data 16) : Prop :=
    ∃ written, DigitInv ℓ cur val m₀ written t ∧
      ∀ r : Fin 16, r ≠ rDig → r ≠ rPtr → r ≠ rLen → r ≠ rQ → t.regs r = s.regs r
  let pot (t : Data 16) : ℕ := 7 * (Nat.digits (2 ^ ℓ) (t.regs rQ)).length
  have hstep : ∀ t, I t → (Cond.lt rZero rQ).Holds t →
      ∃ z T, ExecWithin w digitBody t z T ∧ I z ∧ T + 2 + pot z ≤ pot t := by
    intro t ⟨written, hinv, hreg⟩ hc
    have hq : 0 < t.regs rQ := by
      have hlt : t.regs rZero < t.regs rQ := Cond.holds_lt.mp hc
      rw [hinv.zero_eq] at hlt; exact hlt
    obtain ⟨z, hz, hinv', hq', hreg'⟩ := digit_step hℓ hfit hfitVal hinv hq
    refine ⟨z, 5, hz, ⟨written ++ [t.regs rQ % 2 ^ ℓ], hinv',
      fun r h1 h2 h3 h4 => (hreg' r h1 h2 h3 h4).trans (hreg r h1 h2 h3 h4)⟩, ?_⟩
    have hb : 1 < 2 ^ ℓ := by
      have h2 : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
      omega
    dsimp only [pot]
    rw [hq', Nat.digits_def' hb hq, List.length_cons]
    omega
  obtain ⟨z, hz, ⟨written, hinv, hreg⟩, hstop⟩ :=
    ExecWithin.loop_potential I pot hstep ⟨[], hs, fun _ _ _ _ _ => rfl⟩
  have hq0 : z.regs rQ = 0 := by
    have hge : ¬ z.regs rZero < z.regs rQ := fun h => hstop (Cond.holds_lt.mpr h)
    rw [hinv.zero_eq] at hge; omega
  have hwr : written = Nat.digits (2 ^ ℓ) val := by
    have h := hinv.digits_eq
    rw [hq0, Nat.digits_zero, List.append_nil] at h
    exact h.symm
  subst hwr
  have hpot0 : pot s = 7 * numDigits ℓ val := by
    have h := hs.digits_eq
    rw [List.nil_append] at h
    dsimp only [pot, numDigits]; rw [← h]
  exact ⟨z, hz.mono (by rw [hpot0]), hinv, hq0, hreg⟩

/-- Outer-loop invariant for precomputing the `Num` table `0, 1, ..., maxVal`. -/
private structure OuterInv (maxVal ℓ f₀ : ℕ) (m₀ : ℕ → ℕ) (val : ℕ) (s : Data 16) : Prop where
  maxVal_eq : s.regs rMaxVal = maxVal
  ell_eq : s.regs rEll = ℓ
  numPtr_eq : s.regs rNumPtr = f₀
  lim_eq : s.regs rLim = maxVal + 1
  base_eq : s.regs rBase = 2 ^ ℓ
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  two_eq : s.regs rTwo = 2
  fr_ge : f₀ + (maxVal + 1) ≤ s.regs rFr
  fr_le : s.regs rFr ≤ f₀ + (maxVal + 1) + val * (Nat.log 2 maxVal + 3)
  holds_prev : ∀ v < val,
    let a := s.mem (f₀ + v)
    f₀ + (maxVal + 1) ≤ a ∧ HoldsNum s.mem a ℓ v ∧ a + (encodeNum ℓ v).length ≤ s.regs rFr
  frame : MemUnchangedOutside m₀ s.mem f₀ (s.regs rFr)

/-- Helper: preserves `OuterInv.holds_prev` after `digitLoop_exec` and writing the digit length at
`cur + 1`. -/
private theorem outer_step_holdsPrev {maxVal ℓ f₀ val cur : ℕ} {m₀ : ℕ → ℕ} {s a b : Data 16}
    (hs : OuterInv maxVal ℓ f₀ m₀ val s) (hv : val < maxVal + 1) (hcur : s.regs rFr = cur)
    (ha : a = ((((((s.set rCur cur).set rAddr (f₀ + val)).write
      (f₀ + val) cur).write cur 0).set rPtr (cur + 2)).set rLen 0).set rQ val)
    (hb_inv : DigitInv ℓ cur val a.mem (Nat.digits (2 ^ ℓ) val) b)
    (v : ℕ) (hv_lt : v < val + 1) :
    let mem' := Function.update b.mem (cur + 1) (Nat.digits (2 ^ ℓ) val).length
    let a' := mem' (f₀ + v)
    f₀ + (maxVal + 1) ≤ a' ∧ HoldsNum mem' a' ℓ v ∧
      a' + (encodeNum ℓ v).length ≤ cur + 2 + (Nat.digits (2 ^ ℓ) val).length := by
  intro mem' a'
  have hfrGe : f₀ + (maxVal + 1) ≤ cur := hcur ▸ hs.fr_ge
  by_cases hvv : v = val
  · subst hvv
    have hne_c : f₀ + v ≠ cur := by omega
    have hptr_eq : a' = cur := by
      dsimp only [a', mem']
      rw [Function.update_of_ne (by omega), hb_inv.frame.eq_of_lt (by omega), ha]
      simp only [Data.set, Data.write, Function.update_of_ne hne_c, Function.update_self]
    rw [hptr_eq]
    refine ⟨hfrGe, ?_, by rw [encodeNum_length]; unfold numDigits; omega⟩
    unfold HoldsNum encodeNum MinCostFlow.encodeInt
    simp only [Int.natAbs_natCast, show ¬ ((v : ℤ) < 0) by omega, ↓reduceIte]
    rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff]
    refine ⟨?_, Function.update_self _ _ _, ?_⟩
    · dsimp only [mem']
      rw [Function.update_of_ne (by omega), hb_inv.frame.eq_of_lt (by omega), ha]
      simp only [Data.set, Data.write, Function.update_self]
    · exact hb_inv.holdsWritten.frame fun p hp _ =>
        Function.update_of_ne (by omega : p ≠ cur + 1) _ _
  · have hv' : v < val := by omega
    obtain ⟨hge_a, hnum, hle⟩ := hs.holds_prev v hv'
    rw [hcur] at hle
    have hne_c : f₀ + v ≠ cur := by omega
    have hne_v : f₀ + v ≠ f₀ + val := by omega
    have hptr_eq : a' = s.mem (f₀ + v) := by
      dsimp only [a', mem']
      rw [Function.update_of_ne (by omega), hb_inv.frame.eq_of_lt (by omega), ha]
      simp only [Data.set, Data.write, Function.update_of_ne hne_c, Function.update_of_ne hne_v]
    rw [hptr_eq]
    refine ⟨hge_a, hnum.frame fun p hp1 hp2 => ?_, by omega⟩
    dsimp only [mem']
    rw [Function.update_of_ne (by omega), hb_inv.frame.eq_of_lt (by omega), ha]
    simp only [Data.set, Data.write, Function.update_of_ne (by omega : p ≠ cur),
      Function.update_of_ne (by omega : p ≠ f₀ + val)]

/-- Helper: composes the memory frame across one `PreEncodeRange.outerBody` iteration. -/
private theorem outer_step_frame {maxVal ℓ f₀ val cur : ℕ} {m₀ : ℕ → ℕ} {s a b : Data 16}
    (hs : OuterInv maxVal ℓ f₀ m₀ val s) (hv : val < maxVal + 1) (hcur : s.regs rFr = cur)
    (ha : a = ((((((s.set rCur cur).set rAddr (f₀ + val)).write
      (f₀ + val) cur).write cur 0).set rPtr (cur + 2)).set rLen 0).set rQ val)
    (hb_inv : DigitInv ℓ cur val a.mem (Nat.digits (2 ^ ℓ) val) b) :
    MemUnchangedOutside m₀
      (Function.update b.mem (cur + 1) (Nat.digits (2 ^ ℓ) val).length)
      f₀ (cur + 2 + numDigits ℓ val) := by
  have hge : f₀ + (maxVal + 1) ≤ cur := hcur ▸ hs.fr_ge
  have hfr_ab : MemUnchangedOutside s.mem b.mem f₀ (cur + 2 + numDigits ℓ val) := by
    have h1 : MemUnchangedOutside s.mem a.mem f₀ (cur + 2 + numDigits ℓ val) := by
      rw [ha]; simp only [Data.set, Data.write]
      exact ((MemUnchangedOutside.refl s.mem f₀ (cur + 2 + numDigits ℓ val)).update
        (by omega) (by omega)).update (by omega) (by omega)
    simpa only [min_self, max_self] using
      h1.trans (hb_inv.frame.mono (lo' := f₀) (hi' := cur + 2 + numDigits ℓ val)
        (by omega) (by rfl))
  have h1 := ((hcur ▸ hs.frame).mono le_rfl (by omega : cur ≤ cur + 2 + numDigits ℓ val)).trans
    hfr_ab
  rw [min_self, max_self] at h1
  exact h1.update (by omega) (by omega)

/-- One outer iteration writes the `ℓ`-word `Num` encoding of `val` into the precomputed table. -/
private theorem outer_step {w maxVal ℓ f₀ : ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hfit : Fits w (f₀ + memBound maxVal))
    {s : Data 16} (hs : OuterInv maxVal ℓ f₀ m₀ (s.regs rVal) s)
    (hv : s.regs rVal < maxVal + 1) :
    ∃ z, ExecWithin w outerBody s z (7 * (Nat.log 2 maxVal + 1) + 15) ∧
      OuterInv maxVal ℓ f₀ m₀ (s.regs rVal + 1) z ∧ z.regs rVal = s.regs rVal + 1 := by
  set val := s.regs rVal with hval_def
  set cur := s.regs rFr with hcur_def
  have hdig_le : numDigits ℓ val ≤ Nat.log 2 maxVal + 1 :=
    (numDigits_le_log_succ hℓ).trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  have hmb : memBound maxVal = (maxVal + 1) + (maxVal + 1) * (Nat.log 2 maxVal + 3) := by
    unfold memBound
    rw [show Nat.log 2 maxVal + 4 = 1 + (Nat.log 2 maxVal + 3) by omega, Nat.mul_add, Nat.mul_one]
  have hbound : cur + 2 + numDigits ℓ val ≤ f₀ + memBound maxVal := by
    have hfr := hs.fr_le
    have hmul : (val + 1) * (Nat.log 2 maxVal + 3) ≤ (maxVal + 1) * (Nat.log 2 maxVal + 3) :=
      Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  refine WP.exists_execWithin ?_; unfold outerBody
  wram_exec [← hcur_def, ← hval_def, hs.numPtr_eq, hs.zero_eq, hs.two_eq,
    hfit.of_le (u := f₀ + val) (by omega), hfit.of_le (u := cur + 2) (by omega)]
  refine WP.name fun a ha => ?_
  have ha_inv : DigitInv ℓ cur val a.mem [] a := by
    refine ⟨by rw [ha]; wram_simp [hs.base_eq], by rw [ha]; wram_simp,
      by rw [ha]; wram_simp [hs.zero_eq], by rw [ha]; wram_simp [hs.one_eq],
      by rw [ha]; wram_simp; exact le_rfl, by rw [ha]; wram_simp; rfl,
      by rw [ha]; wram_simp; rfl, by rw [ha]; wram_simp [List.nil_append],
      Block.holdsList_nil _ _, MemUnchangedOutside.refl a.mem _ _⟩
  refine WP.of_spec (digitLoop_exec hℓ (hfit.of_le hbound) (hfit.of_le (by omega)) ha_inv)
    fun b ⟨hb_inv, _, hb_reg⟩ => ?_
  have hb_one : b.regs rOne = 1 :=
    (hb_reg rOne (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [ha]; wram_simp [hs.one_eq])
  have hb_val : b.regs rVal = val :=
    (hb_reg rVal (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [ha]; wram_simp [← hval_def])
  wram_exec [hb_inv.cur_eq, hb_one, hb_inv.len_eq, hb_inv.ptr_eq, hb_val,
    hfit.of_le (u := cur + 1) (by omega), hfit.of_le (u := val + 1) (by omega)]
  have hlen_nd : (Nat.digits (2 ^ ℓ) val).length = numDigits ℓ val := rfl
  refine ⟨⟨by wram_simp [hb_reg rMaxVal (by decide) (by decide) (by decide) (by decide),
      ha, hs.maxVal_eq],
    by wram_simp [hb_reg rEll (by decide) (by decide) (by decide) (by decide), ha, hs.ell_eq],
    by wram_simp [hb_reg rNumPtr (by decide) (by decide) (by decide) (by decide), ha, hs.numPtr_eq],
    by wram_simp [hb_reg rLim (by decide) (by decide) (by decide) (by decide), ha, hs.lim_eq],
    by wram_simp [hb_inv.base_eq], by wram_simp [hb_inv.zero_eq], by wram_simp [hb_one],
    by wram_simp [hb_reg rTwo (by decide) (by decide) (by decide) (by decide), ha, hs.two_eq],
    by wram_simp; have := hs.fr_ge; omega,
    by wram_simp; rw [hlen_nd, Nat.add_mul, Nat.one_mul]; have := hs.fr_le; omega,
    fun v hv_lt => by
      simpa only [Data.set, Data.write, Function.update_of_ne (by decide : rFr ≠ rVal),
        Function.update_self] using
        outer_step_holdsPrev hs (show val < maxVal + 1 from hv) hcur_def.symm ha hb_inv v hv_lt,
    by wram_simp [hlen_nd]; exact outer_step_frame hs hv hcur_def.symm ha hb_inv⟩, by wram_simp⟩

/-- Execution specification of `PreEncodeRange.program`. -/
theorem exec {w maxVal ℓ : ℕ} (x : Data 16)
    (hℓ : 1 ≤ ℓ) (hZero : ZeroAbove x.mem (x.regs rFr))
    (hmv : x.regs rMaxVal = maxVal) (hell : x.regs rEll = ℓ)
    (hfPow : Fits w (2 ^ ℓ)) (hfit : Fits w (x.regs rFr + memBound maxVal)) :
    ∃ y, ExecWithin w program x y (timeBound maxVal) ∧ Spec x y maxVal ℓ := by
  set f₀ := x.regs rFr with hf₀_def
  have hmb : memBound maxVal = (maxVal + 1) + (maxVal + 1) * (Nat.log 2 maxVal + 3) := by
    unfold memBound
    rw [show Nat.log 2 maxVal + 4 = 1 + (Nat.log 2 maxVal + 3) by omega, Nat.mul_add, Nat.mul_one]
  have hf2 : Fits w 2 := hfPow.of_le (by
    have h2 : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ; omega)
  have hf_lim : Fits w (maxVal + 1) := hfit.of_le (by omega)
  have hf_fr1 : Fits w (f₀ + (maxVal + 1)) := hfit.of_le (by omega)
  have hf_sh : Fits w (1 <<< ℓ) := by simpa only [Nat.shiftLeft_eq, one_mul] using hfPow
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hmv, hell, ← hf₀_def, hf2, hf_lim, hf_fr1, hf_sh]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := maxVal + 1)
    (T := 7 * (Nat.log 2 maxVal + 1) + 15) (index := rVal) (limit := rLim) (body := outerBody)
    (OuterInv maxVal ℓ f₀ x.mem) (fun _ h => h.lim_eq)
    (fun _ h hv => outer_step hℓ hfit h hv)
    (by wram_simp)
    ⟨by wram_simp [hmv], by wram_simp [hell], by wram_simp, by wram_simp,
      by wram_simp [Nat.shiftLeft_eq, one_mul], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; exact le_rfl, by wram_simp [Nat.zero_mul, Nat.add_zero]; exact le_rfl,
      fun _ h => by wram_simp at h,
      by wram_simp; exact MemUnchangedOutside.refl x.mem _ _⟩)
    fun z ⟨hz, _⟩ => ?_
  have hfr_le : z.regs rFr ≤ f₀ + memBound maxVal := by
    have h1 := hz.fr_le; omega
  have hfr_ge : f₀ ≤ z.regs rFr := by have := hz.fr_ge; omega
  refine ⟨by unfold timeBound; wram_simp
             rw [show 7 * (Nat.log 2 maxVal + 1) + 15 + 2 =
                 7 * (Nat.log 2 maxVal + 1) + 17 by omega,
               Nat.mul_comm (maxVal + 1)]; omega,
    ⟨hz.maxVal_eq, hz.ell_eq, hz.numPtr_eq, hz.fr_ge, hfr_le,
      fun v hv => let ⟨_, hnum, hle⟩ := hz.holds_prev v (by omega); ⟨hnum, hle⟩,
      hz.frame, hZero.of_frontier_step hz.frame hfr_ge⟩⟩

end PreEncodeRange

/-! ## `FillCostPtrs`: populate `HoldsMultiCosts` from `HoldsCrtTable` and `numPtr` -/

namespace FillCostPtrs

/-- Input: vertex count `n` (preserved). -/
abbrev rN : Fin 16 := 0
/-- Input: terminal count `k` (preserved). -/
abbrev rK : Fin 16 := 1
/-- Input: base address of `S.nonterminals` (preserved). -/
abbrev rNtBase : Fin 16 := 2
/-- Input: length `S.nonterminals.length` (preserved). -/
abbrev rNtLen : Fin 16 := 3
/-- Input: base address of dense `ntLen × k` criticality table `crt` (preserved). -/
abbrev rCrt : Fin 16 := 4
/-- Input: base address of `numPtr[0 .. maxVal]` (preserved). -/
abbrev rNumPtr : Fin 16 := 5
/-- Input/output: memory frontier `fr`. -/
abbrev rFr : Fin 16 := 6
/-- Output: base address of `n × k` table `costPtr`. -/
abbrev rCostPtr : Fin 16 := 7
/-- Outer loop index `vi`. -/
abbrev rVi : Fin 16 := 8
/-- Inner loop index `ti`. -/
abbrev rTi : Fin 16 := 9
/-- Base of row `v = nt[vi]` inside `costPtr`: `costPtr + v * k`. -/
abbrev rVRow : Fin 16 := 10
/-- Base of row `vi` inside `crt`: `crt + vi * k`. -/
abbrev rCRow : Fin 16 := 11
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 12
/-- Scratch address 1. -/
abbrev rAddr1 : Fin 16 := 13
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 16 := 14
/-- Scratch loaded value. -/
abbrev rVal : Fin 16 := 15

/-- Inner loop body: copy `numPtr[crt[vi, ti]]` into `costPtr[v, ti]`. -/
@[expose] def innerBody : Code .standard 16 := ram[
  rAddr1 ← rCRow + rTi;
  rVal ← *rAddr1;
  rAddr1 ← rNumPtr + rVal;
  rVal ← *rAddr1;
  rAddr2 ← rVRow + rTi;
  *rAddr2 ← rVal;
  rTi ← rTi + rOne ]

/-- Outer loop body: process non-terminal `v = nt[vi]`. -/
@[expose] def outerBody : Code .standard 16 := ram[
  rAddr1 ← rNtBase + rVi;
  rVal ← *rAddr1;
  rVRow ← rVal * rK;
  rVRow ← rCostPtr + rVRow;
  rTi ← #0;
  while rTi < rK do [ ⟪innerBody⟫ ];
  rCRow ← rCRow + rK;
  rVi ← rVi + rOne ]

/-- Word-RAM routine building `HoldsMultiCosts` of size `n * k` at the frontier. -/
@[expose] def program : Code .standard 16 := ram[
  rOne ← #1;
  rCostPtr ← rFr;
  rAddr1 ← rN * rK;
  rFr ← rFr + rAddr1;
  rCRow ← rCrt;
  rVi ← #0;
  while rVi < rNtLen do [ ⟪outerBody⟫ ] ]

/-- `FillCostPtrs.program` is deterministic. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Instruction bound for `FillCostPtrs.program`. -/
@[expose] def timeBound (ntLen k : ℕ) : ℕ :=
  (9 * k + 12) * ntLen + 8

/-- Postcondition of `FillCostPtrs.program`. -/
structure Spec (x y : Data 16) (n ℓ : ℕ) (nt ts : List ℕ) (ess : ℕ → List ℕ)
    (crt : ℕ → ℕ → ℕ) : Prop where
  /-- `rCostPtr` points to the input frontier `f₀`. -/
  costPtr_eq : y.regs rCostPtr = x.regs rFr
  /-- Final frontier equals `f₀ + n * ts.length`. -/
  fr_eq : y.regs rFr = x.regs rFr + n * ts.length
  /-- Multiword cost pointer table holds `crt` for all essential pairs. -/
  holdsCosts : HoldsMultiCosts y.mem (x.regs rFr) n ts.length ℓ (x.regs rFr + n * ts.length)
    nt ts ess crt
  /-- Memory outside `[f₀, f₀ + n * k)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (x.regs rFr + n * ts.length)
  /-- Zero-above invariant is preserved at `f₀ + n * k`. -/
  zero_above : ZeroAbove y.mem (x.regs rFr + n * ts.length)

/-- Inner-loop invariant for filling one row of the `crt` pointer matrix for `SplitCost`. -/
private structure InnerInv (n f₀ ntBase crtBase numPtr vi : ℕ) (nt ts : List ℕ)
    (crt : ℕ → ℕ → ℕ) (m₀ : ℕ → ℕ) (hvi : vi < nt.length) (ti : ℕ) (s : Data 16) : Prop where
  k_eq : s.regs rK = ts.length
  ntBase_eq : s.regs rNtBase = ntBase
  ntLen_eq : s.regs rNtLen = nt.length
  crt_eq : s.regs rCrt = crtBase
  numPtr_eq : s.regs rNumPtr = numPtr
  fr_eq : s.regs rFr = f₀ + n * ts.length
  costPtr_eq : s.regs rCostPtr = f₀
  vi_eq : s.regs rVi = vi
  vRow_eq : s.regs rVRow = f₀ + nt[vi] * ts.length
  cRow_eq : s.regs rCRow = crtBase + vi * ts.length
  one_eq : s.regs rOne = 1
  frame : MemUnchangedOutside m₀ s.mem (f₀ + nt[vi] * ts.length) (f₀ + nt[vi] * ts.length + ti)
  filled : ∀ j (hj : j < ts.length), j < ti →
    s.mem (f₀ + nt[vi] * ts.length + j) = m₀ (numPtr + crt nt[vi] ts[j])

/-- One inner iteration copies the precomputed `Num` pointer for `crt[v, t]`. -/
private theorem inner_step {w n f₀ ntBase crtBase numPtr maxVal vi : ℕ} {nt ts : List ℕ}
    {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ} {hvi : vi < nt.length}
    (hvlt : nt[vi] < n)
    (hCrt : HoldsCrtTable m₀ crtBase nt ts crt)
    (hCrtLe : crtBase + nt.length * ts.length ≤ f₀)
    (hNumLe : numPtr + (maxVal + 1) ≤ f₀)
    (hCrtMax : ∀ j (hj : j < ts.length), crt nt[vi] ts[j] ≤ maxVal)
    (hfit : Fits w (f₀ + n * ts.length))
    {s : Data 16} (hs : InnerInv n f₀ ntBase crtBase numPtr vi nt ts crt m₀ hvi (s.regs rTi) s)
    (hti : s.regs rTi < ts.length) :
    ∃ z, ExecWithin w innerBody s z 7 ∧
      InnerInv n f₀ ntBase crtBase numPtr vi nt ts crt m₀ hvi (s.regs rTi + 1) z ∧
      z.regs rTi = s.regs rTi + 1 := by
  set ti := s.regs rTi with hti_def
  have hv_row : (nt[vi] + 1) * ts.length ≤ n * ts.length := Nat.mul_le_mul_right _ hvlt
  rw [Nat.add_mul, Nat.one_mul] at hv_row
  have hvi_row : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
  rw [Nat.add_mul, Nat.one_mul] at hvi_row
  have hread_c : s.mem (crtBase + vi * ts.length + ti) = crt nt[vi] ts[ti] := by
    rw [hs.frame.eq_of_lt (by omega)]
    exact hCrt.entry vi hvi ti hti
  have hc_le : crt nt[vi] ts[ti] ≤ maxVal := hCrtMax ti hti
  have hread_p : s.mem (numPtr + crt nt[vi] ts[ti]) = m₀ (numPtr + crt nt[vi] ts[ti]) :=
    hs.frame.eq_of_lt (by omega)
  have hf_c : Fits w (crtBase + vi * ts.length + ti) := hfit.of_le (by omega)
  have hf_p : Fits w (numPtr + crt nt[vi] ts[ti]) := hfit.of_le (by omega)
  have hf_w : Fits w (f₀ + nt[vi] * ts.length + ti) := hfit.of_le (by omega)
  have hf_t1 : Fits w (ti + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold innerBody
  wram_exec [← hti_def, hs.cRow_eq, hs.numPtr_eq, hs.vRow_eq, hs.one_eq,
    hread_c, hread_p, hf_c, hf_p, hf_w, hf_t1]
  refine ⟨⟨by wram_simp [hs.k_eq], by wram_simp [hs.ntBase_eq], by wram_simp [hs.ntLen_eq],
    by wram_simp [hs.crt_eq], by wram_simp [hs.numPtr_eq], by wram_simp [hs.fr_eq],
    by wram_simp [hs.costPtr_eq], by wram_simp [hs.vi_eq], by wram_simp [hs.vRow_eq],
    by wram_simp [hs.cRow_eq], by wram_simp [hs.one_eq],
    by wram_simp [Data.write]
       exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega),
    fun j hj hlt => ?_⟩, by wram_simp⟩
  simp only [Data.set, Data.write]
  by_cases hjt : j = ti
  · subst hjt; rw [Function.update_self]
  · rw [Function.update_of_ne (by omega)]
    exact hs.filled j hj (by omega)

/-- Outer-loop invariant for building the full `|nt| × |ts|` matrix of `Num` pointers to
`crt[v, t]`. -/
private structure OuterInv (n f₀ ntBase crtBase numPtr : ℕ) (nt ts : List ℕ)
    (crt : ℕ → ℕ → ℕ) (m₀ : ℕ → ℕ) (vi : ℕ) (s : Data 16) : Prop where
  k_eq : s.regs rK = ts.length
  ntBase_eq : s.regs rNtBase = ntBase
  ntLen_eq : s.regs rNtLen = nt.length
  crt_eq : s.regs rCrt = crtBase
  numPtr_eq : s.regs rNumPtr = numPtr
  fr_eq : s.regs rFr = f₀ + n * ts.length
  costPtr_eq : s.regs rCostPtr = f₀
  cRow_eq : s.regs rCRow = crtBase + vi * ts.length
  one_eq : s.regs rOne = 1
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + n * ts.length)
  filled : ∀ u (hu : u < nt.length), u < vi → ∀ j (hj : j < ts.length),
    s.mem (f₀ + nt[u] * ts.length + j) = m₀ (numPtr + crt nt[u] ts[j])

/-- Helper: preserves `OuterInv.filled` across row `vi` in `FillCostPtrs`. -/
private theorem outer_step_filled {n f₀ ntBase crtBase numPtr maxVal vi : ℕ}
    {nt ts : List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ} {s u : Data 16} {hvi : vi < nt.length}
    (hNtNd : nt.Nodup) (hNumLe : numPtr + (maxVal + 1) ≤ f₀)
    (hCrtMax : ∀ v ∈ nt, ∀ t ∈ ts, crt v t ≤ maxVal)
    (hs : OuterInv n f₀ ntBase crtBase numPtr nt ts crt m₀ vi s)
    (hu : InnerInv n f₀ ntBase crtBase numPtr vi nt ts crt s.mem hvi ts.length u)
    (u' : ℕ) (hu' : u' < nt.length) (hlt : u' < vi + 1) (j : ℕ) (hj : j < ts.length) :
    u.mem (f₀ + nt[u'] * ts.length + j) = m₀ (numPtr + crt nt[u'] ts[j]) := by
  by_cases huv : u' = vi
  · subst huv
    rw [hu.filled j hj hj, hs.frame.eq_of_lt (by
      have := hCrtMax _ (List.getElem_mem hu') _ (List.getElem_mem hj); omega)]
  · have hne_v : nt[u'] ≠ nt[vi] := fun heq => huv ((hNtNd.getElem_inj_iff).mp heq)
    have hdisj : ¬ (f₀ + nt[vi] * ts.length ≤ f₀ + nt[u'] * ts.length + j ∧
        f₀ + nt[u'] * ts.length + j < f₀ + nt[vi] * ts.length + ts.length) := by
      intro ⟨h1, h2⟩
      by_cases hlt' : nt[u'] < nt[vi]
      · have h3 : (nt[u'] + 1) * ts.length ≤ nt[vi] * ts.length := Nat.mul_le_mul_right _ hlt'
        rw [Nat.add_mul, Nat.one_mul] at h3; omega
      · have hgt : nt[vi] < nt[u'] := by omega
        have h3 : (nt[vi] + 1) * ts.length ≤ nt[u'] * ts.length := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at h3; omega
    rw [hu.frame _ hdisj]
    exact hs.filled u' hu' (by omega) j hj

/-- One outer iteration populates row `vi` of the `crt` pointer matrix. -/
private theorem outer_step {w n f₀ ntBase crtBase numPtr maxVal : ℕ} {nt ts : List ℕ}
    {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    (hNtNd : nt.Nodup) (hNtLt : ∀ v ∈ nt, v < n)
    (hNt : Block.HoldsList ntBase nt m₀) (hNtLe : ntBase + nt.length ≤ f₀)
    (hCrt : HoldsCrtTable m₀ crtBase nt ts crt) (hCrtLe : crtBase + nt.length * ts.length ≤ f₀)
    (hNumLe : numPtr + (maxVal + 1) ≤ f₀)
    (hCrtMax : ∀ v ∈ nt, ∀ t ∈ ts, crt v t ≤ maxVal)
    (hfit : Fits w (f₀ + n * ts.length))
    {s : Data 16} (hs : OuterInv n f₀ ntBase crtBase numPtr nt ts crt m₀ (s.regs rVi) s)
    (hvi : s.regs rVi < nt.length) :
    ∃ z, ExecWithin w outerBody s z (9 * ts.length + 10) ∧
      OuterInv n f₀ ntBase crtBase numPtr nt ts crt m₀ (s.regs rVi + 1) z ∧
      z.regs rVi = s.regs rVi + 1 := by
  set vi := s.regs rVi with hvi_def
  have hvlt : nt[vi] < n := hNtLt _ (List.getElem_mem hvi)
  have hv_row : (nt[vi] + 1) * ts.length ≤ n * ts.length := Nat.mul_le_mul_right _ hvlt
  rw [Nat.add_mul, Nat.one_mul] at hv_row
  have hvi_row : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
  rw [Nat.add_mul, Nat.one_mul] at hvi_row
  have hread_v : s.mem (ntBase + vi) = nt[vi] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hNt.get vi hvi
  have hCrt_s : HoldsCrtTable s.mem crtBase nt ts crt :=
    hCrt.frame fun a _ ha => hs.frame.eq_of_lt (by omega)
  refine WP.exists_execWithin ?_; unfold outerBody
  wram_exec [← hvi_def, hs.ntBase_eq, hs.k_eq, hs.costPtr_eq, hread_v,
    hfit.of_le (u := ntBase + vi) (by omega), hfit.of_le (u := nt[vi] * ts.length) (by omega),
    hfit.of_le (u := f₀ + nt[vi] * ts.length) (by omega)]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := ts.length) (T := 7)
    (index := rTi) (limit := rK) (body := innerBody)
    (InnerInv n f₀ ntBase crtBase numPtr vi nt ts crt s.mem hvi) (fun _ h => h.k_eq)
    (fun _ h ht => inner_step hvlt hCrt_s hCrtLe hNumLe
      (fun j hj => hCrtMax _ (List.getElem_mem hvi) _ (List.getElem_mem hj)) hfit h ht)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hs.k_eq], by wram_simp [hs.ntBase_eq], by wram_simp [hs.ntLen_eq],
      by wram_simp [hs.crt_eq], by wram_simp [hs.numPtr_eq], by wram_simp [hs.fr_eq],
      by wram_simp [hs.costPtr_eq], by wram_simp [← hvi_def], by wram_simp,
      by wram_simp [hs.cRow_eq], by wram_simp [hs.one_eq],
      by wram_simp; exact MemUnchangedOutside.refl s.mem _ _,
      fun _ _ hlt => by wram_simp at hlt⟩)
    fun u ⟨hu, _⟩ => ?_
  wram_exec [hu.cRow_eq, hu.k_eq, hu.vi_eq, hu.one_eq,
    hfit.of_le (u := crtBase + vi * ts.length + ts.length) (by omega),
    hfit.of_le (u := vi + 1) (by omega)]
  have hfr_all : MemUnchangedOutside m₀ u.mem f₀ (f₀ + n * ts.length) := by
    simpa only [min_self, max_self] using
      hs.frame.trans (hu.frame.mono (lo' := f₀) (hi' := f₀ + n * ts.length) (by omega) (by omega))
  refine ⟨⟨by wram_simp [hu.k_eq], by wram_simp [hu.ntBase_eq], by wram_simp [hu.ntLen_eq],
      by wram_simp [hu.crt_eq], by wram_simp [hu.numPtr_eq], by wram_simp [hu.fr_eq],
      by wram_simp [hu.costPtr_eq], by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
      by wram_simp [hu.one_eq], by wram_simp; exact hfr_all,
      fun u' hu' hlt j hj => by
        wram_simp; exact outer_step_filled hNtNd hNumLe hCrtMax hs hu u' hu' hlt j hj⟩,
    by wram_simp⟩

/-- Execution specification of `FillCostPtrs.program`. -/
theorem exec {w n ℓ ntBase crtBase numPtr maxVal : ℕ} {nt ts : List ℕ} {ess : ℕ → List ℕ}
    {crt : ℕ → ℕ → ℕ} (x : Data 16)
    (hNtNd : nt.Nodup) (hNtLt : ∀ v ∈ nt, v < n)
    (hNt : Block.HoldsList ntBase nt x.mem) (hNtLe : ntBase + nt.length ≤ x.regs rFr)
    (hCrt : HoldsCrtTable x.mem crtBase nt ts crt)
    (hCrtLe : crtBase + nt.length * ts.length ≤ x.regs rFr)
    (hNum : ∀ val ≤ maxVal, let a := x.mem (numPtr + val)
      HoldsNum x.mem a ℓ val ∧ a + (encodeNum ℓ val).length ≤ x.regs rFr)
    (hNumLe : numPtr + (maxVal + 1) ≤ x.regs rFr)
    (hCrtMax : ∀ v ∈ nt, ∀ t ∈ ts, crt v t ≤ maxVal)
    (hZero : ZeroAbove x.mem (x.regs rFr))
    (hn : x.regs rN = n) (hk : x.regs rK = ts.length)
    (hntB : x.regs rNtBase = ntBase) (hntL : x.regs rNtLen = nt.length)
    (hcrtR : x.regs rCrt = crtBase) (hnpR : x.regs rNumPtr = numPtr)
    (hfit : Fits w (x.regs rFr + n * ts.length)) (hf1 : Fits w 1) :
    ∃ y, ExecWithin w program x y (timeBound nt.length ts.length) ∧
      Spec x y n ℓ nt ts ess crt := by
  set f₀ := x.regs rFr with hf₀_def
  have hf_nk : Fits w (n * ts.length) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hn, hk, hcrtR, ← hf₀_def, hf1, hf_nk, hfit]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := nt.length) (T := 9 * ts.length + 10)
    (index := rVi) (limit := rNtLen) (body := outerBody)
    (OuterInv n f₀ ntBase crtBase numPtr nt ts crt x.mem) (fun _ h => h.ntLen_eq)
    (fun _ h hv => outer_step hNtNd hNtLt hNt hNtLe hCrt hCrtLe hNumLe hCrtMax hfit h hv)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hk], by wram_simp [hntB], by wram_simp [hntL], by wram_simp [hcrtR],
      by wram_simp [hnpR], by wram_simp, by wram_simp,
      by wram_simp [hcrtR, Nat.zero_mul, Nat.add_zero], by wram_simp,
      by wram_simp; exact MemUnchangedOutside.refl x.mem _ _,
      fun _ _ hlt => by wram_simp at hlt⟩)
    fun z ⟨hz, _⟩ => ?_
  refine ⟨by unfold timeBound; wram_simp; rw [Nat.mul_comm nt.length],
    ⟨hz.costPtr_eq, hz.fr_eq, ⟨le_rfl, ?_⟩, hz.frame,
      hZero.of_frontier_step hz.frame (by omega)⟩⟩
  intro v hv _ i hi _ _
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
  dsimp only
  rw [hz.filled u hu hu i hi]
  obtain ⟨hnum, hle⟩ :=
    hNum (crt nt[u] ts[i]) (hCrtMax _ (List.getElem_mem hu) _ (List.getElem_mem hi))
  exact ⟨hnum.frame fun p _ hp => hz.frame.eq_of_lt (by omega), by omega⟩

end FillCostPtrs

/-! ## `EssTableToCSR`: convert `HoldsEssTable` into `HoldsEssCSR` -/

namespace EssTableToCSR

/-- Input: terminal count `k` (preserved). -/
abbrev rK : Fin 16 := 0
/-- Input: non-terminal count `ntLen` (preserved). -/
abbrev rNtLen : Fin 16 := 1
/-- Input: base address of terminal list `ts` (preserved). -/
abbrev rTermPtr : Fin 16 := 2
/-- Input: base address of `ntLen × k` table `essG` (preserved). -/
abbrev rEssG : Fin 16 := 3
/-- Input/output: memory frontier `fr`. -/
abbrev rFr : Fin 16 := 4
/-- Output: base address of CSR offset array `essOff` (`ntLen + 1` words). -/
abbrev rEssOff : Fin 16 := 5
/-- Output: base address of CSR target array `essTgt`. -/
abbrev rEssTgt : Fin 16 := 6
/-- Outer loop index `vi`. -/
abbrev rVi : Fin 16 := 7
/-- Inner loop index `ti`. -/
abbrev rTi : Fin 16 := 8
/-- Running total of emitted targets `cnt`. -/
abbrev rCnt : Fin 16 := 9
/-- Base of current row in `essG`: `essG + vi * k`. -/
abbrev rRow : Fin 16 := 10
/-- Constant `0`. -/
abbrev rZero : Fin 16 := 11
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 12
/-- Scratch address 1. -/
abbrev rAddr1 : Fin 16 := 13
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 16 := 14
/-- Scratch value. -/
abbrev rVal : Fin 16 := 15

/-- Inner loop body: emit `ts[ti]` into `essTgt[cnt]` if `essG[vi, ti] ≠ 0`. -/
@[expose] def innerBody : Code .standard 16 := ram[
  rAddr1 ← rRow + rTi;
  rVal ← *rAddr1;
  if rZero < rVal then [
    rAddr1 ← rTermPtr + rTi;
    rVal ← *rAddr1;
    rAddr2 ← rEssTgt + rCnt;
    *rAddr2 ← rVal;
    rCnt ← rCnt + rOne
  ] else [
    rVal ← rZero
  ];
  rTi ← rTi + rOne ]

/-- Outer loop body: write `essOff[vi] := cnt` and emit row `vi`. -/
@[expose] def outerBody : Code .standard 16 := ram[
  rAddr1 ← rEssOff + rVi;
  *rAddr1 ← rCnt;
  rTi ← #0;
  while rTi < rK do [ ⟪innerBody⟫ ];
  rRow ← rRow + rK;
  rVi ← rVi + rOne ]

/-- Word-RAM routine converting `HoldsEssTable` into `HoldsEssCSR` at the frontier. -/
@[expose] def program : Code .standard 16 := ram[
  rZero ← #0;
  rOne ← #1;
  rEssOff ← rFr;
  rAddr1 ← rNtLen + rOne;
  rEssTgt ← rFr + rAddr1;
  rCnt ← #0;
  rRow ← rEssG;
  rVi ← #0;
  while rVi < rNtLen do [ ⟪outerBody⟫ ];
  rAddr1 ← rEssOff + rNtLen;
  *rAddr1 ← rCnt;
  rFr ← rEssTgt + rCnt ]

/-- `EssTableToCSR.program` is deterministic. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Instruction bound for `EssTableToCSR.program`. -/
@[expose] def timeBound (ntLen k : ℕ) : ℕ :=
  (12 * k + 10) * ntLen + 14

/-- The essential-terminal list function extracted from boolean predicate `P` in `ts`-order. -/
@[expose] def essFn (ts : List ℕ) (P : ℕ → ℕ → Bool) (v : ℕ) : List ℕ :=
  ts.filter (fun t => P v t)

/-- Postcondition of `EssTableToCSR.program`. -/
structure Spec (x y : Data 16) (ntBase : ℕ) (nt ts : List ℕ) (P : ℕ → ℕ → Bool) : Prop where
  /-- `rEssOff` points to `f₀`. -/
  essOff_eq : y.regs rEssOff = x.regs rFr
  /-- `rEssTgt` points to `f₀ + (nt.length + 1)`. -/
  essTgt_eq : y.regs rEssTgt = x.regs rFr + (nt.length + 1)
  /-- Final frontier equals `f₀ + (nt.length + 1) + essTotal nt (essFn ts P)`. -/
  fr_eq : y.regs rFr = x.regs rFr + (nt.length + 1) + essTotal nt (essFn ts P)
  /-- Frontier growth is at most `nt.length + 1 + nt.length * ts.length`. -/
  fr_le : y.regs rFr ≤ x.regs rFr + (nt.length + 1) + nt.length * ts.length
  /-- Holds the CSR table for `essFn ts P`. -/
  holdsCSR : HoldsEssCSR y.mem ntBase (x.regs rFr) (x.regs rFr + (nt.length + 1)) nt (essFn ts P)
  /-- Memory outside `[f₀, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr)
  /-- Zero-above invariant is preserved at `fr'`. -/
  zero_above : ZeroAbove y.mem (y.regs rFr)

/-- Inner-loop invariant for packing the essential terminals of vertex `nt[vi]` into CSR format. -/
private structure InnerInv (f₀ termPtr essGBase vi : ℕ) (nt ts : List ℕ) (P : ℕ → ℕ → Bool)
    (m₀ : ℕ → ℕ) (hvi : vi < nt.length) (ti : ℕ) (s : Data 16) : Prop where
  k_eq : s.regs rK = ts.length
  ntLen_eq : s.regs rNtLen = nt.length
  termPtr_eq : s.regs rTermPtr = termPtr
  essG_eq : s.regs rEssG = essGBase
  essOff_eq : s.regs rEssOff = f₀
  essTgt_eq : s.regs rEssTgt = f₀ + (nt.length + 1)
  vi_eq : s.regs rVi = vi
  row_eq : s.regs rRow = essGBase + vi * ts.length
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  cnt_eq : s.regs rCnt =
    essOffset nt (essFn ts P) vi + ((ts.take ti).filter (fun t => P nt[vi] t)).length
  frame : MemUnchangedOutside m₀ s.mem
    (f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi)
    (f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi +
      ((ts.take ti).filter (fun t => P nt[vi] t)).length)
  emitted : ∀ j (hj : j < ((ts.take ti).filter (fun t => P nt[vi] t)).length),
    s.mem (f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi + j) =
      ((ts.take ti).filter (fun t => P nt[vi] t))[j]'hj

/-- Total packed essential-terminal entries across the first `vi` rows is at most `vi * |ts|`. -/
private theorem essOffset_le_mul (nt ts : List ℕ) (P : ℕ → ℕ → Bool) (vi : ℕ) :
    essOffset nt (essFn ts P) vi ≤ vi * ts.length := by
  induction vi with
  | zero => simp only [essOffset_zero, Nat.zero_mul, le_rfl]
  | succ vi ih =>
    by_cases hvi : vi < nt.length
    · rw [essOffset_succ hvi, Nat.add_mul, Nat.one_mul]
      have hle : (essFn ts P nt[vi]).length ≤ ts.length := List.length_filter_le _ _
      omega
    · have hge : nt.length ≤ vi := by omega
      have heq : essOffset nt (essFn ts P) (vi + 1) = essOffset nt (essFn ts P) vi := by
        simp only [essOffset, List.take_of_length_le hge,
          List.take_of_length_le (Nat.le_succ_of_le hge)]
      rw [heq, Nat.add_mul, Nat.one_mul]; omega

/-- Helper: `P nt[vi] ts[ti] = true` branch of `EssTableToCSR.inner_step`. -/
private theorem inner_step_emit {w f₀ termPtr essGBase vi ti : ℕ} {nt ts : List ℕ}
    {P : ℕ → ℕ → Bool} {m₀ : ℕ → ℕ} {hvi : vi < nt.length} {s : Data 16}
    (hti_eq : s.regs rTi = ti)
    (hs : InnerInv f₀ termPtr essGBase vi nt ts P m₀ hvi ti s)
    (hti : ti < ts.length) (hp : P nt[vi] ts[ti] = true)
    (hread_g : s.mem (essGBase + vi * ts.length + ti) = 1)
    (hread_t : s.mem (termPtr + ti) = ts[ti])
    (hf_g : Fits w (essGBase + vi * ts.length + ti))
    (hf_t : Fits w (termPtr + ti))
    (hf_w : Fits w (f₀ + (nt.length + 1) +
      (essOffset nt (essFn ts P) vi + ((ts.take ti).filter (fun t => P nt[vi] t)).length)))
    (hf_c1 : Fits w
      (essOffset nt (essFn ts P) vi + ((ts.take ti).filter (fun t => P nt[vi] t)).length + 1))
    (hf_t1 : Fits w (ti + 1)) :
    ∃ z, ExecWithin w innerBody s z 10 ∧
      InnerInv f₀ termPtr essGBase vi nt ts P m₀ hvi (ti + 1) z ∧ z.regs rTi = ti + 1 := by
  have hpf : (ts.take (ti + 1)).filter (fun t => P nt[vi] t) =
      (ts.take ti).filter (fun t => P nt[vi] t) ++ [ts[ti]] := by
    rw [List.take_succ_eq_append_getElem hti, List.filter_append]
    simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil]
  have hlen' : ((ts.take (ti + 1)).filter (fun t => P nt[vi] t)).length =
      ((ts.take ti).filter (fun t => P nt[vi] t)).length + 1 := by
    rw [hpf, List.length_append, List.length_singleton]
  refine WP.exists_execWithin ?_; unfold innerBody
  wram_exec [hti_eq, hs.row_eq, hs.zero_eq, hs.termPtr_eq, hs.essTgt_eq, hs.cnt_eq, hs.one_eq,
    hread_g, hread_t, hf_g, hf_t, hf_w, hf_c1, hf_t1]
  refine ⟨⟨by wram_simp [hs.k_eq], by wram_simp [hs.ntLen_eq], by wram_simp [hs.termPtr_eq],
    by wram_simp [hs.essG_eq], by wram_simp [hs.essOff_eq], by wram_simp [hs.essTgt_eq],
    by wram_simp [hs.vi_eq], by wram_simp [hs.row_eq], by wram_simp [hs.zero_eq],
    by wram_simp [hs.one_eq], by wram_simp [hlen']; omega, ?_, ?_⟩, by wram_simp⟩
  · rw [hlen']; simp only [Data.set, Data.write]
    exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)
  · intro j hj; simp only [Data.set, Data.write]; simp only [hlen'] at hj
    by_cases hjp : j = ((ts.take ti).filter (fun t => P nt[vi] t)).length
    · subst hjp
      have haddr : f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi +
          ((ts.take ti).filter (fun t => P nt[vi] t)).length =
          f₀ + (nt.length + 1) +
            (essOffset nt (essFn ts P) vi +
              ((ts.take ti).filter (fun t => P nt[vi] t)).length) := by omega
      rw [haddr, Function.update_self]
      simp only [hpf, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    · rw [Function.update_of_ne (by omega)]
      have hj' : j < ((ts.take ti).filter (fun t => P nt[vi] t)).length := by omega
      simpa only [hpf, List.getElem_append_left hj'] using hs.emitted j hj'

/-- One inner iteration appends terminal `ti` if `essG[vi, ti] = 1`. -/
private theorem inner_step {w f₀ termPtr essGBase vi : ℕ} {nt ts : List ℕ}
    {P : ℕ → ℕ → Bool} {m₀ : ℕ → ℕ} {hvi : vi < nt.length}
    (hTerm : Block.HoldsList termPtr ts m₀) (hTermLe : termPtr + ts.length ≤ f₀)
    (hEssG : HoldsEssTable m₀ essGBase nt ts P)
    (hEssGLe : essGBase + nt.length * ts.length ≤ f₀)
    (hfit : Fits w (f₀ + (nt.length + 1) + nt.length * ts.length))
    {s : Data 16} (hs : InnerInv f₀ termPtr essGBase vi nt ts P m₀ hvi (s.regs rTi) s)
    (hti : s.regs rTi < ts.length) :
    ∃ z, ExecWithin w innerBody s z 10 ∧
      InnerInv f₀ termPtr essGBase vi nt ts P m₀ hvi (s.regs rTi + 1) z ∧
      z.regs rTi = s.regs rTi + 1 := by
  set ti := s.regs rTi with hti_def
  have hoff_le : essOffset nt (essFn ts P) vi ≤ vi * ts.length := essOffset_le_mul nt ts P vi
  have hplen : ((ts.take ti).filter (fun t => P nt[vi] t)).length ≤ ti :=
    (List.length_filter_le _ _).trans (List.length_take_le ti ts)
  have hvi_mul : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
  rw [Nat.add_mul, Nat.one_mul] at hvi_mul
  have hread_g : s.mem (essGBase + vi * ts.length + ti) = if P nt[vi] ts[ti] then 1 else 0 := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hEssG.entry vi hvi ti hti
  have hread_t : s.mem (termPtr + ti) = ts[ti] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hTerm.get ti hti
  have hf_g : Fits w (essGBase + vi * ts.length + ti) := hfit.of_le (by omega)
  have hf_t1 : Fits w (ti + 1) := hfit.of_le (by omega)
  by_cases hp : P nt[vi] ts[ti] = true
  · exact inner_step_emit hti_def.symm hs hti hp (by rw [hread_g, hp]; rfl) hread_t hf_g
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)) hf_t1
  · have hpf_b : P nt[vi] ts[ti] = false := Bool.eq_false_iff.mpr hp
    have hpf : (ts.take (ti + 1)).filter (fun t => P nt[vi] t) =
        (ts.take ti).filter (fun t => P nt[vi] t) := by
      rw [List.take_succ_eq_append_getElem hti, List.filter_append]
      simp only [List.filter_cons, hpf_b, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
    have hread_g0 : s.mem (essGBase + vi * ts.length + ti) = 0 := by rw [hread_g, hpf_b]; rfl
    refine WP.exists_execWithin ?_; unfold innerBody
    wram_exec [← hti_def, hs.row_eq, hs.zero_eq, hs.one_eq, hread_g0, hf_g, hf_t1]
    refine ⟨⟨by wram_simp [hs.k_eq], by wram_simp [hs.ntLen_eq], by wram_simp [hs.termPtr_eq],
      by wram_simp [hs.essG_eq], by wram_simp [hs.essOff_eq], by wram_simp [hs.essTgt_eq],
      by wram_simp [hs.vi_eq], by wram_simp [hs.row_eq], by wram_simp [hs.zero_eq],
      by wram_simp [hs.one_eq], by wram_simp [hpf, hs.cnt_eq],
      by wram_simp [hpf]; exact hs.frame,
      fun j hj => by wram_simp; simp only [hpf] at hj ⊢; exact hs.emitted j hj⟩, by wram_simp⟩

/-- Outer-loop invariant for building the CSR `essOffsets` and `essEntries` arrays for
`SplitCost`. -/
private structure OuterInv (f₀ termPtr essGBase : ℕ) (nt ts : List ℕ) (P : ℕ → ℕ → Bool)
    (m₀ : ℕ → ℕ) (vi : ℕ) (s : Data 16) : Prop where
  k_eq : s.regs rK = ts.length
  ntLen_eq : s.regs rNtLen = nt.length
  termPtr_eq : s.regs rTermPtr = termPtr
  essG_eq : s.regs rEssG = essGBase
  essOff_eq : s.regs rEssOff = f₀
  essTgt_eq : s.regs rEssTgt = f₀ + (nt.length + 1)
  cnt_eq : s.regs rCnt = essOffset nt (essFn ts P) vi
  row_eq : s.regs rRow = essGBase + vi * ts.length
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  frame : MemUnchangedOutside m₀ s.mem f₀
    (f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi)
  offs : ∀ u < vi, s.mem (f₀ + u) = essOffset nt (essFn ts P) u
  tgts : ∀ e (he : e < essOffset nt (essFn ts P) vi),
    s.mem (f₀ + (nt.length + 1) + e) =
      (nt.flatMap (essFn ts P))[e]'(by
        rw [length_flatMap_ess]; exact lt_of_lt_of_le he (essOffset_le_essTotal nt _ vi))

/-- Helper: preserves `offs` and `tgts` of `EssTableToCSR.OuterInv` after the inner loop. -/
private theorem outer_step_offs_tgts {f₀ termPtr essGBase vi : ℕ} {nt ts : List ℕ}
    {P : ℕ → ℕ → Bool} {m₀ : ℕ → ℕ} {s a u : Data 16} {hvi : vi < nt.length}
    (hs : OuterInv f₀ termPtr essGBase nt ts P m₀ vi s)
    (ha : a = (((s.set rAddr1 (f₀ + vi)).write (f₀ + vi) (essOffset nt (essFn ts P) vi)).set rTi 0))
    (hu : InnerInv f₀ termPtr essGBase vi nt ts P a.mem hvi ts.length u) :
    (∀ u' < vi + 1, u.mem (f₀ + u') = essOffset nt (essFn ts P) u') ∧
    (∀ e (he : e < essOffset nt (essFn ts P) (vi + 1)),
      u.mem (f₀ + (nt.length + 1) + e) =
        (nt.flatMap (essFn ts P))[e]'(by
          rw [length_flatMap_ess]
          exact lt_of_lt_of_le he (essOffset_le_essTotal nt _ (vi + 1)))) := by
  have hsucc := essOffset_succ (ess := essFn ts P) hvi
  have htk : ts.take ts.length = ts := List.take_length
  refine ⟨fun u' hu' => ?_, fun e he => ?_⟩
  · rw [hu.frame.eq_of_lt (by omega), ha]; simp only [Data.set, Data.write]
    by_cases huv : u' = vi
    · subst huv; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hs.offs u' (by omega)
  · by_cases hlt : e < essOffset nt (essFn ts P) vi
    · rw [hu.frame.eq_of_lt (by omega), ha]
      simp only [Data.set, Data.write, Function.update_of_ne (by omega :
        f₀ + (nt.length + 1) + e ≠ f₀ + vi)]
      exact hs.tgts e hlt
    · set j := e - essOffset nt (essFn ts P) vi
      have hj : j < (essFn ts P nt[vi]).length := by rw [hsucc] at he; omega
      have he_eq : e = essOffset nt (essFn ts P) vi + j := by omega
      have haddr : f₀ + (nt.length + 1) + e =
          f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi + j := by omega
      rw [haddr, hu.emitted j (by simpa only [htk, essFn] using hj)]
      simpa only [he_eq, htk, essFn] using
        (getElem_flatMap_ess (ps := nt) (ess := essFn ts P) hvi hj).symm

/-- One outer iteration packs row `vi` of `essG` into CSR format. -/
private theorem outer_step {w f₀ termPtr essGBase : ℕ} {nt ts : List ℕ}
    {P : ℕ → ℕ → Bool} {m₀ : ℕ → ℕ}
    (hTerm : Block.HoldsList termPtr ts m₀) (hTermLe : termPtr + ts.length ≤ f₀)
    (hEssG : HoldsEssTable m₀ essGBase nt ts P)
    (hEssGLe : essGBase + nt.length * ts.length ≤ f₀)
    (hfit : Fits w (f₀ + (nt.length + 1) + nt.length * ts.length))
    {s : Data 16} (hs : OuterInv f₀ termPtr essGBase nt ts P m₀ (s.regs rVi) s)
    (hvi : s.regs rVi < nt.length) :
    ∃ z, ExecWithin w outerBody s z (12 * ts.length + 8) ∧
      OuterInv f₀ termPtr essGBase nt ts P m₀ (s.regs rVi + 1) z ∧
      z.regs rVi = s.regs rVi + 1 := by
  set vi := s.regs rVi with hvi_def
  have hvi_mul : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
  rw [Nat.add_mul, Nat.one_mul] at hvi_mul
  refine WP.exists_execWithin ?_; unfold outerBody
  wram_exec [← hvi_def, hs.essOff_eq, hs.cnt_eq, hfit.of_le (u := f₀ + vi) (by omega)]
  refine WP.name fun a ha => ?_
  have ha_fr : MemUnchangedOutside m₀ a.mem f₀
      (f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi) := by
    rw [ha]; simp only [Data.set, Data.write]; exact hs.frame.update (by omega) (by omega)
  have ha_ti : a.regs rTi = 0 := by rw [ha]; wram_simp
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := ts.length) (T := 10)
    (index := rTi) (limit := rK) (body := innerBody)
    (InnerInv f₀ termPtr essGBase vi nt ts P a.mem hvi) (fun _ h => h.k_eq)
    (fun _ h ht => inner_step (hTerm.frame fun p _ hp => ha_fr.eq_of_lt (by omega)) hTermLe
      (hEssG.frame fun p _ hp => ha_fr.eq_of_lt (by omega)) hEssGLe hfit h ht)
    (by rw [ha_ti]; exact Nat.zero_le _)
    ⟨by rw [ha]; wram_simp [hs.k_eq], by rw [ha]; wram_simp [hs.ntLen_eq],
      by rw [ha]; wram_simp [hs.termPtr_eq], by rw [ha]; wram_simp [hs.essG_eq],
      by rw [ha]; wram_simp [hs.essOff_eq], by rw [ha]; wram_simp [hs.essTgt_eq],
      by rw [ha]; wram_simp [← hvi_def], by rw [ha]; wram_simp [hs.row_eq],
      by rw [ha]; wram_simp [hs.zero_eq], by rw [ha]; wram_simp [hs.one_eq],
      by rw [ha]; wram_simp [hs.cnt_eq, List.take_zero, List.filter_nil, List.length_nil],
      by rw [ha_ti]; simp only [List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
         exact MemUnchangedOutside.refl a.mem _ _,
      fun _ hj => by
        rw [ha_ti] at hj; simp only [List.take_zero, List.filter_nil, List.length_nil] at hj
        omega⟩)
    fun u ⟨hu, _⟩ => ?_
  wram_exec [hu.row_eq, hu.k_eq, hu.vi_eq, hu.one_eq,
    hfit.of_le (u := essGBase + vi * ts.length + ts.length) (by omega),
    hfit.of_le (u := vi + 1) (by omega)]
  have hsucc := essOffset_succ (ess := essFn ts P) hvi
  have htk : ts.take ts.length = ts := List.take_length
  have hu_cnt : u.regs rCnt = essOffset nt (essFn ts P) (vi + 1) := by
    rw [hu.cnt_eq, htk, hsucc]; rfl
  have hfr_all : MemUnchangedOutside m₀ u.mem f₀
      (f₀ + (nt.length + 1) + essOffset nt (essFn ts P) (vi + 1)) := by
    have h1 := ha_fr.mono le_rfl (by omega : f₀ + (nt.length + 1) + essOffset nt (essFn ts P) vi ≤
      f₀ + (nt.length + 1) + essOffset nt (essFn ts P) (vi + 1))
    have hu' := hu.frame; rw [htk] at hu'
    simpa only [min_self, max_self] using
      h1.trans (hu'.mono (lo' := f₀)
        (hi' := f₀ + (nt.length + 1) + essOffset nt (essFn ts P) (vi + 1))
        (by omega) (by rw [hsucc]; dsimp only [essFn]; omega))
  obtain ⟨hoffs', htgts'⟩ := outer_step_offs_tgts hs ha hu
  exact ⟨⟨by wram_simp [hu.k_eq], by wram_simp [hu.ntLen_eq], by wram_simp [hu.termPtr_eq],
      by wram_simp [hu.essG_eq], by wram_simp [hu.essOff_eq], by wram_simp [hu.essTgt_eq],
      by wram_simp [hu_cnt], by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
      by wram_simp [hu.zero_eq], by wram_simp [hu.one_eq], by wram_simp; exact hfr_all,
      by wram_simp; exact hoffs', by wram_simp; exact htgts'⟩, by wram_simp⟩

/-- Helper: builds `HoldsEssCSR` after the final sentinel offset write in `EssTableToCSR.exec`. -/
private theorem exec_holdsCSR {f₀ ntBase termPtr essGBase : ℕ} {nt ts : List ℕ}
    {P : ℕ → ℕ → Bool} {m₀ : ℕ → ℕ} {u : Data 16}
    (hNt : Block.HoldsList ntBase nt m₀) (hNtLe : ntBase + nt.length ≤ f₀)
    (hu : OuterInv f₀ termPtr essGBase nt ts P m₀ nt.length u) :
    let mem' := Function.update u.mem (f₀ + nt.length) (essTotal nt (essFn ts P))
    HoldsEssCSR mem' ntBase f₀ (f₀ + (nt.length + 1)) nt (essFn ts P) ∧
    MemUnchangedOutside m₀ mem' f₀ (f₀ + (nt.length + 1) + essTotal nt (essFn ts P)) := by
  intro mem'
  have hfr_all : MemUnchangedOutside m₀ mem' f₀
      (f₀ + (nt.length + 1) + essTotal nt (essFn ts P)) := by
    have h1 := hu.frame; rw [essOffset_length] at h1
    exact h1.update (by omega) (by omega)
  refine ⟨⟨hNt.frame fun p _ hp => hfr_all.eq_of_lt (by omega), fun i hi => ?_, fun e he => ?_⟩,
    hfr_all⟩
  · dsimp only [mem']
    by_cases hin : i = nt.length
    · subst hin; rw [Function.update_self, essOffset_length]
    · rw [Function.update_of_ne (by omega)]; exact hu.offs i (by omega)
  · dsimp only [mem']
    rw [Function.update_of_ne (by omega : f₀ + (nt.length + 1) + e ≠ f₀ + nt.length)]
    exact hu.tgts e (by rw [essOffset_length, ← length_flatMap_ess]; exact he)

/-- Execution specification of `EssTableToCSR.program`. -/
theorem exec {w ntBase termPtr essGBase : ℕ} {nt ts : List ℕ} {P : ℕ → ℕ → Bool}
    (x : Data 16)
    (hNt : Block.HoldsList ntBase nt x.mem) (hNtLe : ntBase + nt.length ≤ x.regs rFr)
    (hTerm : Block.HoldsList termPtr ts x.mem) (hTermLe : termPtr + ts.length ≤ x.regs rFr)
    (hEssG : HoldsEssTable x.mem essGBase nt ts P)
    (hEssGLe : essGBase + nt.length * ts.length ≤ x.regs rFr)
    (hZero : ZeroAbove x.mem (x.regs rFr))
    (hk : x.regs rK = ts.length) (hntL : x.regs rNtLen = nt.length)
    (htp : x.regs rTermPtr = termPtr) (heg : x.regs rEssG = essGBase)
    (hfit : Fits w (x.regs rFr + (nt.length + 1) + nt.length * ts.length)) :
    ∃ y, ExecWithin w program x y (timeBound nt.length ts.length) ∧
      Spec x y ntBase nt ts P := by
  set f₀ := x.regs rFr with hf₀_def
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_n1 : Fits w (nt.length + 1) := hfit.of_le (by omega)
  have hf_tgt : Fits w (f₀ + (nt.length + 1)) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold program
  wram_exec [hntL, heg, ← hf₀_def, hf1, hf_n1, hf_tgt]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := nt.length) (T := 12 * ts.length + 8)
    (index := rVi) (limit := rNtLen) (body := outerBody)
    (OuterInv f₀ termPtr essGBase nt ts P x.mem) (fun _ h => h.ntLen_eq)
    (fun _ h hv => outer_step hTerm hTermLe hEssG hEssGLe hfit h hv)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hk], by wram_simp [hntL], by wram_simp [htp], by wram_simp [heg],
      by wram_simp, by wram_simp, by wram_simp [essOffset_zero],
      by wram_simp [heg, Nat.zero_mul, Nat.add_zero],
      by wram_simp, by wram_simp,
      by wram_simp [essOffset_zero]; exact (MemUnchangedOutside.refl x.mem _ _),
      fun _ hlt => by wram_simp at hlt,
      fun _ he => by wram_simp [essOffset_zero] at he⟩)
    fun u ⟨hu, _⟩ => ?_
  have htot_le : essTotal nt (essFn ts P) ≤ nt.length * ts.length := by
    rw [← essOffset_length]; exact essOffset_le_mul nt ts P nt.length
  have hu_cnt : u.regs rCnt = essTotal nt (essFn ts P) := by rw [hu.cnt_eq, essOffset_length]
  wram_exec [hu.essOff_eq, hu.ntLen_eq, hu_cnt, hu.essTgt_eq,
    hfit.of_le (u := f₀ + nt.length) (by omega),
    hfit.of_le (u := f₀ + (nt.length + 1) + essTotal nt (essFn ts P)) (by omega)]
  obtain ⟨hcsr, hfr_all⟩ := exec_holdsCSR hNt hNtLe hu
  refine ⟨by unfold timeBound; wram_simp
             rw [show 12 * ts.length + 8 + 2 = 12 * ts.length + 10 by omega,
               Nat.mul_comm nt.length]; omega,
    ⟨by wram_simp [hu.essOff_eq, hf₀_def], by wram_simp [hu.essTgt_eq, hf₀_def],
      by wram_simp [hf₀_def], by wram_simp; omega,
      by simp only [Data.set, Data.write]; exact hcsr,
      by wram_simp; exact hfr_all,
      by wram_simp; exact hZero.of_frontier_step hfr_all (by omega)⟩⟩

end EssTableToCSR

/-! ## `ExtractPosTable`: compact `HoldsPosMatrix` (`n × k`) into `HoldsPosTable` (`nt × k`) -/

namespace ExtractPosTable

/-- Input: terminal count `k` (preserved). -/
abbrev rK : Fin 16 := 0
/-- Input: base address of `nt` (preserved). -/
abbrev rNtBase : Fin 16 := 1
/-- Input: length `nt.length` (preserved). -/
abbrev rNtLen : Fin 16 := 2
/-- Input: base address of `n × k` positivity matrix `posMat` (preserved). -/
abbrev rPosMat : Fin 16 := 3
/-- Input/output: memory frontier `fr`. -/
abbrev rFr : Fin 16 := 4
/-- Output: base address of `ntLen × k` table `alphaPos`. -/
abbrev rAlphaPos : Fin 16 := 5
/-- Outer loop index `vi`. -/
abbrev rVi : Fin 16 := 6
/-- Inner loop index `ti`. -/
abbrev rTi : Fin 16 := 7
/-- Base of row `v = nt[vi]` in `posMat`: `posMat + v * k`. -/
abbrev rSrcRow : Fin 16 := 8
/-- Base of row `vi` in `alphaPos`: `alphaPos + vi * k`. -/
abbrev rDstRow : Fin 16 := 9
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 10
/-- Scratch address 1. -/
abbrev rAddr1 : Fin 16 := 11
/-- Scratch address 2. -/
abbrev rAddr2 : Fin 16 := 12
/-- Scratch value. -/
abbrev rVal : Fin 16 := 13

/-- Inner loop body: copy `posMat[v, ti]` to `alphaPos[vi, ti]`. -/
@[expose] def innerBody : Code .standard 16 := ram[
  rAddr1 ← rSrcRow + rTi;
  rVal ← *rAddr1;
  rAddr2 ← rDstRow + rTi;
  *rAddr2 ← rVal;
  rTi ← rTi + rOne ]

/-- Outer loop body: copy row `v = nt[vi]` into row `vi`. -/
@[expose] def outerBody : Code .standard 16 := ram[
  rAddr1 ← rNtBase + rVi;
  rVal ← *rAddr1;
  rSrcRow ← rVal * rK;
  rSrcRow ← rPosMat + rSrcRow;
  rTi ← #0;
  while rTi < rK do [ ⟪innerBody⟫ ];
  rDstRow ← rDstRow + rK;
  rVi ← rVi + rOne ]

/-- Word-RAM routine compacting `HoldsPosMatrix` into `HoldsPosTable` at the frontier. -/
@[expose] def program : Code .standard 16 := ram[
  rOne ← #1;
  rAlphaPos ← rFr;
  rAddr1 ← rNtLen * rK;
  rFr ← rFr + rAddr1;
  rDstRow ← rAlphaPos;
  rVi ← #0;
  while rVi < rNtLen do [ ⟪outerBody⟫ ] ]

/-- `ExtractPosTable.program` is deterministic. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Instruction bound for `ExtractPosTable.program`. -/
@[expose] def timeBound (ntLen k : ℕ) : ℕ :=
  (7 * k + 12) * ntLen + 8

/-- Postcondition of `ExtractPosTable.program`. -/
structure Spec (x y : Data 16) (nt ts : List ℕ) (α : List (List ℕ)) : Prop where
  /-- `rAlphaPos` points to the input frontier `f₀`. -/
  alphaPos_eq : y.regs rAlphaPos = x.regs rFr
  /-- Final frontier equals `f₀ + nt.length * ts.length`. -/
  fr_eq : y.regs rFr = x.regs rFr + nt.length * ts.length
  /-- Compacted `nt × k` table satisfies `HoldsPosTable`. -/
  holdsPos : HoldsPosTable y.mem (x.regs rFr) nt ts α
  /-- Memory outside `[f₀, f₀ + nt.length * ts.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (x.regs rFr + nt.length * ts.length)
  /-- Zero-above invariant is preserved at `f₀ + nt.length * ts.length`. -/
  zero_above : ZeroAbove y.mem (x.regs rFr + nt.length * ts.length)

/-- Inner-loop invariant for marking positive `α[v, t] > 0` entries in row `vi`. -/
private structure InnerInv (f₀ ntBase posMat vi : ℕ) (nt ts : List ℕ) (α : List (List ℕ))
    (m₀ : ℕ → ℕ) (hvi : vi < nt.length) (ti : ℕ) (s : Data 16) : Prop where
  k_eq : s.regs rK = ts.length
  ntBase_eq : s.regs rNtBase = ntBase
  ntLen_eq : s.regs rNtLen = nt.length
  posMat_eq : s.regs rPosMat = posMat
  fr_eq : s.regs rFr = f₀ + nt.length * ts.length
  alphaPos_eq : s.regs rAlphaPos = f₀
  vi_eq : s.regs rVi = vi
  srcRow_eq : s.regs rSrcRow = posMat + nt[vi] * ts.length
  dstRow_eq : s.regs rDstRow = f₀ + vi * ts.length
  one_eq : s.regs rOne = 1
  frame : MemUnchangedOutside m₀ s.mem (f₀ + vi * ts.length) (f₀ + vi * ts.length + ti)
  copied : ∀ j (hj : j < ts.length), j < ti →
    s.mem (f₀ + vi * ts.length + j) = if 0 < MaxFlow.entry α nt[vi] ts[j] then 1 else 0

/-- One inner iteration sets `alphaPos[vi, ti] = 1` iff the multi-word entry `α[v, t]` is
nonzero. -/
private theorem inner_step {w n f₀ ntBase posMat vi : ℕ} {nt ts : List ℕ} {α : List (List ℕ)}
    {m₀ : ℕ → ℕ} {hvi : vi < nt.length}
    (hvlt : nt[vi] < n)
    (hPos : HoldsPosMatrix m₀ posMat n ts.length ts α)
    (hPosLe : posMat + n * ts.length ≤ f₀)
    (hfit : Fits w (f₀ + nt.length * ts.length))
    {s : Data 16} (hs : InnerInv f₀ ntBase posMat vi nt ts α m₀ hvi (s.regs rTi) s)
    (hti : s.regs rTi < ts.length) :
    ∃ z, ExecWithin w innerBody s z 5 ∧
      InnerInv f₀ ntBase posMat vi nt ts α m₀ hvi (s.regs rTi + 1) z ∧
      z.regs rTi = s.regs rTi + 1 := by
  set ti := s.regs rTi with hti_def
  have hv_row : (nt[vi] + 1) * ts.length ≤ n * ts.length := Nat.mul_le_mul_right _ hvlt
  rw [Nat.add_mul, Nat.one_mul] at hv_row
  have hvi_row : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
  rw [Nat.add_mul, Nat.one_mul] at hvi_row
  have hread : s.mem (posMat + nt[vi] * ts.length + ti) =
      if 0 < MaxFlow.entry α nt[vi] ts[ti] then 1 else 0 := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hPos.at_entry nt[vi] hvlt ti hti hti
  have hf_r : Fits w (posMat + nt[vi] * ts.length + ti) := hfit.of_le (by omega)
  have hf_w : Fits w (f₀ + vi * ts.length + ti) := hfit.of_le (by omega)
  have hf_t1 : Fits w (ti + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold innerBody
  wram_exec [← hti_def, hs.srcRow_eq, hs.dstRow_eq, hs.one_eq, hread, hf_r, hf_w, hf_t1]
  refine ⟨⟨by wram_simp [hs.k_eq], by wram_simp [hs.ntBase_eq], by wram_simp [hs.ntLen_eq],
    by wram_simp [hs.posMat_eq], by wram_simp [hs.fr_eq], by wram_simp [hs.alphaPos_eq],
    by wram_simp [hs.vi_eq], by wram_simp [hs.srcRow_eq], by wram_simp [hs.dstRow_eq],
    by wram_simp [hs.one_eq],
    by wram_simp [Data.write]
       exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega),
    fun j hj hlt => ?_⟩, by wram_simp⟩
  simp only [Data.set, Data.write]
  by_cases hjt : j = ti
  · subst hjt; rw [Function.update_self]
  · rw [Function.update_of_ne (by omega)]; exact hs.copied j hj (by omega)

/-- Outer-loop invariant for filling the boolean matrix
`alphaPos[vi, ti] = decide (0 < α[v, t])`. -/
private structure OuterInv (f₀ ntBase posMat : ℕ) (nt ts : List ℕ) (α : List (List ℕ))
    (m₀ : ℕ → ℕ) (vi : ℕ) (s : Data 16) : Prop where
  k_eq : s.regs rK = ts.length
  ntBase_eq : s.regs rNtBase = ntBase
  ntLen_eq : s.regs rNtLen = nt.length
  posMat_eq : s.regs rPosMat = posMat
  fr_eq : s.regs rFr = f₀ + nt.length * ts.length
  alphaPos_eq : s.regs rAlphaPos = f₀
  dstRow_eq : s.regs rDstRow = f₀ + vi * ts.length
  one_eq : s.regs rOne = 1
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + vi * ts.length)
  copied : ∀ u (hu : u < nt.length), u < vi → ∀ j (hj : j < ts.length),
    s.mem (f₀ + u * ts.length + j) = if 0 < MaxFlow.entry α nt[u] ts[j] then 1 else 0

/-- One outer iteration fills row `vi` of `alphaPos`. -/
private theorem outer_step {w n f₀ ntBase posMat : ℕ} {nt ts : List ℕ} {α : List (List ℕ)}
    {m₀ : ℕ → ℕ}
    (hNtLt : ∀ v ∈ nt, v < n)
    (hNt : Block.HoldsList ntBase nt m₀) (hNtLe : ntBase + nt.length ≤ f₀)
    (hPos : HoldsPosMatrix m₀ posMat n ts.length ts α) (hPosLe : posMat + n * ts.length ≤ f₀)
    (hfit : Fits w (f₀ + nt.length * ts.length))
    {s : Data 16} (hs : OuterInv f₀ ntBase posMat nt ts α m₀ (s.regs rVi) s)
    (hvi : s.regs rVi < nt.length) :
    ∃ z, ExecWithin w outerBody s z (7 * ts.length + 10) ∧
      OuterInv f₀ ntBase posMat nt ts α m₀ (s.regs rVi + 1) z ∧
      z.regs rVi = s.regs rVi + 1 := by
  set vi := s.regs rVi with hvi_def
  have hvlt : nt[vi] < n := hNtLt _ (List.getElem_mem hvi)
  have hv_row : (nt[vi] + 1) * ts.length ≤ n * ts.length := Nat.mul_le_mul_right _ hvlt
  rw [Nat.add_mul, Nat.one_mul] at hv_row
  have hvi_row : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
  rw [Nat.add_mul, Nat.one_mul] at hvi_row
  have hread_v : s.mem (ntBase + vi) = nt[vi] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hNt.get vi hvi
  have hf_nt : Fits w (ntBase + vi) := hfit.of_le (by omega)
  have hf_vk : Fits w (nt[vi] * ts.length) := hfit.of_le (by omega)
  have hf_sr : Fits w (posMat + nt[vi] * ts.length) := hfit.of_le (by omega)
  have hf_dr : Fits w (f₀ + vi * ts.length + ts.length) := hfit.of_le (by omega)
  have hf_vi1 : Fits w (vi + 1) := hfit.of_le (by omega)
  have hPos_s : HoldsPosMatrix s.mem posMat n ts.length ts α :=
    ⟨fun v hv i hi hik => by
      have h1 : (v + 1) * ts.length ≤ n * ts.length := Nat.mul_le_mul_right _ hv
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [hs.frame.eq_of_lt (by omega)]; exact hPos.at_entry v hv i hi hik⟩
  refine WP.exists_execWithin ?_
  unfold outerBody
  wram_exec [← hvi_def, hs.ntBase_eq, hs.k_eq, hs.posMat_eq, hread_v, hf_nt, hf_vk, hf_sr]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := ts.length) (T := 5)
    (index := rTi) (limit := rK) (body := innerBody)
    (InnerInv f₀ ntBase posMat vi nt ts α s.mem hvi) (fun _ h => h.k_eq)
    (fun _ h ht => inner_step hvlt hPos_s hPosLe hfit h ht)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hs.k_eq], by wram_simp [hs.ntBase_eq], by wram_simp [hs.ntLen_eq],
      by wram_simp [hs.posMat_eq], by wram_simp [hs.fr_eq], by wram_simp [hs.alphaPos_eq],
      by wram_simp [← hvi_def], by wram_simp, by wram_simp [hs.dstRow_eq],
      by wram_simp [hs.one_eq], by wram_simp; exact MemUnchangedOutside.refl s.mem _ _,
      fun _ _ hlt => by wram_simp at hlt⟩)
    fun u ⟨hu, _⟩ => ?_
  wram_exec [hu.dstRow_eq, hu.k_eq, hu.vi_eq, hu.one_eq, hf_dr, hf_vi1]
  have hfr_all : MemUnchangedOutside m₀ u.mem f₀ (f₀ + (vi + 1) * ts.length) := by
    have h1 := hs.frame.trans_adj hu.frame (by omega) (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact h1
  refine ⟨⟨by wram_simp [hu.k_eq], by wram_simp [hu.ntBase_eq], by wram_simp [hu.ntLen_eq],
      by wram_simp [hu.posMat_eq], by wram_simp [hu.fr_eq], by wram_simp [hu.alphaPos_eq],
      by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega, by wram_simp [hu.one_eq],
      by wram_simp; exact hfr_all, fun u' hu' hlt j hj => ?_⟩, by wram_simp⟩
  wram_simp
  by_cases huv : u' = vi
  · subst huv; exact hu.copied j hj hj
  · have h1 : (u' + 1) * ts.length ≤ vi * ts.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [hu.frame.eq_of_lt (by omega)]; exact hs.copied u' hu' (by omega) j hj

/-- Execution specification of `ExtractPosTable.program`. -/
theorem exec {w n ntBase posMat : ℕ} {nt ts : List ℕ} {α : List (List ℕ)} (x : Data 16)
    (hNtLt : ∀ v ∈ nt, v < n)
    (hNt : Block.HoldsList ntBase nt x.mem) (hNtLe : ntBase + nt.length ≤ x.regs rFr)
    (hPos : HoldsPosMatrix x.mem posMat n ts.length ts α)
    (hPosLe : posMat + n * ts.length ≤ x.regs rFr)
    (hZero : ZeroAbove x.mem (x.regs rFr))
    (hk : x.regs rK = ts.length) (hntB : x.regs rNtBase = ntBase)
    (hntL : x.regs rNtLen = nt.length) (hpm : x.regs rPosMat = posMat)
    (hfit : Fits w (x.regs rFr + nt.length * ts.length)) (hf1 : Fits w 1) :
    ∃ y, ExecWithin w program x y (timeBound nt.length ts.length) ∧
      Spec x y nt ts α := by
  set f₀ := x.regs rFr with hf₀_def
  have hf_ntk : Fits w (nt.length * ts.length) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hk, hntL, ← hf₀_def, hf1, hf_ntk, hfit]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := nt.length) (T := 7 * ts.length + 10)
    (index := rVi) (limit := rNtLen) (body := outerBody)
    (OuterInv f₀ ntBase posMat nt ts α x.mem) (fun _ h => h.ntLen_eq)
    (fun _ h hv => outer_step hNtLt hNt hNtLe hPos hPosLe hfit h hv)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hk], by wram_simp [hntB], by wram_simp [hntL], by wram_simp [hpm],
      by wram_simp, by wram_simp, by wram_simp [Nat.zero_mul, Nat.add_zero], by wram_simp,
      by wram_simp; exact MemUnchangedOutside.refl x.mem _ _,
      fun _ _ hlt => by wram_simp at hlt⟩)
    fun z ⟨hz, _⟩ => ?_
  refine ⟨by unfold timeBound; wram_simp; rw [Nat.mul_comm nt.length],
    ⟨hz.alphaPos_eq, hz.fr_eq, ⟨fun vi hvi ti hti => ?_⟩, hz.frame,
      hZero.of_frontier_step hz.frame (by omega)⟩⟩
  rw [hz.copied vi hvi hvi ti hti]
  by_cases hpos : 0 < MaxFlow.entry α nt[vi] ts[ti]
  · simp only [hpos, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => Nat.zero_lt_one⟩
  · simp only [hpos, ↓reduceIte]
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), False.elim⟩

end ExtractPosTable

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
