/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Shared layout lemmas and scanning routines for word-RAM I/O

This file supplies the shared pure lemmas and structured word-RAM subroutines used by
`RAM/IO/Answer.lean` and `RAM/IO/Input.lean`:

* Offset and length lemmas for flat-mapped lists of base-`2 ^ ℓ` integers
  (`encodeIntOffset`, `encodeNumOffset`, `holdsInt_of_holdsList_flatMap`,
  `holdsNum_of_holdsList_flatMap`).
* `IndexInts`: scans `cnt` consecutive `MinCostFlow.encodeInt ℓ` numbers starting at `cur` and
  writes their `cnt` starting addresses at the frontier `fr` in `9 * cnt + 5` instructions
  (`O(1)` per integer by reading its digit count).
* `BuildOffsets`: reads `n` contiguous out-degrees from `degSrc` and writes the `n + 1` CSR
  prefix-sum offsets `fwdOffset adj 0, …, fwdOffset adj n` at the frontier `fr` in `8 * n + 8`
  instructions, returning `m = edgeCount adj`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.IO

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Offsets and lengths of flat-mapped multiword numbers -/

/-- Starting word offset of the `j`-th encoded integer in `zs.flatMap (MinCostFlow.encodeInt ℓ)`. -/
@[expose] def encodeIntOffset (ℓ : ℕ) (zs : List ℤ) (j : ℕ) : ℕ :=
  ((zs.take j).flatMap (MinCostFlow.encodeInt ℓ)).length

/-- Starting word offset of the `j`-th encoded natural number in `xs.flatMap (encodeNum ℓ)`. -/
@[expose] def encodeNumOffset (ℓ : ℕ) (xs : List ℕ) (j : ℕ) : ℕ :=
  ((xs.take j).flatMap (encodeNum ℓ)).length

/-- `encodeIntOffset ℓ zs 0 = 0`. -/
theorem encodeIntOffset_zero (ℓ : ℕ) (zs : List ℤ) : encodeIntOffset ℓ zs 0 = 0 := by
  simp only [encodeIntOffset, List.take_zero, List.flatMap_nil, List.length_nil]

/-- `encodeNumOffset ℓ xs 0 = 0`. -/
theorem encodeNumOffset_zero (ℓ : ℕ) (xs : List ℕ) : encodeNumOffset ℓ xs 0 = 0 := by
  simp only [encodeNumOffset, List.take_zero, List.flatMap_nil, List.length_nil]

/-- `encodeIntOffset` at `zs.length` equals the total encoded length. -/
theorem encodeIntOffset_length (ℓ : ℕ) (zs : List ℤ) :
    encodeIntOffset ℓ zs zs.length = (zs.flatMap (MinCostFlow.encodeInt ℓ)).length := by
  simp only [encodeIntOffset, List.take_length]

/-- `encodeNumOffset` at `xs.length` equals the total encoded length. -/
theorem encodeNumOffset_length (ℓ : ℕ) (xs : List ℕ) :
    encodeNumOffset ℓ xs xs.length = (xs.flatMap (encodeNum ℓ)).length := by
  simp only [encodeNumOffset, List.take_length]

/-- Recurrence for `encodeIntOffset` at `j + 1` when `j < zs.length`. -/
theorem encodeIntOffset_succ {ℓ : ℕ} {zs : List ℤ} {j : ℕ} (hj : j < zs.length) :
    encodeIntOffset ℓ zs (j + 1) = encodeIntOffset ℓ zs j + 2 + intDigits ℓ zs[j] := by
  simp only [encodeIntOffset, List.take_succ_eq_append_getElem hj, List.flatMap_append,
    List.flatMap_singleton, List.length_append, encodeInt_length]
  omega

/-- Recurrence for `encodeNumOffset` at `j + 1` when `j < xs.length`. -/
theorem encodeNumOffset_succ {ℓ : ℕ} {xs : List ℕ} {j : ℕ} (hj : j < xs.length) :
    encodeNumOffset ℓ xs (j + 1) = encodeNumOffset ℓ xs j + 2 + numDigits ℓ xs[j] := by
  simp only [encodeNumOffset, List.take_succ_eq_append_getElem hj, List.flatMap_append,
    List.flatMap_singleton, List.length_append, encodeNum_length]
  omega

/-- `encodeIntOffset` on cast natural numbers agrees with `encodeNumOffset`. -/
theorem encodeIntOffset_map_natCast (ℓ : ℕ) (xs : List ℕ) (j : ℕ) :
    encodeIntOffset ℓ (xs.map (Int.ofNat)) j = encodeNumOffset ℓ xs j := by
  simp only [encodeIntOffset, encodeNumOffset, ← List.map_take, List.flatMap_map]
  rfl

/-- `flatMap (encodeInt ℓ)` on cast natural numbers equals `flatMap (encodeNum ℓ)`. -/
theorem flatMap_encodeInt_map_natCast (ℓ : ℕ) (xs : List ℕ) :
    (xs.map Int.ofNat).flatMap (MinCostFlow.encodeInt ℓ) = xs.flatMap (encodeNum ℓ) := by
  rw [List.flatMap_map]
  rfl

/-- Monotonicity of `encodeIntOffset`. -/
theorem encodeIntOffset_mono (ℓ : ℕ) (zs : List ℤ) {i j : ℕ} (hij : i ≤ j) :
    encodeIntOffset ℓ zs i ≤ encodeIntOffset ℓ zs j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hle := ih (Nat.lt_succ_iff.mp hlt)
      by_cases hj : j < zs.length
      · rw [encodeIntOffset_succ hj]; omega
      · have hge : zs.length ≤ j := Nat.le_of_not_lt hj
        simp only [encodeIntOffset, List.take_of_length_le hge,
          List.take_of_length_le (Nat.le_succ_of_le hge)] at hle ⊢
        exact hle

/-- Every prefix offset is at most the total flat-mapped length. -/
theorem encodeIntOffset_le (ℓ : ℕ) (zs : List ℤ) (j : ℕ) :
    encodeIntOffset ℓ zs j ≤ (zs.flatMap (MinCostFlow.encodeInt ℓ)).length := by
  by_cases hj : j ≤ zs.length
  · rw [← encodeIntOffset_length ℓ zs]
    exact encodeIntOffset_mono ℓ zs hj
  · simp only [encodeIntOffset, List.take_of_length_le (Nat.le_of_not_le hj), le_refl]

/-- Every prefix `encodeNumOffset ℓ xs j` is at most `(xs.flatMap (encodeNum ℓ)).length`. -/
theorem encodeNumOffset_le (ℓ : ℕ) (xs : List ℕ) (j : ℕ) :
    encodeNumOffset ℓ xs j ≤ (xs.flatMap (encodeNum ℓ)).length := by
  rw [← encodeIntOffset_map_natCast, ← flatMap_encodeInt_map_natCast]
  exact encodeIntOffset_le ℓ (xs.map Int.ofNat) j

/-- Strict monotonicity of `encodeIntOffset` on valid indices (each integer takes at least 2 words).
-/
theorem encodeIntOffset_lt_total {ℓ : ℕ} {zs : List ℤ} {j : ℕ} (hj : j < zs.length) :
    encodeIntOffset ℓ zs j < (zs.flatMap (MinCostFlow.encodeInt ℓ)).length := by
  have h1 := encodeIntOffset_succ (ℓ := ℓ) hj
  have h2 := encodeIntOffset_le ℓ zs (j + 1)
  omega

/-- Exact length of `zs.flatMap (MinCostFlow.encodeInt ℓ)`. -/
theorem length_flatMap_encodeInt (ℓ : ℕ) (zs : List ℤ) :
    (zs.flatMap (MinCostFlow.encodeInt ℓ)).length =
      2 * zs.length + (zs.map (intDigits ℓ)).sum := by
  induction zs with
  | nil => simp only [List.flatMap_nil, List.length_nil, mul_zero, List.map_nil, List.sum_nil,
      add_zero]
  | cons z tl ih =>
    simp only [List.flatMap_cons, List.length_append, encodeInt_length, ih, List.length_cons,
      List.map_cons, List.sum_cons]
    omega

/-- Exact length of `xs.flatMap (encodeNum ℓ)`. -/
theorem length_flatMap_encodeNum (ℓ : ℕ) (xs : List ℕ) :
    (xs.flatMap (encodeNum ℓ)).length = 2 * xs.length + (xs.map (numDigits ℓ)).sum := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, mul_zero, List.map_nil, List.sum_nil,
      add_zero]
  | cons x tl ih =>
    simp only [List.flatMap_cons, List.length_append, encodeNum_length, ih, List.length_cons,
      List.map_cons, List.sum_cons]
    omega

/-- Each encoded integer contributes at least 2 words. -/
theorem two_mul_length_le_flatMap_encodeInt (ℓ : ℕ) (zs : List ℤ) :
    2 * zs.length ≤ (zs.flatMap (MinCostFlow.encodeInt ℓ)).length := by
  rw [length_flatMap_encodeInt]; omega

/-- Each encoded natural number contributes at least 2 words. -/
theorem two_mul_length_le_flatMap_encodeNum (ℓ : ℕ) (xs : List ℕ) :
    2 * xs.length ≤ (xs.flatMap (encodeNum ℓ)).length := by
  rw [length_flatMap_encodeNum]; omega

/-- Extracting the `j`-th `HoldsInt` from a contiguous `flatMap (encodeInt ℓ)` block. -/
theorem holdsInt_of_holdsList_flatMap {mem : ℕ → ℕ} {base ℓ : ℕ} {zs : List ℤ}
    (h : Block.HoldsList base (zs.flatMap (MinCostFlow.encodeInt ℓ)) mem)
    {j : ℕ} (hj : j < zs.length) :
    HoldsInt mem (base + encodeIntOffset ℓ zs j) ℓ zs[j] := by
  have hsplit : zs = zs.take j ++ zs[j] :: zs.drop (j + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hflat : zs.flatMap (MinCostFlow.encodeInt ℓ) =
      (zs.take j).flatMap (MinCostFlow.encodeInt ℓ) ++
        (MinCostFlow.encodeInt ℓ zs[j] ++ (zs.drop (j + 1)).flatMap (MinCostFlow.encodeInt ℓ)) := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
  rw [hflat, Block.holdsList_append_iff, Block.holdsList_append_iff] at h
  exact h.right.left

/-- Extracting the `j`-th `HoldsNum` from a contiguous `flatMap (encodeNum ℓ)` block. -/
theorem holdsNum_of_holdsList_flatMap {mem : ℕ → ℕ} {base ℓ : ℕ} {xs : List ℕ}
    (h : Block.HoldsList base (xs.flatMap (encodeNum ℓ)) mem)
    {j : ℕ} (hj : j < xs.length) :
    HoldsNum mem (base + encodeNumOffset ℓ xs j) ℓ xs[j] := by
  have hcast : Block.HoldsList base ((xs.map Int.ofNat).flatMap (MinCostFlow.encodeInt ℓ)) mem := by
    rwa [flatMap_encodeInt_map_natCast]
  have hi := holdsInt_of_holdsList_flatMap hcast (j := j) (by simp only [List.length_map]; exact hj)
  rw [encodeIntOffset_map_natCast, List.getElem_map] at hi
  exact hi

/-- In `Data.init input`, every memory cell at or above `input.length + 1` holds `0`. -/
theorem zeroAbove_init {r : ℕ} (input : List ℕ) :
    ZeroAbove (Data.init input : Data r).mem (input.length + 1) := by
  intro a ha
  cases a with
  | zero => omega
  | succ b =>
    rw [Data.init_mem_succ]
    simp only [List.getD, List.getElem?_eq_none (by omega : input.length ≤ b), Option.getD_none]

/-! ## Subroutine `IndexInts`: index `cnt` consecutive encoded integers in `O(cnt + 1)` -/

namespace IndexInts

/-- Input/output cursor into the flat-mapped integer sequence. -/
abbrev cur : Fin 8 := 0
/-- Number of integers to index (preserved). -/
abbrev cnt : Fin 8 := 1
/-- Frontier address (advanced by `cnt`). -/
abbrev fr : Fin 8 := 2
/-- Output: base address of the written address array (initial `fr`). -/
abbrev outArr : Fin 8 := 3
/-- Loop index. -/
abbrev idx : Fin 8 := 4
/-- Constant `1`. -/
abbrev one : Fin 8 := 5
/-- Scratch digit count. -/
abbrev len : Fin 8 := 6
/-- Scratch pointer. -/
abbrev tmp : Fin 8 := 7

/-- Loop body: record `cur` at `*fr`, then skip the integer at `cur` in `O(1)`. -/
@[expose] def body : Code .standard 8 := ram[
  *fr ← cur;
  fr ← fr + one;
  tmp ← cur + one;
  len ← *tmp;
  cur ← tmp + one;
  cur ← cur + len;
  idx ← idx + one ]

/-- Index `cnt` consecutive `encodeInt`-encoded integers starting at `cur` into an array at `fr`. -/
@[expose] def program : Code .standard 8 := ram[
  outArr ← fr;
  one ← #1;
  idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- `IndexInts.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `IndexInts.program`. -/
structure Spec (x y : Data 8) (ℓ : ℕ) (zs : List ℤ) : Prop where
  /-- `outArr` holds the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Frontier advances by `zs.length`. -/
  fr_eq : y.regs fr = x.regs fr + zs.length
  /-- `cnt` is preserved. -/
  cnt_eq : y.regs cnt = zs.length
  /-- `cur` advances immediately past all `zs.length` encoded integers. -/
  cur_eq : y.regs cur = x.regs cur + (zs.flatMap (MinCostFlow.encodeInt ℓ)).length
  /-- Entry `j` of the output array holds the starting address of `zs[j]`. -/
  entry_eq : ∀ j, j < zs.length →
    y.mem (x.regs fr + j) = x.regs cur + encodeIntOffset ℓ zs j
  /-- Each recorded address holds `zs[j]` in base `2 ^ ℓ`. -/
  holds_entry : ∀ j (hj : j < zs.length),
    HoldsInt y.mem (y.mem (x.regs fr + j)) ℓ zs[j]
  /-- Each indexed integer lies entirely before the end of the source block. -/
  entry_end_le : ∀ j (hj : j < zs.length),
    y.mem (x.regs fr + j) + 2 + intDigits ℓ zs[j] ≤
      x.regs cur + (zs.flatMap (MinCostFlow.encodeInt ℓ)).length
  /-- Memory outside `[fr, fr + zs.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + zs.length)

private structure LoopInv (ℓ c₀ f₀ : ℕ) (zs : List ℤ) (m₀ : ℕ → ℕ) (j : ℕ) (s : Data 8) : Prop where
  cnt_eq : s.regs cnt = zs.length
  outArr_eq : s.regs outArr = f₀
  one_eq : s.regs one = 1
  cur_eq : s.regs cur = c₀ + encodeIntOffset ℓ zs j
  fr_eq : s.regs fr = f₀ + j
  entries : ∀ i, i < j → s.mem (f₀ + i) = c₀ + encodeIntOffset ℓ zs i
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + j)

private theorem step_exec {w ℓ c₀ f₀ : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hsrc : Block.HoldsList c₀ (zs.flatMap (MinCostFlow.encodeInt ℓ)) m₀)
    (hdisj : c₀ + (zs.flatMap (MinCostFlow.encodeInt ℓ)).length ≤ f₀)
    (hfit : Fits w (f₀ + zs.length))
    {s : Data 8} (hs : LoopInv ℓ c₀ f₀ zs m₀ (s.regs idx) s) (hlt : s.regs idx < zs.length) :
    ∃ z, ExecWithin w body s z 7 ∧ LoopInv ℓ c₀ f₀ zs m₀ (s.regs idx + 1) z ∧
      z.regs idx = s.regs idx + 1 := by
  set j := s.regs idx
  have hj_holds : HoldsInt m₀ (c₀ + encodeIntOffset ℓ zs j) ℓ zs[j] :=
    holdsInt_of_holdsList_flatMap hsrc hlt
  have hsucc : encodeIntOffset ℓ zs (j + 1) = encodeIntOffset ℓ zs j + 2 + intDigits ℓ zs[j] :=
    encodeIntOffset_succ hlt
  have hle_tot : encodeIntOffset ℓ zs (j + 1) ≤ (zs.flatMap (MinCostFlow.encodeInt ℓ)).length :=
    encodeIntOffset_le ℓ zs (j + 1)
  have hlen_read : s.mem (c₀ + encodeIntOffset ℓ zs j + 1) = intDigits ℓ zs[j] := by
    rw [hs.frame.eq_of_lt (by omega)]
    exact hj_holds.len
  have hf_fr1 : Fits w (f₀ + j + 1) := hfit.of_le (by omega)
  have hf_c1 : Fits w (c₀ + encodeIntOffset ℓ zs j + 1) := hfit.of_le (by omega)
  have hf_c2 : Fits w (c₀ + encodeIntOffset ℓ zs j + 1 + 1) := hfit.of_le (by omega)
  have hf_cn : Fits w (c₀ + encodeIntOffset ℓ zs j + 1 + 1 + intDigits ℓ zs[j]) :=
    hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold body
  wram_exec [hs.cur_eq, hs.fr_eq, hs.one_eq, hlen_read, hf_fr1, hf_c1, hf_c2, hf_cn, hf_j1]
  refine ⟨⟨by wram_simp [hs.cnt_eq], by wram_simp [hs.outArr_eq], by wram_simp [hs.one_eq],
    by wram_simp; omega, by wram_simp; omega, ?_, ?_⟩, by wram_simp; rfl⟩
  · intro i hi
    simp only [Data.set, Data.write]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne (show f₀ + i ≠ f₀ + j by omega)]
      exact hs.entries i (by omega)
  · wram_simp
    exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)

/-- `IndexInts.program` indexes `zs.length` consecutive encoded integers in `9 * zs.length + 5`
instructions. -/
theorem exec {w ℓ : ℕ} {zs : List ℤ} (x : Data 8)
    (hw : 1 ≤ w)
    (hsrc : Block.HoldsList (x.regs cur) (zs.flatMap (MinCostFlow.encodeInt ℓ)) x.mem)
    (hcnt : x.regs cnt = zs.length)
    (hdisj : x.regs cur + (zs.flatMap (MinCostFlow.encodeInt ℓ)).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + zs.length)) :
    ∃ y, ExecWithin w program x y (9 * zs.length + 5) ∧ Spec x y ℓ zs := by
  set c₀ := x.regs cur
  set f₀ := x.regs fr
  have hf1 : Fits w 1 := fits_one (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := zs.length) (T := 7)
    (index := idx) (limit := cnt) (body := body) (LoopInv ℓ c₀ f₀ zs x.mem)
    (fun _ hs => hs.cnt_eq) (fun _ hs hlt => step_exec hsrc hdisj hfit hs hlt)
    (by wram_simp; exact Nat.zero_le _) ⟨by wram_simp [hcnt], by wram_simp; rfl, by wram_simp,
      by wram_simp [encodeIntOffset_zero]; rfl, by wram_simp; rfl,
      fun _ hi => by wram_simp at hi,
      by wram_simp; exact MemUnchangedOutside.refl x.mem f₀ f₀⟩) fun y ⟨hy, _⟩ => ?_
  refine ⟨by wram_simp; omega, ⟨hy.outArr_eq, hy.fr_eq, hy.cnt_eq,
    by rw [hy.cur_eq, encodeIntOffset_length], fun j hj => hy.entries j hj,
    fun j hj => ?_, fun j hj => ?_, hy.frame⟩⟩
  · rw [hy.entries j hj]
    have h1 := holdsInt_of_holdsList_flatMap hsrc hj
    have hsucc := encodeIntOffset_succ (ℓ := ℓ) hj
    have hle := encodeIntOffset_le ℓ zs (j + 1)
    exact h1.of_memUnchangedOutside_left hy.frame (by omega)
  · rw [hy.entries j hj]
    have hsucc := encodeIntOffset_succ (ℓ := ℓ) hj
    have hle := encodeIntOffset_le ℓ zs (j + 1)
    omega

/-- Specialization of `IndexInts.exec` for natural numbers encoded with `encodeNum ℓ`. -/
structure NumSpec (x y : Data 8) (ℓ : ℕ) (xs : List ℕ) : Prop where
  /-- `outArr` holds the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Frontier advances by `xs.length`. -/
  fr_eq : y.regs fr = x.regs fr + xs.length
  /-- `cnt` is preserved. -/
  cnt_eq : y.regs cnt = xs.length
  /-- `cur` advances immediately past all `xs.length` encoded numbers. -/
  cur_eq : y.regs cur = x.regs cur + (xs.flatMap (encodeNum ℓ)).length
  /-- Entry `j` of the output array holds the starting address of `xs[j]`. -/
  entry_eq : ∀ j, j < xs.length →
    y.mem (x.regs fr + j) = x.regs cur + encodeNumOffset ℓ xs j
  /-- Each recorded address holds `xs[j]` in base `2 ^ ℓ`. -/
  holds_entry : ∀ j (hj : j < xs.length),
    HoldsNum y.mem (y.mem (x.regs fr + j)) ℓ xs[j]
  /-- Each indexed number lies entirely before the end of the source block. -/
  entry_end_le : ∀ j (hj : j < xs.length),
    y.mem (x.regs fr + j) + 2 + numDigits ℓ xs[j] ≤
      x.regs cur + (xs.flatMap (encodeNum ℓ)).length
  /-- Memory outside `[fr, fr + xs.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + xs.length)

/-- `IndexInts.program` indexes `xs.length` consecutive `encodeNum`-encoded natural numbers in
`9 * xs.length + 5` instructions. -/
theorem exec_num {w ℓ : ℕ} {xs : List ℕ} (x : Data 8)
    (hw : 1 ≤ w)
    (hsrc : Block.HoldsList (x.regs cur) (xs.flatMap (encodeNum ℓ)) x.mem)
    (hcnt : x.regs cnt = xs.length)
    (hdisj : x.regs cur + (xs.flatMap (encodeNum ℓ)).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + xs.length)) :
    ∃ y, ExecWithin w program x y (9 * xs.length + 5) ∧ NumSpec x y ℓ xs := by
  have hsrc' : Block.HoldsList (x.regs cur)
      ((xs.map Int.ofNat).flatMap (MinCostFlow.encodeInt ℓ)) x.mem := by
    rwa [flatMap_encodeInt_map_natCast]
  have hlen_map : (xs.map Int.ofNat).length = xs.length := List.length_map _
  obtain ⟨y, hy, hspec⟩ := exec (ℓ := ℓ) (zs := xs.map Int.ofNat) x hw hsrc'
    (by rw [hlen_map]; exact hcnt) (by rwa [flatMap_encodeInt_map_natCast])
    (by rw [hlen_map]; exact hfit)
  rw [hlen_map] at hy
  refine ⟨y, hy, ⟨hspec.outArr_eq, by rw [hspec.fr_eq, hlen_map], by rw [hspec.cnt_eq, hlen_map],
    by rw [hspec.cur_eq, flatMap_encodeInt_map_natCast], ?_, ?_, ?_,
    by simpa only [hlen_map] using hspec.frame⟩⟩
  · intro j hj
    have he := hspec.entry_eq j (by rw [hlen_map]; exact hj)
    rwa [encodeIntOffset_map_natCast] at he
  · intro j hj
    have hh := hspec.holds_entry j (by rw [hlen_map]; exact hj)
    rw [List.getElem_map] at hh
    exact hh
  · intro j hj
    have he := hspec.entry_end_le j (by rw [hlen_map]; exact hj)
    rw [List.getElem_map, flatMap_encodeInt_map_natCast] at he
    simpa only [Int.ofNat_eq_natCast, intDigits_natCast] using he

end IndexInts

/-! ## Subroutine `BuildOffsets`: prefix sums of out-degrees in `O(n + 1)` -/

namespace BuildOffsets

/-- Address of the contiguous out-degree array `adj.map List.length` (preserved). -/
abbrev degSrc : Fin 8 := 0
/-- Vertex count `n = adj.length` (preserved). -/
abbrev n : Fin 8 := 1
/-- Frontier address (advanced by `n + 1`). -/
abbrev fr : Fin 8 := 2
/-- Output: base address of the written offsets array (initial `fr`). -/
abbrev offArr : Fin 8 := 3
/-- Output: total edge count `m = edgeCount adj`. -/
abbrev m : Fin 8 := 4
/-- Loop index. -/
abbrev idx : Fin 8 := 5
/-- Constant `1`. -/
abbrev one : Fin 8 := 6
/-- Scratch address / degree register. -/
abbrev tmp : Fin 8 := 7

/-- Loop body adding `deg[idx]` to `m` and storing `offsets[idx + 1]`. -/
@[expose] def body : Code .standard 8 := ram[
  tmp ← degSrc + idx;
  tmp ← *tmp;
  m ← m + tmp;
  *fr ← m;
  fr ← fr + one;
  idx ← idx + one ]

/-- Compute `offsets[0 .. n]` at `fr` and total edge count `m` from `degSrc`. -/
@[expose] def program : Code .standard 8 := ram[
  offArr ← fr;
  one ← #1;
  m ← #0;
  *fr ← m;
  fr ← fr + one;
  idx ← #0;
  while idx < n do [ ⟪body⟫ ] ]

/-- `BuildOffsets.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `BuildOffsets.program`. -/
structure Spec (x y : Data 8) (adj : List (List ℕ)) : Prop where
  /-- `offArr` holds the initial frontier. -/
  offArr_eq : y.regs offArr = x.regs fr
  /-- `m` holds `edgeCount adj`. -/
  m_eq : y.regs m = edgeCount adj
  /-- Frontier advances by `adj.length + 1`. -/
  fr_eq : y.regs fr = x.regs fr + adj.length + 1
  /-- `degSrc` is preserved. -/
  degSrc_eq : y.regs degSrc = x.regs degSrc
  /-- `n` is preserved. -/
  n_eq : y.regs n = adj.length
  /-- `offsets[u] = fwdOffset adj u` for every `u ≤ adj.length`. -/
  offsets : ∀ u, u ≤ adj.length → y.mem (x.regs fr + u) = fwdOffset adj u
  /-- Memory outside `[fr, fr + adj.length + 1)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + adj.length + 1)

private structure LoopInv (d₀ f₀ : ℕ) (adj : List (List ℕ)) (m₀ : ℕ → ℕ)
    (u : ℕ) (s : Data 8) : Prop where
  degSrc_eq : s.regs degSrc = d₀
  n_eq : s.regs n = adj.length
  offArr_eq : s.regs offArr = f₀
  one_eq : s.regs one = 1
  m_eq : s.regs m = fwdOffset adj u
  fr_eq : s.regs fr = f₀ + u + 1
  offsets : ∀ q, q ≤ u → s.mem (f₀ + q) = fwdOffset adj q
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + u + 1)

private theorem step_exec {w d₀ f₀ : ℕ} {adj : List (List ℕ)} {m₀ : ℕ → ℕ}
    (hdeg : Block.HoldsList d₀ (adj.map List.length) m₀)
    (hdisj : d₀ + adj.length ≤ f₀)
    (hfit_fr : Fits w (f₀ + adj.length + 1))
    (hfit_m : Fits w (edgeCount adj))
    {s : Data 8} (hs : LoopInv d₀ f₀ adj m₀ (s.regs idx) s) (hlt : s.regs idx < adj.length) :
    ∃ z, ExecWithin w body s z 6 ∧ LoopInv d₀ f₀ adj m₀ (s.regs idx + 1) z ∧
      z.regs idx = s.regs idx + 1 := by
  set u := s.regs idx with hu_def
  have hread : s.mem (d₀ + u) = adj[u].length := by
    rw [hs.frame.eq_of_lt (by omega)]
    have h := hdeg.get u (by simp only [List.length_map]; exact hlt)
    simpa only [List.getElem_map] using h
  have hsucc : fwdOffset adj u + adj[u].length = fwdOffset adj (u + 1) :=
    (fwdOffset_succ hlt).symm
  have hle_m : fwdOffset adj (u + 1) ≤ edgeCount adj := fwdOffset_le_edgeCount adj (u + 1)
  have hf_d : Fits w (d₀ + u) := hfit_fr.of_le (by omega)
  have hf_sum : Fits w (fwdOffset adj u + adj[u].length) := hfit_m.of_le (by omega)
  have hf_fr1 : Fits w (f₀ + u + 1 + 1) := hfit_fr.of_le (by omega)
  have hf_u1 : Fits w (u + 1) := hfit_fr.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold body
  wram_exec [← hu_def, hs.degSrc_eq, hs.m_eq, hs.fr_eq, hs.one_eq, hread, hf_d, hf_sum, hf_fr1,
    hf_u1]
  refine ⟨⟨by wram_simp [hs.degSrc_eq], by wram_simp [hs.n_eq], by wram_simp [hs.offArr_eq],
    by wram_simp [hs.one_eq], by wram_simp [hsucc], by wram_simp; omega, ?_, ?_⟩,
    by wram_simp⟩
  · intro q hq
    simp only [Data.set, Data.write]
    by_cases hqu : q = u + 1
    · subst hqu
      rw [show f₀ + (u + 1) = f₀ + u + 1 by omega, Function.update_self, hsucc]
    · rw [Function.update_of_ne (show f₀ + q ≠ f₀ + u + 1 by omega)]
      exact hs.offsets q (by omega)
  · wram_simp
    exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)

/-- `BuildOffsets.program` writes `fwdOffset adj 0, …, fwdOffset adj n` at the frontier in
`8 * adj.length + 8` instructions. -/
theorem exec {w : ℕ} {adj : List (List ℕ)} (x : Data 8)
    (hdeg : Block.HoldsList (x.regs degSrc) (adj.map List.length) x.mem)
    (hn : x.regs n = adj.length)
    (hdisj : x.regs degSrc + adj.length ≤ x.regs fr)
    (hfit_fr : Fits w (x.regs fr + adj.length + 1))
    (hfit_m : Fits w (edgeCount adj)) :
    ∃ y, ExecWithin w program x y (8 * adj.length + 8) ∧ Spec x y adj := by
  set d₀ := x.regs degSrc
  set f₀ := x.regs fr
  have hf1 : Fits w 1 := hfit_fr.of_le (by omega)
  have hf_f1 : Fits w (f₀ + 1) := hfit_fr.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf1, hf_f1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := adj.length) (T := 6)
    (index := idx) (limit := n) (body := body) (LoopInv d₀ f₀ adj x.mem)
    (fun _ hs => hs.n_eq) (fun _ hs hlt => step_exec hdeg hdisj hfit_fr hfit_m hs hlt)
    (by wram_simp; exact Nat.zero_le _) ⟨by wram_simp; rfl, by wram_simp [hn],
      by wram_simp; rfl, by wram_simp, by wram_simp [fwdOffset_zero], by wram_simp; rfl,
      fun q hq => by
        wram_simp at hq
        obtain rfl : q = 0 := by omega
        wram_simp [fwdOffset_zero],
      by wram_simp
         exact (MemUnchangedOutside.refl x.mem f₀ (f₀ + 1)).update (by omega) (by omega)⟩)
    fun y ⟨hy, _⟩ => ?_
  exact ⟨by wram_simp; omega, ⟨hy.offArr_eq, by rw [hy.m_eq, fwdOffset_length], hy.fr_eq,
    hy.degSrc_eq, hy.n_eq, hy.offsets, hy.frame⟩⟩

end BuildOffsets

end Papers.arxiv_2608_30945.RAM.IO
