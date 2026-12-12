/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.IO.Scan

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Reading minimum-cost flow answers on the word RAM

After `RAM.callFlow` returns `outAddr` with `outputList mem outAddr = out` and
`I.IsCorrectAnswer out`, `out` is either `[0]` (no feasible flow) or `1` followed by the `m`
integral flow values `f_0, …, f_{m - 1}` encoded via `MinCostFlow.encodeInt I.limbWidth`.

This file provides three structured word-RAM routines with `ExecWithin` specifications:

* `IndexAnswer`: decides whether `out = [0]`; otherwise writes the `m` starting addresses of
  `f_0, …, f_{m - 1}` inside the answer into an array at the frontier `fr`, advancing `fr` by `m`,
  in `9 * m + 12` instructions (`O(m + 1)` by skipping each integer in `O(1)`).
* `ReadSignedAnswer`: decides whether `out = [0]`; otherwise decodes every `f_j` (when `|f_j|`
  fits a word) and writes `[sign_0, |f_0|, …, sign_{m - 1}, |f_{m - 1}|]` at the frontier `fr`,
  advancing `fr` by `2 * m`, in `8 * out.length + 12` instructions (`O(|out| + 1)`).
* `ReadNonnegAnswer`: decides whether `out = [0]`; otherwise decodes every `|f_j|` into an
  `m`-word array at `fr` (giving `f_j.toNat` whenever all arcs have nonnegative lower capacities),
  advancing `fr` by `m`, in `8 * out.length + 12` instructions (`O(|out| + 1)`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.IO

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure helpers for signed words and feasible flow bounds -/

/-- Reconstruct a signed integer from its sign word (`0` for nonnegative, nonzero for negative)
and its magnitude word. -/
@[expose] def decodeSignedWord (sign mag : ℕ) : ℤ :=
  if sign = 0 then (mag : ℤ) else -(mag : ℤ)

/-- `decodeSignedWord` recovers `z` from `(if z < 0 then 1 else 0)` and `z.natAbs`. -/
theorem decodeSignedWord_eq_self (z : ℤ) :
    decodeSignedWord (if z < 0 then 1 else 0) z.natAbs = z := by
  by_cases h : z < 0
  · simp only [decodeSignedWord, h, ↓reduceIte, one_ne_zero]; omega
  · simp only [decodeSignedWord, h, ↓reduceIte]; omega

/-- Every feasible integral flow satisfies `|f j| ≤ max |u⁻_j| |u⁺_j|`. -/
theorem natAbs_le_max_bounds_of_isFeasible {I : MinCostFlow.Instance} {f : Fin I.m → ℤ}
    (hf : I.IsFeasible (fun j => (f j : ℝ))) (j : Fin I.m) :
    (f j).natAbs ≤ max (I.edge j).lower.natAbs (I.edge j).upper.natAbs := by
  obtain ⟨hlo, hhi⟩ := hf.right j
  have hlo' : (I.edge j).lower ≤ f j := Int.cast_le.mp (by simpa only using hlo)
  have hhi' : f j ≤ (I.edge j).upper := Int.cast_le.mp (by simpa only using hhi)
  omega

/-- Every feasible integral flow on an instance with nonnegative lower capacities is nonnegative
and bounded by the upper capacity. -/
theorem nonneg_and_natAbs_le_of_isFeasible {I : MinCostFlow.Instance} {f : Fin I.m → ℤ}
    (hf : I.IsFeasible (fun j => (f j : ℝ))) {j : Fin I.m}
    (hlo0 : 0 ≤ (I.edge j).lower) :
    0 ≤ f j ∧ (f j).natAbs ≤ (I.edge j).upper.toNat := by
  obtain ⟨hlo, hhi⟩ := hf.right j
  have hlo' : (I.edge j).lower ≤ f j := Int.cast_le.mp (by simpa only using hlo)
  have hhi' : f j ≤ (I.edge j).upper := Int.cast_le.mp (by simpa only using hhi)
  omega

/-- Decompose `outputList mem o₀ = 1 :: zs.flatMap (encodeInt ℓ')` into its header length,
feasibility flag `1`, and contiguous encoded-integer block starting at `o₀ + 2`. -/
private theorem outputList_feasible_parts {mem : ℕ → ℕ} {o₀ ℓ' : ℕ} {zs : List ℤ}
    (hout : outputList mem o₀ = 1 :: zs.flatMap (MinCostFlow.encodeInt ℓ')) :
    mem o₀ = 1 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ∧
    mem (o₀ + 1) = 1 ∧
    Block.HoldsList (o₀ + 2) (zs.flatMap (MinCostFlow.encodeInt ℓ')) mem := by
  obtain ⟨hlen, hblk⟩ := outputList_eq_iff.mp hout
  rw [Block.holdsList_cons_iff] at hblk
  refine ⟨by simpa only [List.length_cons, Nat.add_comm] using hlen, hblk.left, ?_⟩
  simpa only [Nat.add_assoc] using hblk.right

/-- Decompose `outputList mem o₀ = [0]` into its header length `1` and feasibility flag `0`. -/
private theorem outputList_infeasible_parts {mem : ℕ → ℕ} {o₀ : ℕ}
    (hout : outputList mem o₀ = [0]) :
    mem o₀ = 1 ∧ mem (o₀ + 1) = 0 := by
  obtain ⟨hlen, hblk⟩ := outputList_eq_iff.mp hout
  rw [Block.holdsList_cons_iff] at hblk
  exact ⟨by simpa only [List.length_singleton] using hlen, hblk.left⟩

/-- A cursor strictly below the end of `zs.flatMap (encodeInt ℓ')` has index `< zs.length`. -/
private theorem idx_lt_of_offset_lt {ℓ' j : ℕ} {zs : List ℤ} (hle : j ≤ zs.length)
    (hlt : encodeIntOffset ℓ' zs j < (zs.flatMap (MinCostFlow.encodeInt ℓ')).length) :
    j < zs.length := by
  by_contra hge
  have heq : j = zs.length := by omega
  rw [heq, encodeIntOffset_length] at hlt
  omega

/-- A cursor at or beyond the end of `zs.flatMap (encodeInt ℓ')` has index `= zs.length`. -/
private theorem idx_eq_of_offset_ge {ℓ' j : ℕ} {zs : List ℤ} (hle : j ≤ zs.length)
    (hge : (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ encodeIntOffset ℓ' zs j) :
    j = zs.length := by
  by_contra hne
  have hlt := encodeIntOffset_lt_total (ℓ := ℓ') (zs := zs) (j := j) (by omega)
  omega

/-! ## `IndexAnswer`: index the addresses of flow values in `O(m + 1)` -/

namespace IndexAnswer

/-- Input address of the length-prefixed answer `out` (preserved). -/
abbrev outAddr : Fin 11 := 0
/-- Frontier address (unchanged if infeasible; advanced by `m` if feasible). -/
abbrev fr : Fin 11 := 1
/-- Output: `0` if `out = [0]`, `1` if `out` starts with `1`. -/
abbrev feasible : Fin 11 := 2
/-- Output: number `m` of indexed flow values (`0` if infeasible). -/
abbrev count : Fin 11 := 3
/-- Output: base address of the written address array (initial `fr`). -/
abbrev addrArr : Fin 11 := 4
/-- Constant `0`. -/
abbrev zero : Fin 11 := 5
/-- Constant `1`. -/
abbrev one : Fin 11 := 6
/-- Scan cursor inside `out`. -/
abbrev cur : Fin 11 := 7
/-- End address `outAddr + 1 + out.length`. -/
abbrev endAddr : Fin 11 := 8
/-- Scratch digit count / length register. -/
abbrev len : Fin 11 := 9
/-- Scratch address register. -/
abbrev tmp : Fin 11 := 10

/-- Loop body: store `cur` at `*fr`, skip the integer at `cur` in `O(1)`, and increment `count`. -/
@[expose] def body : Code .standard 11 := ram[
  *fr ← cur;
  fr ← fr + one;
  tmp ← cur + one;
  len ← *tmp;
  cur ← tmp + one;
  cur ← cur + len;
  count ← count + one ]

/-- Check feasibility of `out` at `outAddr` and, if feasible, index the starting addresses of its
encoded flow values at `fr`. -/
@[expose] def program : Code .standard 11 := ram[
  zero ← #0;
  one ← #1;
  addrArr ← fr;
  count ← #0;
  cur ← outAddr + one;
  feasible ← *cur;
  if zero < feasible then [
    len ← *outAddr;
    endAddr ← cur + len;
    cur ← cur + one;
    while cur < endAddr do [ ⟪body⟫ ]
  ] else [
    feasible ← #0
  ] ]

/-- `IndexAnswer.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `IndexAnswer.program` when `out = [0]`. -/
structure InfeasibleSpec (x y : Data 11) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `feasible = 0`. -/
  feasible_eq : y.regs feasible = 0
  /-- `count = 0`. -/
  count_eq : y.regs count = 0
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `addrArr` equals the initial frontier. -/
  addrArr_eq : y.regs addrArr = x.regs fr
  /-- Frontier is unchanged. -/
  fr_eq : y.regs fr = x.regs fr

/-- Postcondition of `IndexAnswer.program` when `out = 1 :: zs.flatMap (encodeInt ℓ')`. -/
structure FeasibleSpec (x y : Data 11) (ℓ' : ℕ) (zs : List ℤ) : Prop where
  /-- `feasible = 1`. -/
  feasible_eq : y.regs feasible = 1
  /-- `count = zs.length`. -/
  count_eq : y.regs count = zs.length
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `addrArr` equals the initial frontier. -/
  addrArr_eq : y.regs addrArr = x.regs fr
  /-- Frontier advances by `zs.length`. -/
  fr_eq : y.regs fr = x.regs fr + zs.length
  /-- Entry `j` holds the starting address of `zs[j]` inside `out`. -/
  entry_eq : ∀ j, j < zs.length →
    y.mem (x.regs fr + j) = x.regs outAddr + 2 + encodeIntOffset ℓ' zs j
  /-- Each recorded address holds `zs[j]` in base `2 ^ ℓ'`. -/
  holds_entry : ∀ j (hj : j < zs.length),
    HoldsInt y.mem (y.mem (x.regs fr + j)) ℓ' zs[j]
  /-- Each indexed integer lies strictly inside `[outAddr + 2, outAddr + 1 + out.length)`. -/
  entry_end_le : ∀ j (hj : j < zs.length),
    y.mem (x.regs fr + j) + 2 + intDigits ℓ' zs[j] ≤
      x.regs outAddr + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length
  /-- Memory outside `[fr, fr + zs.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + zs.length)

/-- Infeasible-answer outcome of `IndexAnswer.program`. -/
structure InfeasibleOutcome (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 11) : Prop where
  /-- `feasible` is `0`. -/
  feasible_eq : y.regs feasible = 0
  /-- `count` is `0`. -/
  count_eq : y.regs count = 0
  /-- Frontier `fr` is unchanged. -/
  fr_eq : y.regs fr = x.regs fr
  /-- Memory is unchanged. -/
  mem_eq : y.mem = x.mem
  /-- Output list is `[0]`. -/
  out_eq_zero : out = [0]
  /-- No feasible real flow exists for `I`. -/
  infeasible : ∀ f, ¬ I.IsFeasible f

/-- Indexed optimal-flow witness produced by `IndexAnswer.program` on a feasible answer. -/
structure IndexedOptimalFlow (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 11)
    (f : Fin I.m → ℤ) : Prop where
  /-- `f` is a minimum-cost flow of `I`. -/
  isMinCost : I.IsMinCostFlow (fun j => (f j : ℝ))
  /-- Entry `j` points to the encoded integer `f j`. -/
  holds_entry : ∀ j : Fin I.m, HoldsInt y.mem (y.mem (x.regs fr + j.1)) I.limbWidth (f j)
  /-- Every indexed encoding ends within the output block. -/
  entry_end_le : ∀ j : Fin I.m, y.mem (x.regs fr + j.1) + 2 + intDigits I.limbWidth (f j) ≤
    x.regs outAddr + 1 + out.length

/-- Feasible-answer outcome of `IndexAnswer.program`. -/
structure FeasibleOutcome (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 11) : Prop where
  /-- `feasible` is `1`. -/
  feasible_eq : y.regs feasible = 1
  /-- `count` equals `I.m`. -/
  count_eq : y.regs count = I.m
  /-- Frontier `fr` advances by `I.m`. -/
  fr_eq : y.regs fr = x.regs fr + I.m
  /-- Memory outside `[fr, fr + I.m)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + I.m)
  /-- There exists an indexed integral minimum-cost flow `f`. -/
  exists_optimal : ∃ f : Fin I.m → ℤ, IndexedOptimalFlow I out x y f

/-- Postcondition of `IndexAnswer.program` for any `I.IsCorrectAnswer out`. -/
structure CorrectSpec (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 11) : Prop where
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `addrArr` equals the initial frontier. -/
  addrArr_eq : y.regs addrArr = x.regs fr
  /-- Either infeasible (`feasible = 0`) or feasible (`feasible = 1`) with an indexed optimal flow.
  -/
  outcome : InfeasibleOutcome I out x y ∨ FeasibleOutcome I out x y

/-- `IndexAnswer.program` on `out = [0]` detects infeasibility in `9` instructions. -/
theorem exec_infeasible {w : ℕ} (x : Data 11)
    (hout : outputList x.mem (x.regs outAddr) = [0])
    (hfit : Fits w (x.regs outAddr + 1)) :
    ∃ y, ExecWithin w program x y 9 ∧ InfeasibleSpec x y := by
  obtain ⟨_, hflag⟩ := outputList_infeasible_parts hout
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf1, hfit, hflag]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

private structure LoopInv (ℓ' o₀ f₀ : ℕ) (zs : List ℤ) (m₀ : ℕ → ℕ) (s : Data 11) : Prop where
  outAddr_eq : s.regs outAddr = o₀
  addrArr_eq : s.regs addrArr = f₀
  feasible_eq : s.regs feasible = 1
  one_eq : s.regs one = 1
  endAddr_eq : s.regs endAddr = o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length
  count_le : s.regs count ≤ zs.length
  cur_eq : s.regs cur = o₀ + 2 + encodeIntOffset ℓ' zs (s.regs count)
  fr_eq : s.regs fr = f₀ + s.regs count
  entries : ∀ i, i < s.regs count → s.mem (f₀ + i) = o₀ + 2 + encodeIntOffset ℓ' zs i
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + s.regs count)

private theorem loop_step {w ℓ' o₀ f₀ : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hblk : Block.HoldsList (o₀ + 2) (zs.flatMap (MinCostFlow.encodeInt ℓ')) m₀)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + zs.length))
    {s : Data 11} (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hc : (Cond.lt cur endAddr).Holds s) :
    ∃ z, ExecWithin w body s z 7 ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
      zs.length - z.regs count < zs.length - s.regs count := by
  set j := s.regs count with hj_def
  have hj_lt : j < zs.length := idx_lt_of_offset_lt (ℓ' := ℓ') hs.count_le (by
    have hlt : o₀ + 2 + encodeIntOffset ℓ' zs j <
        o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length := by
      simpa only [Cond.holds_lt, hs.cur_eq, hs.endAddr_eq] using hc
    omega)
  have hj_holds := holdsInt_of_holdsList_flatMap hblk hj_lt
  have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj_lt
  have hle_tot := encodeIntOffset_le ℓ' zs (j + 1)
  have hlen_read : s.mem (o₀ + 2 + encodeIntOffset ℓ' zs j + 1) = intDigits ℓ' zs[j] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hj_holds.len
  have hf_fr1 : Fits w (f₀ + j + 1) := hfit.of_le (by omega)
  have hf_c1 : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1) := hfit.of_le (by omega)
  have hf_c2 : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1) := hfit.of_le (by omega)
  have hf_cn : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1 + intDigits ℓ' zs[j]) :=
    hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold body
  wram_exec [← hj_def, hs.cur_eq, hs.fr_eq, hs.one_eq, hlen_read, hf_fr1, hf_c1, hf_c2, hf_cn,
    hf_j1]
  refine ⟨⟨by wram_simp [hs.outAddr_eq], by wram_simp [hs.addrArr_eq],
    by wram_simp [hs.feasible_eq], by wram_simp [hs.one_eq], by wram_simp [hs.endAddr_eq],
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, ?_, ?_⟩,
    by wram_simp; omega⟩
  · intro i hi
    wram_simp at hi
    simp only [Data.set, Data.write]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne (show f₀ + i ≠ f₀ + j by omega)]
      exact hs.entries i (by omega)
  · wram_simp
    exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)

/-- `IndexAnswer.program` on a feasible answer indexes all `zs.length` flow values in
`9 * zs.length + 12` instructions. -/
theorem exec_feasible {w ℓ' : ℕ} {zs : List ℤ} (x : Data 11)
    (hout : outputList x.mem (x.regs outAddr) = 1 :: zs.flatMap (MinCostFlow.encodeInt ℓ'))
    (hdisj : x.regs outAddr + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + zs.length)) :
    ∃ y, ExecWithin w program x y (9 * zs.length + 12) ∧ FeasibleSpec x y ℓ' zs := by
  set o₀ := x.regs outAddr with ho₀_def
  set f₀ := x.regs fr with hf₀_def
  obtain ⟨hlen, hflag, hblk⟩ := outputList_feasible_parts hout
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_o1 : Fits w (o₀ + 1) := hfit.of_le (by omega)
  have hf_o2 : Fits w (o₀ + 1 + 1) := hfit.of_le (by omega)
  have hf_end : Fits w (o₀ + 1 + (1 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length)) :=
    hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [← ho₀_def, ← hf₀_def, hf1, hf_o1, hf_o2, hf_end, hlen, hflag]
  refine WP.of_spec (ExecWithin.loop_invariant (w := w) (cond := .lt cur endAddr) (body := body)
    (T := 7) (LoopInv ℓ' o₀ f₀ zs x.mem) (fun s => zs.length - s.regs count)
    (fun _ hs hc => loop_step hblk hdisj hfit hs hc)
    ⟨by wram_simp; rfl, by wram_simp, by wram_simp [hflag],
      by wram_simp, by wram_simp [hlen]; omega, by wram_simp; exact Nat.zero_le _,
      by wram_simp [encodeIntOffset_zero], by wram_simp; rfl,
      fun _ hi => by wram_simp at hi,
      by wram_simp; exact MemUnchangedOutside.refl x.mem f₀ f₀⟩) fun y ⟨hy, hstop⟩ => ?_
  have hcnt : y.regs count = zs.length := idx_eq_of_offset_ge (ℓ' := ℓ') hy.count_le (by
    have hge : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤
        o₀ + 2 + encodeIntOffset ℓ' zs (y.regs count) := by
      simpa only [Cond.holds_lt, hy.cur_eq, hy.endAddr_eq, not_lt] using hstop
    omega)
  refine ⟨by wram_simp; omega, ⟨hy.feasible_eq, hcnt, hy.outAddr_eq, hy.addrArr_eq,
    by rw [hy.fr_eq, hcnt], fun j hj => hy.entries j (by omega), fun j hj => ?_,
    fun j hj => ?_, by rw [← hcnt]; exact hy.frame⟩⟩
  · rw [hy.entries j (by omega)]
    have h1 := holdsInt_of_holdsList_flatMap hblk hj
    have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj
    have hle := encodeIntOffset_le ℓ' zs (j + 1)
    exact h1.of_memUnchangedOutside_left hy.frame (by omega)
  · rw [hy.entries j (by omega)]
    have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj
    have hle := encodeIntOffset_le ℓ' zs (j + 1)
    omega

/-- `IndexAnswer.program` on any `I.IsCorrectAnswer out` runs in `9 * I.m + 12` instructions. -/
theorem exec_correct {w : ℕ} {I : MinCostFlow.Instance} {out : List ℕ} (x : Data 11)
    (hout : outputList x.mem (x.regs outAddr) = out)
    (hcorr : I.IsCorrectAnswer out)
    (hdisj : x.regs outAddr + 1 + out.length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + I.m)) :
    ∃ y, ExecWithin w program x y (9 * I.m + 12) ∧ CorrectSpec I out x y := by
  rcases hcorr with ⟨rfl, hinfeas⟩ | ⟨f, hmin, rfl⟩
  · obtain ⟨y, hy, hs⟩ := exec_infeasible x hout
      (hfit.of_le (by simp only [List.length_singleton] at hdisj; omega))
    exact ⟨y, hy.mono (by omega),
      ⟨hs.outAddr_eq, hs.addrArr_eq, Or.inl ⟨hs.feasible_eq, hs.count_eq, hs.fr_eq, hs.mem, rfl,
        hinfeas⟩⟩⟩
  · set zs : List ℤ := (List.finRange I.m).map f
    have hz_flat : zs.flatMap (MinCostFlow.encodeInt I.limbWidth) =
        (List.finRange I.m).flatMap fun j => MinCostFlow.encodeInt I.limbWidth (f j) :=
      List.flatMap_map f (MinCostFlow.encodeInt I.limbWidth) (List.finRange I.m)
    have hz_len : zs.length = I.m := by simp only [zs, List.length_map, List.length_finRange]
    have hout' : outputList x.mem (x.regs outAddr) =
        1 :: zs.flatMap (MinCostFlow.encodeInt I.limbWidth) := by rwa [hz_flat]
    have hdisj' : x.regs outAddr + 2 +
        (zs.flatMap (MinCostFlow.encodeInt I.limbWidth)).length ≤ x.regs fr := by
      rw [hz_flat]; simp only [List.length_cons] at hdisj; omega
    obtain ⟨y, hy, hs⟩ := exec_feasible x hout' hdisj' (by rw [hz_len]; exact hfit)
    rw [hz_len] at hy
    refine ⟨y, hy, ⟨hs.outAddr_eq, hs.addrArr_eq, Or.inr ⟨hs.feasible_eq,
      by rw [hs.count_eq, hz_len], by rw [hs.fr_eq, hz_len],
      by simpa only [hz_len] using hs.frame, ⟨f, ⟨hmin, ?_, ?_⟩⟩⟩⟩⟩
    · intro j
      have hh := hs.holds_entry j.1 (by rw [hz_len]; exact j.2)
      simpa only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] using hh
    · intro j
      have he := hs.entry_end_le j.1 (by rw [hz_len]; exact j.2)
      simp only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, hz_flat] at he
      simp only [List.length_cons]
      omega

end IndexAnswer

/-! ## `ReadSignedAnswer`: decode word-sized signed flow values in `O(|out| + 1)` -/

namespace ReadSignedAnswer

/-- Input address of the length-prefixed answer `out` (preserved). -/
abbrev outAddr : Fin 14 := 0
/-- Input limb width `ℓ'` (preserved). -/
abbrev ell : Fin 14 := 1
/-- Frontier address (unchanged if infeasible; advanced by `2 * m` if feasible). -/
abbrev fr : Fin 14 := 2
/-- Output: `0` if `out = [0]`, `1` if `out` starts with `1`. -/
abbrev feasible : Fin 14 := 3
/-- Output: number `m` of decoded flow values (`0` if infeasible). -/
abbrev count : Fin 14 := 4
/-- Output: base address of the written `[sign_j, |f_j|]` array (initial `fr`). -/
abbrev outArr : Fin 14 := 5
/-- Constant `0`. -/
abbrev zero : Fin 14 := 6
/-- Constant `1`. -/
abbrev one : Fin 14 := 7
/-- Scan cursor inside `out`. -/
abbrev cur : Fin 14 := 8
/-- End address `outAddr + 1 + out.length`. -/
abbrev endAddr : Fin 14 := 9
/-- Digit count of the current integer. -/
abbrev len : Fin 14 := 10
/-- Reverse digit index for Horner evaluation. -/
abbrev idx : Fin 14 := 11
/-- Accumulator for `|f_j|`. -/
abbrev val : Fin 14 := 12
/-- Scratch sign / digit / address register. -/
abbrev tmp : Fin 14 := 13

/-- One Horner iteration reading digit `idx - 1` from `cur`. -/
@[expose] def hornerBody : Code .standard 14 := ram[
  idx ← idx - one;
  tmp ← cur + idx;
  tmp ← *tmp;
  val ← val <<< ell;
  val ← val + tmp ]

/-- Decode one signed integer at `cur`, writing `(sign, |z|)` at `fr` and advancing `cur`. -/
@[expose] def outerBody : Code .standard 14 := ram[
  tmp ← *cur;
  *fr ← tmp;
  fr ← fr + one;
  cur ← cur + one;
  len ← *cur;
  cur ← cur + one;
  val ← #0;
  idx ← len;
  while zero < idx do [ ⟪hornerBody⟫ ];
  *fr ← val;
  fr ← fr + one;
  cur ← cur + len;
  count ← count + one ]

/-- Check feasibility of `out` at `outAddr` and, if feasible, decode every flow value `f_j`
into interleaved `(sign_j, |f_j|)` pairs at `fr`. -/
@[expose] def program : Code .standard 14 := ram[
  zero ← #0;
  one ← #1;
  outArr ← fr;
  count ← #0;
  cur ← outAddr + one;
  feasible ← *cur;
  if zero < feasible then [
    len ← *outAddr;
    endAddr ← cur + len;
    cur ← cur + one;
    while cur < endAddr do [ ⟪outerBody⟫ ]
  ] else [
    feasible ← #0
  ] ]

/-- `ReadSignedAnswer.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ReadSignedAnswer.program` when `out = [0]`. -/
structure InfeasibleSpec (x y : Data 14) : Prop where
  /-- Memory is unchanged. -/
  mem : y.mem = x.mem
  /-- `feasible = 0`. -/
  feasible_eq : y.regs feasible = 0
  /-- `count = 0`. -/
  count_eq : y.regs count = 0
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- `outArr` equals the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Frontier is unchanged. -/
  fr_eq : y.regs fr = x.regs fr

/-- Postcondition of `ReadSignedAnswer.program` when `out = 1 :: zs.flatMap (encodeInt ℓ')`. -/
structure FeasibleSpec (x y : Data 14) (zs : List ℤ) : Prop where
  /-- `feasible = 1`. -/
  feasible_eq : y.regs feasible = 1
  /-- `count = zs.length`. -/
  count_eq : y.regs count = zs.length
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- `outArr` equals the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Frontier advances by `2 * zs.length`. -/
  fr_eq : y.regs fr = x.regs fr + 2 * zs.length
  /-- Word `2 * j` holds `1` if `zs[j] < 0` and `0` otherwise. -/
  sign_eq : ∀ j (hj : j < zs.length),
    y.mem (x.regs fr + 2 * j) = if zs[j] < 0 then 1 else 0
  /-- Word `2 * j + 1` holds `zs[j].natAbs`. -/
  mag_eq : ∀ j (hj : j < zs.length),
    y.mem (x.regs fr + 2 * j + 1) = zs[j].natAbs
  /-- Memory outside `[fr, fr + 2 * zs.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + 2 * zs.length)

/-- Infeasible-answer outcome of `ReadSignedAnswer.program` and `ReadNonnegAnswer.program`. -/
structure InfeasibleOutcome (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 14) : Prop where
  /-- `feasible` is `0`. -/
  feasible_eq : y.regs feasible = 0
  /-- `count` is `0`. -/
  count_eq : y.regs count = 0
  /-- Frontier `fr` is unchanged. -/
  fr_eq : y.regs fr = x.regs fr
  /-- Memory is unchanged. -/
  mem_eq : y.mem = x.mem
  /-- Output list is `[0]`. -/
  out_eq_zero : out = [0]
  /-- No feasible real flow exists for `I`. -/
  infeasible : ∀ f, ¬ I.IsFeasible f

/-- Decoded signed optimal-flow witness produced by `ReadSignedAnswer.program`. -/
structure SignedOptimalFlow (I : MinCostFlow.Instance) (x y : Data 14)
    (f : Fin I.m → ℤ) : Prop where
  /-- `f` is a minimum-cost flow of `I`. -/
  isMinCost : I.IsMinCostFlow (fun j => (f j : ℝ))
  /-- Word `2 * j` holds the sign bit of `f j`. -/
  sign_eq : ∀ j : Fin I.m, y.mem (x.regs fr + 2 * j.1) = if f j < 0 then 1 else 0
  /-- Word `2 * j + 1` holds the magnitude `|f j|`. -/
  mag_eq : ∀ j : Fin I.m, y.mem (x.regs fr + 2 * j.1 + 1) = (f j).natAbs
  /-- Decoding the `(sign, magnitude)` pair recovers `f j`. -/
  decode_eq : ∀ j : Fin I.m,
    decodeSignedWord (y.mem (x.regs fr + 2 * j.1)) (y.mem (x.regs fr + 2 * j.1 + 1)) = f j

/-- Feasible-answer outcome of `ReadSignedAnswer.program`. -/
structure FeasibleOutcome (I : MinCostFlow.Instance) (x y : Data 14) : Prop where
  /-- `feasible` is `1`. -/
  feasible_eq : y.regs feasible = 1
  /-- `count` equals `I.m`. -/
  count_eq : y.regs count = I.m
  /-- Frontier `fr` advances by `2 * I.m`. -/
  fr_eq : y.regs fr = x.regs fr + 2 * I.m
  /-- Memory outside `[fr, fr + 2 * I.m)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + 2 * I.m)
  /-- There exists a decoded integral minimum-cost flow `f`. -/
  exists_optimal : ∃ f : Fin I.m → ℤ, SignedOptimalFlow I x y f

/-- Postcondition of `ReadSignedAnswer.program` for any `I.IsCorrectAnswer out`. -/
structure CorrectSpec (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 14) : Prop where
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = I.limbWidth
  /-- `outArr` equals the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Either infeasible (`feasible = 0`) or feasible (`feasible = 1`) with decoded signed values. -/
  outcome : InfeasibleOutcome I out x y ∨ FeasibleOutcome I x y

/-- `ReadSignedAnswer.program` on `out = [0]` detects infeasibility in `9` instructions. -/
theorem exec_infeasible {w : ℕ} (x : Data 14)
    (hout : outputList x.mem (x.regs outAddr) = [0])
    (hfit : Fits w (x.regs outAddr + 1)) :
    ∃ y, ExecWithin w program x y 9 ∧ InfeasibleSpec x y := by
  obtain ⟨_, hflag⟩ := outputList_infeasible_parts hout
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf1, hfit, hflag]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- One step of the Horner loop decoding `Nat.digits (2 ^ ℓ') z.natAbs`. -/
private theorem horner_step {w ℓ' p : ℕ} {z : ℤ} {m₀ : ℕ → ℕ} {s : Data 14}
    (hdig : ∀ i (hi : i < intDigits ℓ' z),
      m₀ (p + i) = (Nat.digits (2 ^ ℓ') z.natAbs)[i]'hi)
    (hfit_val : Fits w z.natAbs) (hfit_cur : Fits w (p + intDigits ℓ' z))
    {u : Data 14} (um : u.mem = m₀)
    (ukeep : ∀ r : Fin 14, r ≠ idx → r ≠ val → r ≠ tmp → u.regs r = s.regs r)
    (h0 : s.regs zero = 0) (h1 : s.regs one = 1) (hell : s.regs ell = ℓ') (hcur : s.regs cur = p)
    (uile : u.regs idx ≤ intDigits ℓ' z)
    (uval : u.regs val = Nat.ofDigits (2 ^ ℓ') ((Nat.digits (2 ^ ℓ') z.natAbs).drop (u.regs idx)))
    (hc : (Cond.lt zero idx).Holds u) :
    ∃ v, ExecWithin w hornerBody u v 5 ∧
      v.mem = m₀ ∧
      (∀ r : Fin 14, r ≠ idx → r ≠ val → r ≠ tmp → v.regs r = s.regs r) ∧
      v.regs idx ≤ intDigits ℓ' z ∧
      v.regs val = Nat.ofDigits (2 ^ ℓ') ((Nat.digits (2 ^ ℓ') z.natAbs).drop (v.regs idx)) ∧
      v.regs idx < u.regs idx := by
  set l := Nat.digits (2 ^ ℓ') z.natAbs
  have u0 : u.regs zero = 0 := (ukeep zero (by decide) (by decide) (by decide)).trans h0
  have u1 : u.regs one = 1 := (ukeep one (by decide) (by decide) (by decide)).trans h1
  have uell : u.regs ell = ℓ' := (ukeep ell (by decide) (by decide) (by decide)).trans hell
  have ucur : u.regs cur = p := (ukeep cur (by decide) (by decide) (by decide)).trans hcur
  have hpos : 0 < u.regs idx := by simpa only [Cond.holds_lt, u0] using hc
  have hlt : u.regs idx - 1 < intDigits ℓ' z := by omega
  have hread : u.mem (p + (u.regs idx - 1)) = l[u.regs idx - 1]'hlt := by
    rw [um]; exact hdig (u.regs idx - 1) hlt
  have hdrop : Nat.ofDigits (2 ^ ℓ') (l.drop (u.regs idx - 1)) =
      l[u.regs idx - 1]'hlt + 2 ^ ℓ' * Nat.ofDigits (2 ^ ℓ') (l.drop (u.regs idx)) := by
    have h := ofDigits_drop_succ (B := 2 ^ ℓ') (l := l) (i := u.regs idx - 1) hlt
    rwa [show u.regs idx - 1 + 1 = u.regs idx by omega] at h
  have hle_z : Nat.ofDigits (2 ^ ℓ') (l.drop (u.regs idx - 1)) ≤ z.natAbs := by
    simpa only [l, Nat.ofDigits_digits] using
      ofDigits_drop_le (B := 2 ^ ℓ') Nat.one_le_two_pow l (u.regs idx - 1)
  have hshl : u.regs val <<< ℓ' = 2 ^ ℓ' * Nat.ofDigits (2 ^ ℓ') (l.drop (u.regs idx)) := by
    rw [uval, Nat.shiftLeft_eq, Nat.mul_comm]
  have hf_p : Fits w (p + (u.regs idx - 1)) := hfit_cur.of_le (by omega)
  have hf_shl : Fits w (2 ^ ℓ' * Nat.ofDigits (2 ^ ℓ') (l.drop (u.regs idx))) :=
    hfit_val.of_le (by omega)
  have hf_add : Fits w (2 ^ ℓ' * Nat.ofDigits (2 ^ ℓ') (l.drop (u.regs idx)) +
      l[u.regs idx - 1]'hlt) := hfit_val.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold hornerBody
  wram_exec [u1, ucur, uell, hread, hshl, hf_p, hf_shl, hf_add]
  refine ⟨um, fun r hr1 hr2 hr3 => ?_, by wram_simp; omega, ?_, by wram_simp; omega⟩
  · simp only [Data.set_regs, Function.update_of_ne hr2, Function.update_of_ne hr3,
      Function.update_of_ne hr1]
    exact ukeep r hr1 hr2 hr3
  · wram_simp; rw [hdrop, Nat.add_comm]

/-- Postcondition of the shared Horner decoding loop on an integer `z`. -/
structure HornerSpec (z : ℤ) (s t : Data 14) : Prop where
  /-- Memory is unchanged. -/
  mem_eq : t.mem = s.mem
  /-- Register `val` holds `z.natAbs`. -/
  val_eq : t.regs val = z.natAbs
  /-- Every register other than `idx`, `val`, and `tmp` is preserved. -/
  regs_frame : ∀ r : Fin 14, r ≠ idx → r ≠ val → r ≠ tmp → t.regs r = s.regs r

/-- Execute the shared Horner loop to decode `z.natAbs` from the digit block starting at
`s.regs cur` in `7 * intDigits ℓ' z + 2` instructions, preserving memory and all registers except
`idx`, `val`, and `tmp`. -/
theorem horner_exec {w ℓ' : ℕ} {z : ℤ} {s : Data 14}
    (hdig : ∀ i (hi : i < intDigits ℓ' z),
      s.mem (s.regs cur + i) = (Nat.digits (2 ^ ℓ') z.natAbs)[i]'hi)
    (hell : s.regs ell = ℓ') (h0 : s.regs zero = 0) (h1 : s.regs one = 1)
    (hval0 : s.regs val = 0) (hidx0 : s.regs idx = intDigits ℓ' z)
    (hfit_val : Fits w z.natAbs) (hfit_cur : Fits w (s.regs cur + intDigits ℓ' z)) :
    ∃ t, ExecWithin w (.loop (.lt zero idx) hornerBody) s t (7 * intDigits ℓ' z + 2) ∧
      HornerSpec z s t := by
  let I (u : Data 14) : Prop :=
    u.mem = s.mem ∧ (∀ r : Fin 14, r ≠ idx → r ≠ val → r ≠ tmp → u.regs r = s.regs r) ∧
    u.regs idx ≤ intDigits ℓ' z ∧
    u.regs val = Nat.ofDigits (2 ^ ℓ') ((Nat.digits (2 ^ ℓ') z.natAbs).drop (u.regs idx))
  have hI0 : I s := ⟨rfl, fun _ _ _ _ => rfl, hidx0.le, by
    rw [hval0, hidx0, List.drop_eq_nil_of_le (show (Nat.digits (2 ^ ℓ') z.natAbs).length ≤
      intDigits ℓ' z from le_rfl), Nat.ofDigits_nil]⟩
  obtain ⟨t, ht, ⟨tm, tkeep, _, tval⟩, hstop⟩ :=
    ExecWithin.loop_invariant (T := 5) I (fun u => u.regs idx) (fun u hu hc => by
      obtain ⟨v, hv, vm, vk, vi, vv, hdec⟩ :=
        horner_step hdig hfit_val hfit_cur hu.left hu.right.left h0 h1 hell rfl
          hu.right.right.left hu.right.right.right hc
      exact ⟨v, hv, ⟨vm, vk, vi, vv⟩, hdec⟩) hI0
  have t0 : t.regs zero = 0 := (tkeep zero (by decide) (by decide) (by decide)).trans h0
  have ti0 : t.regs idx = 0 := by simp only [Cond.holds_lt, t0, not_lt] at hstop; omega
  rw [ti0, List.drop_zero, Nat.ofDigits_digits] at tval
  rw [hidx0] at ht
  exact ⟨t, ht.mono (by omega), ⟨tm, tval, tkeep⟩⟩

private structure LoopInv (ℓ' o₀ f₀ : ℕ) (zs : List ℤ) (m₀ : ℕ → ℕ) (s : Data 14) : Prop where
  outAddr_eq : s.regs outAddr = o₀
  ell_eq : s.regs ell = ℓ'
  outArr_eq : s.regs outArr = f₀
  feasible_eq : s.regs feasible = 1
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  endAddr_eq : s.regs endAddr = o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length
  count_le : s.regs count ≤ zs.length
  cur_eq : s.regs cur = o₀ + 2 + encodeIntOffset ℓ' zs (s.regs count)
  fr_eq : s.regs fr = f₀ + 2 * s.regs count
  signs : ∀ i (hi : i < zs.length), i < s.regs count →
    s.mem (f₀ + 2 * i) = if zs[i] < 0 then 1 else 0
  mags : ∀ i (hi : i < zs.length), i < s.regs count →
    s.mem (f₀ + 2 * i + 1) = zs[i].natAbs
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 * s.regs count)

/-- Tail of `ReadSignedAnswer.outerBody` after the Horner loop finishes with `val = zs[j].natAbs`.
-/
private theorem outer_tail {w ℓ' o₀ f₀ j : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hj_lt : j < zs.length)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + 2 * zs.length))
    {s t : Data 14} (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hj_def : s.regs count = j)
    (ht_mem : t.mem = Function.update s.mem (f₀ + 2 * j) (if zs[j] < 0 then 1 else 0))
    (ht_val : t.regs val = zs[j].natAbs)
    (ht_fr : t.regs fr = f₀ + 2 * j + 1)
    (ht_cur : t.regs cur = o₀ + 2 + encodeIntOffset ℓ' zs j + 2)
    (ht_len : t.regs len = intDigits ℓ' zs[j])
    (ht_cnt : t.regs count = j) (ht_out : t.regs outAddr = o₀) (ht_ell : t.regs ell = ℓ')
    (ht_arr : t.regs outArr = f₀) (ht_feas : t.regs feasible = 1) (ht_zero : t.regs zero = 0)
    (ht_one : t.regs one = 1)
    (ht_end : t.regs endAddr = o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length) :
    WP w (ram[ *fr ← val; fr ← fr + one; cur ← cur + len; count ← count + one ] : Code .standard 14)
      t (fun z T => T ≤ 4 ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
        (7 * intDigits ℓ' zs[j] + 14) + 2 + 8 * (z.regs endAddr - z.regs cur) ≤
          8 * (s.regs endAddr - s.regs cur)) := by
  have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj_lt
  have hle_tot := encodeIntOffset_le ℓ' zs (j + 1)
  have hf_f2 : Fits w (f₀ + 2 * j + 1 + 1) := hfit.of_le (by omega)
  have hf_cn : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 2 + intDigits ℓ' zs[j]) :=
    hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [ht_fr, ht_one, ht_cur, ht_len, ht_cnt, ht_val, hf_f2, hf_cn, hf_j1]
  refine ⟨⟨by wram_simp [ht_out], by wram_simp [ht_ell], by wram_simp [ht_arr],
    by wram_simp [ht_feas], by wram_simp [ht_zero], by wram_simp [ht_one], by wram_simp [ht_end],
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, ?_, ?_, ?_⟩,
    by wram_simp [ht_end, hs.endAddr_eq, hs.cur_eq, hj_def]; omega⟩
  · intro i hi hilt
    wram_simp at hilt
    simp only [Data.set, Data.write, ht_mem,
      Function.update_of_ne (show f₀ + 2 * i ≠ f₀ + 2 * j + 1 by omega)]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne (show f₀ + 2 * i ≠ f₀ + 2 * j by omega)]
      exact hs.signs i hi (by omega)
  · intro i hi hilt
    wram_simp at hilt
    simp only [Data.set, Data.write, ht_mem]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne (show f₀ + 2 * i + 1 ≠ f₀ + 2 * j + 1 by omega),
        Function.update_of_ne (show f₀ + 2 * i + 1 ≠ f₀ + 2 * j by omega)]
      exact hs.mags i hi (by omega)
  · wram_simp [ht_mem]
    have hfr_s := hs.frame
    rw [hj_def] at hfr_s
    exact ((hfr_s.mono le_rfl (by omega)).update (by omega) (by omega)).update
      (by omega) (by omega)

/-- Discharge `outer_tail` after `horner_exec` by threading the preserved registers through `hk`. -/
private theorem outer_step_tail_call {w ℓ' o₀ f₀ j : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    {s u t : Data 14} (hj_lt : j < zs.length)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + 2 * zs.length))
    (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hj : s.regs count = j)
    (hu : u = (((((((s.set tmp (if zs[j] < 0 then 1 else 0)).write (f₀ + 2 * j)
      (if zs[j] < 0 then 1 else 0)).set fr (f₀ + 2 * j + 1)).set cur
      (o₀ + 2 + encodeIntOffset ℓ' zs j + 1)).set len (intDigits ℓ' zs[j])).set cur
      (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1)).set val 0).set idx (intDigits ℓ' zs[j]))
    (htm : t.mem = u.mem) (htv : t.regs val = zs[j].natAbs)
    (hk : ∀ r : Fin 14, r ≠ idx → r ≠ val → r ≠ tmp → t.regs r = u.regs r) :
    WP w (ram[ *fr ← val; fr ← fr + one; cur ← cur + len; count ← count + one ]) t
      (fun z T => T ≤ 4 ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
        (7 * intDigits ℓ' zs[j] + 14) + 2 + 8 * (z.regs endAddr - z.regs cur) ≤
          8 * (s.regs endAddr - s.regs cur)) :=
  outer_tail hj_lt hdisj hfit hs hj (by rw [htm, hu]; rfl) htv
    (by rw [hk fr (by decide) (by decide) (by decide), hu]; wram_simp)
    (by rw [hk cur (by decide) (by decide) (by decide), hu]; wram_simp)
    (by rw [hk len (by decide) (by decide) (by decide), hu]; wram_simp)
    (by rw [hk count (by decide) (by decide) (by decide), hu]; wram_simp; exact hj)
    (by rw [hk outAddr (by decide) (by decide) (by decide), hu]; wram_simp [hs.outAddr_eq])
    (by rw [hk ell (by decide) (by decide) (by decide), hu]; wram_simp [hs.ell_eq])
    (by rw [hk outArr (by decide) (by decide) (by decide), hu]; wram_simp [hs.outArr_eq])
    (by rw [hk feasible (by decide) (by decide) (by decide), hu]; wram_simp [hs.feasible_eq])
    (by rw [hk zero (by decide) (by decide) (by decide), hu]; wram_simp [hs.zero_eq])
    (by rw [hk one (by decide) (by decide) (by decide), hu]; wram_simp [hs.one_eq])
    (by rw [hk endAddr (by decide) (by decide) (by decide), hu]; wram_simp [hs.endAddr_eq])

private theorem outer_step {w ℓ' o₀ f₀ : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hblk : Block.HoldsList (o₀ + 2) (zs.flatMap (MinCostFlow.encodeInt ℓ')) m₀)
    (hval : ∀ z ∈ zs, Fits w z.natAbs)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + 2 * zs.length))
    {s : Data 14} (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hc : (Cond.lt cur endAddr).Holds s) :
    ∃ z T, ExecWithin w outerBody s z T ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
      T + 2 + 8 * (z.regs endAddr - z.regs cur) ≤ 8 * (s.regs endAddr - s.regs cur) := by
  set j := s.regs count with hj_def
  have hj_lt : j < zs.length := idx_lt_of_offset_lt (ℓ' := ℓ') hs.count_le (by
    have hlt : o₀ + 2 + encodeIntOffset ℓ' zs j <
        o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length := by
      simpa only [Cond.holds_lt, hs.cur_eq, hs.endAddr_eq] using hc
    omega)
  have hj_holds := holdsInt_of_holdsList_flatMap hblk hj_lt
  have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj_lt
  have hle_tot := encodeIntOffset_le ℓ' zs (j + 1)
  have hsign_read : s.mem (o₀ + 2 + encodeIntOffset ℓ' zs j) =
      if zs[j] < 0 then 1 else 0 := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hj_holds.sign
  have hlen_read : s.mem (o₀ + 2 + encodeIntOffset ℓ' zs j + 1) = intDigits ℓ' zs[j] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hj_holds.len
  have hf_f1 : Fits w (f₀ + 2 * j + 1) := hfit.of_le (by omega)
  have hf_c1 : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1) := hfit.of_le (by omega)
  have hf_c2 : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1) := hfit.of_le (by omega)
  have hf_cn : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1 + intDigits ℓ' zs[j]) :=
    hfit.of_le (by omega)
  have hwp : WP w outerBody s (fun z T => T ≤ 7 * intDigits ℓ' zs[j] + 14 ∧
      LoopInv ℓ' o₀ f₀ zs m₀ z ∧
      (7 * intDigits ℓ' zs[j] + 14) + 2 + 8 * (z.regs endAddr - z.regs cur) ≤
        8 * (s.regs endAddr - s.regs cur)) := by
    unfold outerBody
    wram_exec [← hj_def, hs.cur_eq, hs.fr_eq, hs.one_eq, hsign_read, hlen_read, hf_f1, hf_c1, hf_c2]
    refine WP.name fun u hu => ?_
    have hdig_u : ∀ i (hi : i < intDigits ℓ' zs[j]),
        u.mem (u.regs cur + i) = (Nat.digits (2 ^ ℓ') zs[j].natAbs)[i]'hi := fun i hi => by
      rw [hu]; wram_simp; rw [hs.frame.eq_of_lt (by omega)]
      rw [show o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1 + i =
          o₀ + 2 + encodeIntOffset ℓ' zs j + 2 + i by omega]
      exact hj_holds.digit i hi
    have hne_len : o₀ + 2 + encodeIntOffset ℓ' zs j + 1 ≠ f₀ + 2 * j := by omega
    have hhorner := horner_exec (w := w) (ℓ' := ℓ') (z := zs[j]) (s := u) hdig_u
      (by rw [hu]; wram_simp [hs.ell_eq]) (by rw [hu]; wram_simp [hs.zero_eq])
      (by rw [hu]; wram_simp [hs.one_eq]) (by rw [hu]; wram_simp)
      (by rw [hu]; wram_simp [Function.update_of_ne hne_len, hlen_read])
      (hval zs[j] (List.getElem_mem hj_lt)) (by rw [hu]; wram_simp [hf_cn])
    refine WP.of_spec hhorner fun t ⟨htm, htv, htkeep⟩ =>
      (outer_step_tail_call hj_lt hdisj hfit hs hj_def.symm hu htm htv htkeep).mono
        fun z T ⟨hT, hinv, hpot⟩ => ⟨by omega, hinv, hpot⟩
  obtain ⟨z, T, hT, hle, hinv, hpot⟩ := hwp
  exact ⟨z, 7 * intDigits ℓ' zs[j] + 14, hT.mono hle, hinv, hpot⟩

/-- `ReadSignedAnswer.program` on a feasible answer decodes all flow values into `(sign, |z|)`
pairs in `8 * (1 + (zs.flatMap (encodeInt ℓ')).length) + 12` instructions. -/
theorem exec_feasible {w : ℕ} {zs : List ℤ} (x : Data 14)
    (hout : outputList x.mem (x.regs outAddr) =
      1 :: zs.flatMap (MinCostFlow.encodeInt (x.regs ell)))
    (hval : ∀ z ∈ zs, Fits w z.natAbs)
    (hdisj : x.regs outAddr + 2 + (zs.flatMap (MinCostFlow.encodeInt (x.regs ell))).length ≤
      x.regs fr)
    (hfit : Fits w (x.regs fr + 2 * zs.length)) :
    ∃ y, ExecWithin w program x y
        (8 * (1 + (zs.flatMap (MinCostFlow.encodeInt (x.regs ell))).length) + 12) ∧
      FeasibleSpec x y zs := by
  set o₀ := x.regs outAddr with ho₀_def
  set ℓ' := x.regs ell with hℓ_def
  set f₀ := x.regs fr with hf₀_def
  obtain ⟨hlen, hflag, hblk⟩ := outputList_feasible_parts hout
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_o1 : Fits w (o₀ + 1) := hfit.of_le (by omega)
  have hf_o2 : Fits w (o₀ + 1 + 1) := hfit.of_le (by omega)
  have hf_end : Fits w (o₀ + 1 + (1 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length)) :=
    hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [← ho₀_def, ← hℓ_def, ← hf₀_def, hf1, hf_o1, hf_o2, hf_end, hlen, hflag]
  refine WP.of_spec (ExecWithin.loop_potential (w := w) (cond := .lt cur endAddr)
    (body := outerBody) (LoopInv ℓ' o₀ f₀ zs x.mem) (fun s => 8 * (s.regs endAddr - s.regs cur))
    (fun _ hs hc => outer_step hblk hval hdisj hfit hs hc)
    ⟨by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp, by wram_simp [hflag],
      by wram_simp, by wram_simp, by wram_simp [hlen]; omega, by wram_simp; exact Nat.zero_le _,
      by wram_simp [encodeIntOffset_zero], by wram_simp; rfl,
      fun _ _ hi => by wram_simp at hi, fun _ _ hi => by wram_simp at hi,
      by wram_simp; exact MemUnchangedOutside.refl x.mem f₀ f₀⟩) fun y ⟨hy, hstop⟩ => ?_
  have hcnt : y.regs count = zs.length := idx_eq_of_offset_ge (ℓ' := ℓ') hy.count_le (by
    have hge : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤
        o₀ + 2 + encodeIntOffset ℓ' zs (y.regs count) := by
      simpa only [Cond.holds_lt, hy.cur_eq, hy.endAddr_eq, not_lt] using hstop
    omega)
  refine ⟨by wram_simp [hlen]; omega, ⟨hy.feasible_eq, hcnt, hy.outAddr_eq, hy.ell_eq,
    hy.outArr_eq, by rw [hy.fr_eq, hcnt], fun j hj => hy.signs j hj (by omega),
    fun j hj => hy.mags j hj (by omega), by rw [← hcnt]; exact hy.frame⟩⟩

/-- `ReadSignedAnswer.program` on any `I.IsCorrectAnswer out` whose capacities fit in a word runs
in `8 * out.length + 12` instructions (`O(|out| + 1)`). -/
theorem exec_correct {w : ℕ} {I : MinCostFlow.Instance} {out : List ℕ} (x : Data 14)
    (hout : outputList x.mem (x.regs outAddr) = out)
    (hell : x.regs ell = I.limbWidth)
    (hcorr : I.IsCorrectAnswer out)
    (hbound : ∀ j : Fin I.m, Fits w (max (I.edge j).lower.natAbs (I.edge j).upper.natAbs))
    (hdisj : x.regs outAddr + 1 + out.length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + 2 * I.m)) :
    ∃ y, ExecWithin w program x y (8 * out.length + 12) ∧ CorrectSpec I out x y := by
  rcases hcorr with ⟨rfl, hinfeas⟩ | ⟨f, hmin, rfl⟩
  · obtain ⟨y, hy, hs⟩ := exec_infeasible x hout
      (hfit.of_le (by simp only [List.length_singleton] at hdisj; omega))
    exact ⟨y, hy.mono (by simp only [List.length_singleton]; omega),
      ⟨hs.outAddr_eq, by rw [hs.ell_eq, hell], hs.outArr_eq,
        Or.inl ⟨hs.feasible_eq, hs.count_eq, hs.fr_eq, hs.mem, rfl, hinfeas⟩⟩⟩
  · set zs : List ℤ := (List.finRange I.m).map f
    have hz_flat : zs.flatMap (MinCostFlow.encodeInt I.limbWidth) =
        (List.finRange I.m).flatMap fun j => MinCostFlow.encodeInt I.limbWidth (f j) :=
      List.flatMap_map f (MinCostFlow.encodeInt I.limbWidth) (List.finRange I.m)
    have hz_len : zs.length = I.m := by simp only [zs, List.length_map, List.length_finRange]
    have hout' : outputList x.mem (x.regs outAddr) =
        1 :: zs.flatMap (MinCostFlow.encodeInt (x.regs ell)) := by rw [hell, hz_flat]; exact hout
    have hval : ∀ z ∈ zs, Fits w z.natAbs := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      exact (hbound j).of_le (natAbs_le_max_bounds_of_isFeasible hmin.left j)
    have hdisj' : x.regs outAddr + 2 +
        (zs.flatMap (MinCostFlow.encodeInt (x.regs ell))).length ≤ x.regs fr := by
      rw [hell, hz_flat]; simp only [List.length_cons] at hdisj; omega
    obtain ⟨y, hy, hs⟩ := exec_feasible x hout' hval hdisj' (by rw [hz_len]; exact hfit)
    refine ⟨y, hy.mono (by rw [hell, hz_flat]; simp only [List.length_cons]; omega),
      ⟨hs.outAddr_eq, by rw [hs.ell_eq, hell], hs.outArr_eq, Or.inr ⟨hs.feasible_eq,
        by rw [hs.count_eq, hz_len], by rw [hs.fr_eq, hz_len],
        by simpa only [hz_len] using hs.frame, ⟨f, ⟨hmin, ?_, ?_, ?_⟩⟩⟩⟩⟩
    · intro j
      have h := hs.sign_eq j.1 (by rw [hz_len]; exact j.2)
      simpa only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] using h
    · intro j
      have h := hs.mag_eq j.1 (by rw [hz_len]; exact j.2)
      simpa only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] using h
    · intro j
      have h1 := hs.sign_eq j.1 (by rw [hz_len]; exact j.2)
      have h2 := hs.mag_eq j.1 (by rw [hz_len]; exact j.2)
      simp only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at h1 h2
      rw [h1, h2, decodeSignedWord_eq_self]

end ReadSignedAnswer

/-! ## `ReadNonnegAnswer`: decode nonnegative word-sized flow values in `O(|out| + 1)` -/

namespace ReadNonnegAnswer

/-- Input address of the length-prefixed answer `out` (preserved). -/
abbrev outAddr : Fin 14 := ReadSignedAnswer.outAddr
/-- Input limb width `ℓ'` (preserved). -/
abbrev ell : Fin 14 := ReadSignedAnswer.ell
/-- Frontier address (unchanged if infeasible; advanced by `m` if feasible). -/
abbrev fr : Fin 14 := ReadSignedAnswer.fr
/-- Output: `0` if `out = [0]`, `1` if `out` starts with `1`. -/
abbrev feasible : Fin 14 := ReadSignedAnswer.feasible
/-- Output: number `m` of decoded flow values (`0` if infeasible). -/
abbrev count : Fin 14 := ReadSignedAnswer.count
/-- Output: base address of the written magnitude array (initial `fr`). -/
abbrev outArr : Fin 14 := ReadSignedAnswer.outArr
/-- Constant `0`. -/
abbrev zero : Fin 14 := ReadSignedAnswer.zero
/-- Constant `1`. -/
abbrev one : Fin 14 := ReadSignedAnswer.one
/-- Scan cursor inside `out`. -/
abbrev cur : Fin 14 := ReadSignedAnswer.cur
/-- End address `outAddr + 1 + out.length`. -/
abbrev endAddr : Fin 14 := ReadSignedAnswer.endAddr
/-- Digit count of the current integer. -/
abbrev len : Fin 14 := ReadSignedAnswer.len
/-- Reverse digit index for Horner evaluation. -/
abbrev idx : Fin 14 := ReadSignedAnswer.idx
/-- Accumulator for `|f_j|`. -/
abbrev val : Fin 14 := ReadSignedAnswer.val
/-- Scratch digit / address register. -/
abbrev tmp : Fin 14 := ReadSignedAnswer.tmp

/-- Decode one integer's magnitude at `cur`, writing `|z|` at `fr` and advancing `cur`. -/
@[expose] def outerBody : Code .standard 14 := ram[
  cur ← cur + one;
  len ← *cur;
  cur ← cur + one;
  val ← #0;
  idx ← len;
  while zero < idx do [ ⟪ReadSignedAnswer.hornerBody⟫ ];
  *fr ← val;
  fr ← fr + one;
  cur ← cur + len;
  count ← count + one ]

/-- Check feasibility of `out` at `outAddr` and, if feasible, decode every flow magnitude `|f_j|`
into an `m`-word array at `fr`. -/
@[expose] def program : Code .standard 14 := ram[
  zero ← #0;
  one ← #1;
  outArr ← fr;
  count ← #0;
  cur ← outAddr + one;
  feasible ← *cur;
  if zero < feasible then [
    len ← *outAddr;
    endAddr ← cur + len;
    cur ← cur + one;
    while cur < endAddr do [ ⟪outerBody⟫ ]
  ] else [
    feasible ← #0
  ] ]

/-- `ReadNonnegAnswer.program` contains no `rand` instruction. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `ReadNonnegAnswer.program` when `out = 1 :: zs.flatMap (encodeInt ℓ')`. -/
structure FeasibleSpec (x y : Data 14) (zs : List ℤ) : Prop where
  /-- `feasible = 1`. -/
  feasible_eq : y.regs feasible = 1
  /-- `count = zs.length`. -/
  count_eq : y.regs count = zs.length
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- `outArr` equals the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Frontier advances by `zs.length`. -/
  fr_eq : y.regs fr = x.regs fr + zs.length
  /-- Word `j` holds `zs[j].natAbs`. -/
  mag_eq : ∀ j (hj : j < zs.length), y.mem (x.regs fr + j) = zs[j].natAbs
  /-- Memory outside `[fr, fr + zs.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + zs.length)

/-- Decoded nonnegative optimal-flow witness produced by `ReadNonnegAnswer.program`. -/
structure NonnegOptimalFlow (I : MinCostFlow.Instance) (x y : Data 14)
    (f : Fin I.m → ℤ) : Prop where
  /-- `f` is a minimum-cost flow of `I`. -/
  isMinCost : I.IsMinCostFlow (fun j => (f j : ℝ))
  /-- Every arc carries nonnegative flow. -/
  nonneg : ∀ j : Fin I.m, 0 ≤ f j
  /-- Entry `j` holds `(f j).toNat`. -/
  toNat_eq : ∀ j : Fin I.m, y.mem (x.regs fr + j.1) = (f j).toNat
  /-- Casting entry `j` to `ℤ` recovers `f j`. -/
  cast_eq : ∀ j : Fin I.m, (y.mem (x.regs fr + j.1) : ℤ) = f j

/-- Feasible-answer outcome of `ReadNonnegAnswer.program`. -/
structure FeasibleOutcome (I : MinCostFlow.Instance) (x y : Data 14) : Prop where
  /-- `feasible` is `1`. -/
  feasible_eq : y.regs feasible = 1
  /-- `count` equals `I.m`. -/
  count_eq : y.regs count = I.m
  /-- Frontier `fr` advances by `I.m`. -/
  fr_eq : y.regs fr = x.regs fr + I.m
  /-- Memory outside `[fr, fr + I.m)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + I.m)
  /-- There exists a decoded nonnegative integral minimum-cost flow `f`. -/
  exists_optimal : ∃ f : Fin I.m → ℤ, NonnegOptimalFlow I x y f

/-- Postcondition of `ReadNonnegAnswer.program` for any `I.IsCorrectAnswer out` on an instance
with nonnegative lower capacities. -/
structure CorrectSpec (I : MinCostFlow.Instance) (out : List ℕ) (x y : Data 14) : Prop where
  /-- `outAddr` is preserved. -/
  outAddr_eq : y.regs outAddr = x.regs outAddr
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = I.limbWidth
  /-- `outArr` equals the initial frontier. -/
  outArr_eq : y.regs outArr = x.regs fr
  /-- Either infeasible (`feasible = 0`) or feasible (`feasible = 1`) with decoded flow values. -/
  outcome : ReadSignedAnswer.InfeasibleOutcome I out x y ∨ FeasibleOutcome I x y

/-- `ReadNonnegAnswer.program` on `out = [0]` detects infeasibility in `9` instructions. -/
theorem exec_infeasible {w : ℕ} (x : Data 14)
    (hout : outputList x.mem (x.regs outAddr) = [0])
    (hfit : Fits w (x.regs outAddr + 1)) :
    ∃ y, ExecWithin w program x y 9 ∧ ReadSignedAnswer.InfeasibleSpec x y := by
  obtain ⟨_, hflag⟩ := outputList_infeasible_parts hout
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf1, hfit, hflag]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

private structure LoopInv (ℓ' o₀ f₀ : ℕ) (zs : List ℤ) (m₀ : ℕ → ℕ) (s : Data 14) : Prop where
  outAddr_eq : s.regs outAddr = o₀
  ell_eq : s.regs ell = ℓ'
  outArr_eq : s.regs outArr = f₀
  feasible_eq : s.regs feasible = 1
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  endAddr_eq : s.regs endAddr = o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length
  count_le : s.regs count ≤ zs.length
  cur_eq : s.regs cur = o₀ + 2 + encodeIntOffset ℓ' zs (s.regs count)
  fr_eq : s.regs fr = f₀ + s.regs count
  mags : ∀ i (hi : i < zs.length), i < s.regs count → s.mem (f₀ + i) = zs[i].natAbs
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + s.regs count)

/-- Tail of `ReadNonnegAnswer.outerBody` after the Horner loop finishes with `val = zs[j].natAbs`.
-/
private theorem outer_tail {w ℓ' o₀ f₀ j : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hj_lt : j < zs.length)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + zs.length))
    {s t : Data 14} (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hj_def : s.regs count = j)
    (ht_mem : t.mem = s.mem) (ht_val : t.regs val = zs[j].natAbs)
    (ht_fr : t.regs fr = f₀ + j)
    (ht_cur : t.regs cur = o₀ + 2 + encodeIntOffset ℓ' zs j + 2)
    (ht_len : t.regs len = intDigits ℓ' zs[j])
    (ht_cnt : t.regs count = j) (ht_out : t.regs outAddr = o₀) (ht_ell : t.regs ell = ℓ')
    (ht_arr : t.regs outArr = f₀) (ht_feas : t.regs feasible = 1) (ht_zero : t.regs zero = 0)
    (ht_one : t.regs one = 1)
    (ht_end : t.regs endAddr = o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length) :
    WP w (ram[ *fr ← val; fr ← fr + one; cur ← cur + len; count ← count + one ] : Code .standard 14)
      t (fun z T => T ≤ 4 ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
        (7 * intDigits ℓ' zs[j] + 11) + 2 + 8 * (z.regs endAddr - z.regs cur) ≤
          8 * (s.regs endAddr - s.regs cur)) := by
  have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj_lt
  have hle_tot := encodeIntOffset_le ℓ' zs (j + 1)
  have hf_f1 : Fits w (f₀ + j + 1) := hfit.of_le (by omega)
  have hf_cn : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 2 + intDigits ℓ' zs[j]) :=
    hfit.of_le (by omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [ht_fr, ht_one, ht_cur, ht_len, ht_cnt, ht_val, hf_f1, hf_cn, hf_j1]
  refine ⟨⟨by wram_simp [ht_out], by wram_simp [ht_ell], by wram_simp [ht_arr],
    by wram_simp [ht_feas], by wram_simp [ht_zero], by wram_simp [ht_one], by wram_simp [ht_end],
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, ?_, ?_⟩,
    by wram_simp [ht_end, hs.endAddr_eq, hs.cur_eq, hj_def]; omega⟩
  · intro i hi hilt
    wram_simp at hilt
    simp only [Data.set, Data.write, ht_mem]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]
    · rw [Function.update_of_ne (show f₀ + i ≠ f₀ + j by omega)]
      exact hs.mags i hi (by omega)
  · wram_simp [ht_mem]
    have hfr_s := hs.frame
    rw [hj_def] at hfr_s
    exact (hfr_s.mono le_rfl (by omega)).update (by omega) (by omega)

/-- Execute the tail of `ReadNonnegAnswer.outerBody` after `horner_exec` returns `t`. -/
private theorem outer_step_after_horner {w ℓ' o₀ f₀ j : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hj_lt : j < zs.length)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + zs.length))
    {s u t : Data 14} (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hj : s.regs count = j)
    (hu : u = ((((s.set cur (o₀ + 2 + encodeIntOffset ℓ' zs j + 1)).set
      len (intDigits ℓ' zs[j])).set cur (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1)).set
      val 0).set idx (intDigits ℓ' zs[j]))
    (htm : t.mem = u.mem) (htv : t.regs val = zs[j].natAbs)
    (htkeep : ∀ r : Fin 14, r ≠ idx → r ≠ val → r ≠ tmp → t.regs r = u.regs r) :
    WP w (ram[ *fr ← val; fr ← fr + one; cur ← cur + len; count ← count + one ]) t
      (fun z T => T ≤ 4 ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
        (7 * intDigits ℓ' zs[j] + 11) + 2 + 8 * (z.regs endAddr - z.regs cur) ≤
          8 * (s.regs endAddr - s.regs cur)) := by
  have hk := htkeep
  exact outer_tail hj_lt hdisj hfit hs hj (by rw [htm, hu]; rfl) htv
    (by rw [hk fr (by decide) (by decide) (by decide), hu]; wram_simp [hs.fr_eq, hj])
    (by rw [hk cur (by decide) (by decide) (by decide), hu]; wram_simp)
    (by rw [hk len (by decide) (by decide) (by decide), hu]; wram_simp)
    (by rw [hk count (by decide) (by decide) (by decide), hu]; wram_simp; exact hj)
    (by rw [hk outAddr (by decide) (by decide) (by decide), hu]; wram_simp [hs.outAddr_eq])
    (by rw [hk ell (by decide) (by decide) (by decide), hu]; wram_simp [hs.ell_eq])
    (by rw [hk outArr (by decide) (by decide) (by decide), hu]; wram_simp [hs.outArr_eq])
    (by rw [hk feasible (by decide) (by decide) (by decide), hu]; wram_simp [hs.feasible_eq])
    (by rw [hk zero (by decide) (by decide) (by decide), hu]; wram_simp [hs.zero_eq])
    (by rw [hk one (by decide) (by decide) (by decide), hu]; wram_simp [hs.one_eq])
    (by rw [hk endAddr (by decide) (by decide) (by decide), hu]; wram_simp [hs.endAddr_eq])

private theorem outer_step {w ℓ' o₀ f₀ : ℕ} {zs : List ℤ} {m₀ : ℕ → ℕ}
    (hblk : Block.HoldsList (o₀ + 2) (zs.flatMap (MinCostFlow.encodeInt ℓ')) m₀)
    (hval : ∀ z ∈ zs, Fits w z.natAbs)
    (hdisj : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤ f₀)
    (hfit : Fits w (f₀ + zs.length))
    {s : Data 14} (hs : LoopInv ℓ' o₀ f₀ zs m₀ s) (hc : (Cond.lt cur endAddr).Holds s) :
    ∃ z T, ExecWithin w outerBody s z T ∧ LoopInv ℓ' o₀ f₀ zs m₀ z ∧
      T + 2 + 8 * (z.regs endAddr - z.regs cur) ≤ 8 * (s.regs endAddr - s.regs cur) := by
  set j := s.regs count with hj_def
  have hj_lt : j < zs.length := idx_lt_of_offset_lt (ℓ' := ℓ') hs.count_le (by
    have hlt : o₀ + 2 + encodeIntOffset ℓ' zs j <
        o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length := by
      simpa only [Cond.holds_lt, hs.cur_eq, hs.endAddr_eq] using hc
    omega)
  have hj_holds := holdsInt_of_holdsList_flatMap hblk hj_lt
  have hsucc := encodeIntOffset_succ (ℓ := ℓ') hj_lt
  have hle_tot := encodeIntOffset_le ℓ' zs (j + 1)
  have hlen_read : s.mem (o₀ + 2 + encodeIntOffset ℓ' zs j + 1) = intDigits ℓ' zs[j] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hj_holds.len
  have hf_c1 : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1) := hfit.of_le (by omega)
  have hf_c2 : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1) := hfit.of_le (by omega)
  have hf_cn : Fits w (o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1 + intDigits ℓ' zs[j]) :=
    hfit.of_le (by omega)
  have hwp : WP w outerBody s (fun z T => T ≤ 7 * intDigits ℓ' zs[j] + 11 ∧
      LoopInv ℓ' o₀ f₀ zs m₀ z ∧
      (7 * intDigits ℓ' zs[j] + 11) + 2 + 8 * (z.regs endAddr - z.regs cur) ≤
        8 * (s.regs endAddr - s.regs cur)) := by
    unfold outerBody
    wram_exec [← hj_def, hs.cur_eq, hs.one_eq, hlen_read, hf_c1, hf_c2]
    refine WP.name fun u hu => ?_
    have hdig_u : ∀ i (hi : i < intDigits ℓ' zs[j]),
        u.mem (u.regs cur + i) = (Nat.digits (2 ^ ℓ') zs[j].natAbs)[i]'hi := by
      intro i hi
      rw [hu]; wram_simp
      rw [hs.frame.eq_of_lt (by omega),
        show o₀ + 2 + encodeIntOffset ℓ' zs j + 1 + 1 + i =
          o₀ + 2 + encodeIntOffset ℓ' zs j + 2 + i by omega]
      exact hj_holds.digit i hi
    have hhorner := ReadSignedAnswer.horner_exec (w := w) (ℓ' := ℓ') (z := zs[j]) (s := u) hdig_u
      (by rw [hu]; wram_simp [hs.ell_eq]) (by rw [hu]; wram_simp [hs.zero_eq])
      (by rw [hu]; wram_simp [hs.one_eq]) (by rw [hu]; wram_simp)
      (by rw [hu]; wram_simp [hlen_read])
      (hval zs[j] (List.getElem_mem hj_lt)) (by rw [hu]; wram_simp [hf_cn])
    refine WP.of_spec hhorner fun t ⟨htm, htv, htkeep⟩ => ?_
    exact (outer_step_after_horner hj_lt hdisj hfit hs hj_def.symm hu htm htv
      htkeep).mono fun z T ⟨hT, hinv, hpot⟩ => ⟨by omega, hinv, hpot⟩
  obtain ⟨z, T, hT, hle, hinv, hpot⟩ := hwp
  exact ⟨z, 7 * intDigits ℓ' zs[j] + 11, hT.mono hle, hinv, hpot⟩

/-- `ReadNonnegAnswer.program` on a feasible answer decodes all flow magnitudes in
`8 * (1 + (zs.flatMap (encodeInt ℓ')).length) + 12` instructions. -/
theorem exec_feasible {w : ℕ} {zs : List ℤ} (x : Data 14)
    (hout : outputList x.mem (x.regs outAddr) =
      1 :: zs.flatMap (MinCostFlow.encodeInt (x.regs ell)))
    (hval : ∀ z ∈ zs, Fits w z.natAbs)
    (hdisj : x.regs outAddr + 2 + (zs.flatMap (MinCostFlow.encodeInt (x.regs ell))).length ≤
      x.regs fr)
    (hfit : Fits w (x.regs fr + zs.length)) :
    ∃ y, ExecWithin w program x y
        (8 * (1 + (zs.flatMap (MinCostFlow.encodeInt (x.regs ell))).length) + 12) ∧
      FeasibleSpec x y zs := by
  set o₀ := x.regs outAddr with ho₀_def
  set ℓ' := x.regs ell with hℓ_def
  set f₀ := x.regs fr with hf₀_def
  obtain ⟨hlen, hflag, hblk⟩ := outputList_feasible_parts hout
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_o1 : Fits w (o₀ + 1) := hfit.of_le (by omega)
  have hf_o2 : Fits w (o₀ + 1 + 1) := hfit.of_le (by omega)
  have hf_end : Fits w (o₀ + 1 + (1 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length)) :=
    hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [← ho₀_def, ← hℓ_def, ← hf₀_def, hf1, hf_o1, hf_o2, hf_end, hlen, hflag]
  refine WP.of_spec (ExecWithin.loop_potential (w := w) (cond := .lt cur endAddr)
    (body := outerBody) (LoopInv ℓ' o₀ f₀ zs x.mem) (fun s => 8 * (s.regs endAddr - s.regs cur))
    (fun _ hs hc => outer_step hblk hval hdisj hfit hs hc)
    ⟨by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp, by wram_simp [hflag],
      by wram_simp, by wram_simp, by wram_simp [hlen]; omega, by wram_simp; exact Nat.zero_le _,
      by wram_simp [encodeIntOffset_zero], by wram_simp; rfl,
      fun _ _ hi => by wram_simp at hi,
      by wram_simp; exact MemUnchangedOutside.refl x.mem f₀ f₀⟩) fun y ⟨hy, hstop⟩ => ?_
  have hcnt : y.regs count = zs.length := idx_eq_of_offset_ge (ℓ' := ℓ') hy.count_le (by
    have hge : o₀ + 2 + (zs.flatMap (MinCostFlow.encodeInt ℓ')).length ≤
        o₀ + 2 + encodeIntOffset ℓ' zs (y.regs count) := by
      simpa only [Cond.holds_lt, hy.cur_eq, hy.endAddr_eq, not_lt] using hstop
    omega)
  refine ⟨by wram_simp [hlen]; omega, ⟨hy.feasible_eq, hcnt, hy.outAddr_eq, hy.ell_eq,
    hy.outArr_eq, by rw [hy.fr_eq, hcnt], fun j hj => hy.mags j hj (by omega),
    by rw [← hcnt]; exact hy.frame⟩⟩

/-- `ReadNonnegAnswer.program` on any `I.IsCorrectAnswer out` whose arcs have nonnegative lower
capacities and word-sized upper capacities runs in `8 * out.length + 12` instructions
(`O(|out| + 1)`). -/
theorem exec_correct {w : ℕ} {I : MinCostFlow.Instance} {out : List ℕ} (x : Data 14)
    (hout : outputList x.mem (x.regs outAddr) = out)
    (hell : x.regs ell = I.limbWidth)
    (hcorr : I.IsCorrectAnswer out)
    (hlo : ∀ j : Fin I.m, 0 ≤ (I.edge j).lower)
    (hhi : ∀ j : Fin I.m, Fits w (I.edge j).upper.toNat)
    (hdisj : x.regs outAddr + 1 + out.length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + I.m)) :
    ∃ y, ExecWithin w program x y (8 * out.length + 12) ∧ CorrectSpec I out x y := by
  rcases hcorr with ⟨rfl, hinfeas⟩ | ⟨f, hmin, rfl⟩
  · obtain ⟨y, hy, hs⟩ := exec_infeasible x hout
      (hfit.of_le (by simp only [List.length_singleton] at hdisj; omega))
    exact ⟨y, hy.mono (by simp only [List.length_singleton]; omega),
      ⟨hs.outAddr_eq, by rw [hs.ell_eq, hell], hs.outArr_eq,
        Or.inl ⟨hs.feasible_eq, hs.count_eq, hs.fr_eq, hs.mem, rfl, hinfeas⟩⟩⟩
  · set zs : List ℤ := (List.finRange I.m).map f
    have hz_flat : zs.flatMap (MinCostFlow.encodeInt I.limbWidth) =
        (List.finRange I.m).flatMap fun j => MinCostFlow.encodeInt I.limbWidth (f j) :=
      List.flatMap_map f (MinCostFlow.encodeInt I.limbWidth) (List.finRange I.m)
    have hz_len : zs.length = I.m := by simp only [zs, List.length_map, List.length_finRange]
    have hout' : outputList x.mem (x.regs outAddr) =
        1 :: zs.flatMap (MinCostFlow.encodeInt (x.regs ell)) := by rw [hell, hz_flat]; exact hout
    have hval : ∀ z ∈ zs, Fits w z.natAbs := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      exact (hhi j).of_le (nonneg_and_natAbs_le_of_isFeasible hmin.left (hlo j)).right
    have hdisj' : x.regs outAddr + 2 +
        (zs.flatMap (MinCostFlow.encodeInt (x.regs ell))).length ≤ x.regs fr := by
      rw [hell, hz_flat]; simp only [List.length_cons] at hdisj; omega
    obtain ⟨y, hy, hs⟩ := exec_feasible x hout' hval hdisj' (by rw [hz_len]; exact hfit)
    refine ⟨y, hy.mono (by rw [hell, hz_flat]; simp only [List.length_cons]; omega),
      ⟨hs.outAddr_eq, by rw [hs.ell_eq, hell], hs.outArr_eq, Or.inr ⟨hs.feasible_eq,
        by rw [hs.count_eq, hz_len], by rw [hs.fr_eq, hz_len],
        by simpa only [hz_len] using hs.frame, ⟨f, ⟨hmin,
          fun j => (nonneg_and_natAbs_le_of_isFeasible hmin.left (hlo j)).left, ?_, ?_⟩⟩⟩⟩⟩
    · intro j
      have h := hs.mag_eq j.1 (by rw [hz_len]; exact j.2)
      simp only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
      have hnn := (nonneg_and_natAbs_le_of_isFeasible hmin.left (hlo j)).left
      omega
    · intro j
      have h := hs.mag_eq j.1 (by rw [hz_len]; exact j.2)
      simp only [zs, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
      have hnn := (nonneg_and_natAbs_le_of_isFeasible hmin.left (hlo j)).left
      omega

end ReadNonnegAnswer

end Papers.arxiv_2608_30945.RAM.IO
