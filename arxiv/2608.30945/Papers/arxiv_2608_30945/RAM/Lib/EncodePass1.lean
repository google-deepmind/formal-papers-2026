/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.WordRAM.NatLog
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.Num

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2608_30945.RAM.Call.Oracle
import Mathlib.Data.List.TakeDrop

/-!
# In-memory flow instances and Pass 1 (`bitLength` and `limbWidth`)

This file defines the in-memory layout of a `MinCostFlow.Instance` (`HoldsEdge`, `EdgeBelow`,
`HoldsInstance`, `InstanceBelow`), the total input digit count (`edgeInputDigits`,
`instanceInputDigits`), and Pass 1 of `EncodeInstance`, which computes `I.bitLength` and
`I.limbWidth` in time `8 * I.bitLength + 95 * I.m + 27 * I.n + 35` without modifying memory.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM

/-! ## In-memory instance layout -/

/-- Five consecutive words at `base` represent `e : MinCostFlow.Edge` with capacities and cost held
in base `2 ^ ℓ`: `mem base = e.tail`, `mem (base + 1) = e.head`, and `mem (base + 2)`,
`mem (base + 3)`, `mem (base + 4)` are addresses of `e.lower`, `e.upper`, `e.cost`. -/
structure HoldsEdge (mem : ℕ → ℕ) (base ℓ : ℕ) (e : MinCostFlow.Edge) : Prop where
  /-- Word `0` holds `e.tail`. -/
  tail_eq : mem base = e.tail
  /-- Word `1` holds `e.head`. -/
  head_eq : mem (base + 1) = e.head
  /-- Word `2` points to `e.lower` in base `2 ^ ℓ`. -/
  lower_holds : HoldsInt mem (mem (base + 2)) ℓ e.lower
  /-- Word `3` points to `e.upper` in base `2 ^ ℓ`. -/
  upper_holds : HoldsInt mem (mem (base + 3)) ℓ e.upper
  /-- Word `4` points to `e.cost` in base `2 ^ ℓ`. -/
  cost_holds : HoldsInt mem (mem (base + 4)) ℓ e.cost

/-- An edge record at `base` and all three pointed numbers lie strictly below `bound`. -/
structure EdgeBelow (mem : ℕ → ℕ) (base ℓ bound : ℕ) (e : MinCostFlow.Edge) : Prop where
  /-- The 5-word record `[base, base + 5)` lies below `bound`. -/
  rec_below : base + 5 ≤ bound
  /-- The `lower` number lies below `bound`. -/
  lower_below : mem (base + 2) + 2 + intDigits ℓ e.lower ≤ bound
  /-- The `upper` number lies below `bound`. -/
  upper_below : mem (base + 3) + 2 + intDigits ℓ e.upper ≤ bound
  /-- The `cost` number lies below `bound`. -/
  cost_below : mem (base + 4) + 2 + intDigits ℓ e.cost ≤ bound

/-- Memory holds `I : MinCostFlow.Instance` at `(edgeBase, demBase)` in base `2 ^ ℓ`: `I.m`
5-word edge records starting at `edgeBase`, and `I.n` demand pointers starting at `demBase`. -/
structure HoldsInstance (mem : ℕ → ℕ) (edgeBase demBase ℓ : ℕ)
    (I : MinCostFlow.Instance) : Prop where
  /-- The demand list has length `I.n`. -/
  demand_len : I.demand.length = I.n
  /-- Edge `i` is held as a 5-word record at `edgeBase + 5 * i`. -/
  edges : ∀ i (hi : i < I.edges.length), HoldsEdge mem (edgeBase + 5 * i) ℓ (I.edges[i]'hi)
  /-- Demand `v` is held at the address stored in `demBase + v`. -/
  demands : ∀ v (hv : v < I.demand.length),
    HoldsInt mem (mem (demBase + v)) ℓ (I.demand[v]'hv)

/-- All input arrays and pointed numbers of `I` lie strictly below `bound`. -/
structure InstanceBelow (mem : ℕ → ℕ) (edgeBase demBase ℓ bound : ℕ)
    (I : MinCostFlow.Instance) : Prop where
  /-- Edge array `[edgeBase, edgeBase + 5 * I.m)` lies below `bound`. -/
  edgeArr_below : edgeBase + 5 * I.m ≤ bound
  /-- Demand array `[demBase, demBase + I.n)` lies below `bound`. -/
  demArr_below : demBase + I.n ≤ bound
  /-- Every edge record and its three numbers lie below `bound`. -/
  edges_below : ∀ i (hi : i < I.edges.length),
    EdgeBelow mem (edgeBase + 5 * i) ℓ bound (I.edges[i]'hi)
  /-- Every pointed demand number lies below `bound`. -/
  demands_below : ∀ v (hv : v < I.demand.length),
    mem (demBase + v) + 2 + intDigits ℓ (I.demand[v]'hv) ≤ bound

/-- Total base-`2 ^ ℓ` digit count of an edge's three signed integers (`lower`, `upper`, `cost`). -/
@[expose] def edgeInputDigits (ℓ : ℕ) (e : MinCostFlow.Edge) : ℕ :=
  intDigits ℓ e.lower + intDigits ℓ e.upper + intDigits ℓ e.cost

/-- Total base-`2 ^ ℓ` digit count of all capacities, costs, and demands of `I`. -/
@[expose] def instanceInputDigits (ℓ : ℕ) (I : MinCostFlow.Instance) : ℕ :=
  (I.edges.map (edgeInputDigits ℓ)).sum + (I.demand.map (intDigits ℓ)).sum

/-! ## Size bounds on `MinCostFlow.Instance` -/

/-- Every instance has `4 ≤ I.bitLength` (delegates to `RAM.four_le_bitLength`). -/
theorem four_le_bitLength (I : MinCostFlow.Instance) : 4 ≤ I.bitLength :=
  RAM.four_le_bitLength I

/-- Every instance has `2 ≤ I.limbWidth` (delegates to `RAM.two_le_limbWidth`). -/
theorem two_le_limbWidth (I : MinCostFlow.Instance) : 2 ≤ I.limbWidth :=
  RAM.two_le_limbWidth I

/-- `I.bitLength < 2 ^ I.limbWidth`. -/
theorem bitLength_lt_two_pow_limbWidth (I : MinCostFlow.Instance) :
    I.bitLength < 2 ^ I.limbWidth :=
  Nat.lt_pow_succ_log_self (by decide) I.bitLength

/-- `I.limbWidth ≤ I.bitLength` (delegates to `RAM.limbWidth_le_bitLength`). -/
theorem limbWidth_le_bitLength (I : MinCostFlow.Instance) : I.limbWidth ≤ I.bitLength :=
  RAM.limbWidth_le_bitLength I

/-- `10 * I.m ≤ (I.edges.map Edge.bits).sum`. -/
theorem ten_mul_m_le_edgeBits (I : MinCostFlow.Instance) :
    10 * I.m ≤ (I.edges.map MinCostFlow.Edge.bits).sum := by
  have h : ∀ l : List MinCostFlow.Edge, 10 * l.length ≤ (l.map MinCostFlow.Edge.bits).sum := by
    intro l
    induction l with
    | nil => simp only [List.length_nil, Nat.mul_zero, List.map_nil, List.sum_nil, le_refl]
    | cons e es ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, MinCostFlow.Edge.bits,
        MinCostFlow.intBits]
      omega
  exact h I.edges

/-- `2 * I.demand.length ≤ (I.demand.map intBits).sum`. -/
theorem two_mul_demand_le_demBits (I : MinCostFlow.Instance) :
    2 * I.demand.length ≤ (I.demand.map MinCostFlow.intBits).sum := by
  have h : ∀ l : List ℤ, 2 * l.length ≤ (l.map MinCostFlow.intBits).sum := by
    intro l
    induction l with
    | nil => simp only [List.length_nil, Nat.mul_zero, List.map_nil, List.sum_nil, le_refl]
    | cons d ds ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, MinCostFlow.intBits]
      omega
  exact h I.demand

/-- Length of `MinCostFlow.encodeInt k z` is `2 + intDigits k z`. -/
theorem length_encodeInt (k : ℕ) (z : ℤ) :
    (MinCostFlow.encodeInt k z).length = 2 + intDigits k z := by
  simp only [MinCostFlow.encodeInt, intDigits, List.length_cons]
  omega

/-- Length of `MinCostFlow.Edge.encode k e` is `8 + edgeInputDigits k e`. -/
theorem length_edgeEncode (k : ℕ) (e : MinCostFlow.Edge) :
    (MinCostFlow.Edge.encode k e).length = 8 + edgeInputDigits k e := by
  simp only [MinCostFlow.Edge.encode, edgeInputDigits, List.length_cons, List.length_append,
    length_encodeInt]
  omega

/-- Lower bound `3 + 8 * I.m + 2 * I.demand.length ≤ I.encode.length`. -/
theorem encode_length_ge (I : MinCostFlow.Instance) :
    3 + 8 * I.m + 2 * I.demand.length ≤ I.encode.length := by
  have he : ∀ l : List MinCostFlow.Edge,
      8 * l.length ≤ (l.flatMap (MinCostFlow.Edge.encode I.limbWidth)).length := by
    intro l
    induction l with
    | nil => simp only [List.length_nil, Nat.mul_zero, List.flatMap_nil, List.length_nil, le_refl]
    | cons e es ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, length_edgeEncode]
      omega
  have hd : ∀ l : List ℤ,
      2 * l.length ≤ (l.flatMap (MinCostFlow.encodeInt I.limbWidth)).length := by
    intro l
    induction l with
    | nil => simp only [List.length_nil, Nat.mul_zero, List.flatMap_nil, List.length_nil, le_refl]
    | cons d ds ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, length_encodeInt]
      omega
  have h1 := he I.edges
  have h2 := hd I.demand
  simp only [MinCostFlow.Instance.encode, MinCostFlow.Instance.m, List.length_cons,
    List.length_append] at *
  omega

/-! ## `EncodeInstance` register file and Pass 1 -/

namespace EncodeInstance

/-- Input: number of vertices `I.n` (preserved). -/
abbrev nReg : Fin 32 := 0
/-- Input: number of edges `I.m` (preserved). -/
abbrev mReg : Fin 32 := 1
/-- Input: base address of the 5-word edge array (preserved). -/
abbrev edgeBase : Fin 32 := 2
/-- Input: base address of the demand-pointer array (preserved). -/
abbrev demBase : Fin 32 := 3
/-- Input: source limb width `ℓ` (preserved). -/
abbrev ellIn : Fin 32 := 4
/-- Input/output: memory frontier (advanced by `1 + I.encode.length`). -/
abbrev fr : Fin 32 := 5
/-- Output: base address of the written `len :: I.encode` array (`x.regs fr`). -/
abbrev outAddr : Fin 32 := 6
/-- Output: computed target limb width `I.limbWidth`. -/
abbrev limbW : Fin 32 := 7
/-- Output/Pass 1 accumulator: computed `I.bitLength`. -/
abbrev bitLen : Fin 32 := 8
/-- Loop index (`0 .. I.m` or `0 .. I.n`). -/
abbrev idx : Fin 32 := 9
/-- Pointer advancing through the edge or demand array. -/
abbrev ptr : Fin 32 := 10
/-- Constant `1`. -/
abbrev one : Fin 32 := 11

/-- Register bank placing `NatLog.program` (4 registers) into `12 .. 15`. -/
@[expose] def logBank (r : Fin 4) : Fin 32 := ⟨12 + r.1, by omega⟩

/-- Register bank placing `IntBitsCode.program` (11 registers) into `12 .. 22`. -/
@[expose] def bitsBank (r : Fin 11) : Fin 32 := ⟨12 + r.1, by omega⟩

/-- Register bank placing `ConvertInt.program` (20 registers) into `12 .. 31`. -/
@[expose] def convBank (r : Fin 20) : Fin 32 := ⟨12 + r.1, by omega⟩

theorem logBank_injective : logBank.Injective := by
  intro i j h; exact Fin.ext (by simp only [logBank, Fin.mk.injEq] at h; omega)

theorem bitsBank_injective : bitsBank.Injective := by
  intro i j h; exact Fin.ext (by simp only [bitsBank, Fin.mk.injEq] at h; omega)

theorem convBank_injective : convBank.Injective := by
  intro i j h; exact Fin.ext (by simp only [convBank, Fin.mk.injEq] at h; omega)

/-- Argument register of `NatLog` in `logBank`. -/
abbrev logArg : Fin 32 := logBank NatLog.arg
/-- Result register of `NatLog` in `logBank`. -/
abbrev logRes : Fin 32 := logBank NatLog.result
/-- Input address register of `IntBitsCode` in `bitsBank`. -/
abbrev bAddr : Fin 32 := bitsBank IntBitsCode.addr
/-- Input limb width register of `IntBitsCode` in `bitsBank`. -/
abbrev bEll : Fin 32 := bitsBank IntBitsCode.ell
/-- Output `intBits` register of `IntBitsCode` in `bitsBank`. -/
abbrev bIbits : Fin 32 := bitsBank IntBitsCode.ibits
/-- Source address register of `ConvertInt` in `convBank`. -/
abbrev cSrc : Fin 32 := convBank ConvertInt.src
/-- Source limb width register of `ConvertInt` in `convBank`. -/
abbrev cEllIn : Fin 32 := convBank ConvertInt.ellIn
/-- Target limb width register of `ConvertInt` in `convBank`. -/
abbrev cEllOut : Fin 32 := convBank ConvertInt.ellOut
/-- Frontier register of `ConvertInt` in `convBank`. -/
abbrev cFr : Fin 32 := convBank ConvertInt.fr
/-- Temporary register in the scratch bank (`30`). -/
abbrev tmp : Fin 32 := convBank ConvertInt.tmp1

/-- Add `MinCostFlow.intBits (logArg : ℤ) = Nat.log 2 logArg + 2` to `bitLen`. -/
def addWordBits : Code .standard 32 := ram[
  ⟪NatLog.program.rename logBank⟫;
  bitLen ← bitLen + logRes;
  bitLen ← bitLen + one;
  bitLen ← bitLen + one
]

/-- Load the address at `*ptr`, add `MinCostFlow.intBits` of the held integer to `bitLen`, and
advance `ptr` by `1`. -/
def addIntBitsAtPtr : Code .standard 32 := ram[
  bAddr ← *ptr;
  bEll ← ellIn;
  ⟪IntBitsCode.program.rename bitsBank⟫;
  bitLen ← bitLen + bIbits;
  ptr ← ptr + one
]

/-- Pass 1 edge loop body: add `Edge.bits e` for edge `idx` and advance `ptr` by `5`. -/
def pass1EdgeBody : Code .standard 32 := ram[
  logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one;
  logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one;
  ⟪addIntBitsAtPtr⟫;
  ⟪addIntBitsAtPtr⟫;
  ⟪addIntBitsAtPtr⟫;
  idx ← idx + one
]

/-- Pass 1 demand loop body: add `intBits d_v` for vertex `idx` and advance `ptr`, `idx` by `1`. -/
def pass1DemBody : Code .standard 32 := ram[
  ⟪addIntBitsAtPtr⟫;
  idx ← idx + one
]

/-- Pass 1: compute `I.bitLength` in `bitLen` and `I.limbWidth` in `limbW` without writes. -/
def pass1 : Code .standard 32 := ram[
  one ← #1;
  bitLen ← #0;
  logArg ← nReg; ⟪addWordBits⟫;
  logArg ← mReg; ⟪addWordBits⟫;
  ptr ← edgeBase;
  idx ← #0;
  while idx < mReg do [ ⟪pass1EdgeBody⟫ ];
  ptr ← demBase;
  idx ← #0;
  while idx < nReg do [ ⟪pass1DemBody⟫ ];
  logArg ← bitLen;
  ⟪NatLog.program.rename logBank⟫;
  limbW ← logRes + one
]

/-- Renaming registers preserves `Code.IsRandFree` (delegates to `RAM.isRandFree_rename`). -/
theorem isRandFree_rename {B : Basis} {r s : ℕ} (f : Fin r → Fin s) {c : Code B r}
    (h : c.IsRandFree) : (c.rename f).IsRandFree :=
  RAM.isRandFree_rename f h

/-- `pass1` uses no randomness. -/
theorem pass1_isRandFree : pass1.IsRandFree := by
  have hnl : NatLog.program.IsRandFree := by decide +kernel
  have hib : IntBitsCode.program.IsRandFree := IntBitsCode.isRandFree
  unfold pass1 pass1EdgeBody pass1DemBody addWordBits addIntBitsAtPtr
  refine ⟨trivial, trivial, trivial, ⟨isRandFree_rename _ hnl, trivial, trivial, trivial⟩,
    trivial, ⟨isRandFree_rename _ hnl, trivial, trivial, trivial⟩, trivial, trivial,
    ⟨trivial, ⟨isRandFree_rename _ hnl, trivial, trivial, trivial⟩, trivial,
     trivial, ⟨isRandFree_rename _ hnl, trivial, trivial, trivial⟩, trivial,
     ⟨trivial, trivial, isRandFree_rename _ hib, trivial, trivial⟩,
     ⟨trivial, trivial, isRandFree_rename _ hib, trivial, trivial⟩,
     ⟨trivial, trivial, isRandFree_rename _ hib, trivial, trivial⟩, trivial⟩,
    trivial, trivial,
    ⟨⟨trivial, trivial, isRandFree_rename _ hib, trivial, trivial⟩, trivial⟩,
    trivial, isRandFree_rename _ hnl, trivial⟩

/-- Postcondition of `pass1`. -/
structure Pass1Spec (x y : Data 32) (I : MinCostFlow.Instance) : Prop where
  /-- Memory is completely unchanged by Pass 1. -/
  mem : y.mem = x.mem
  /-- `nReg` is preserved (`I.n`). -/
  n_eq : y.regs nReg = I.n
  /-- `mReg` is preserved (`I.m`). -/
  m_eq : y.regs mReg = I.m
  /-- `edgeBase` is preserved. -/
  edgeBase_eq : y.regs edgeBase = x.regs edgeBase
  /-- `demBase` is preserved. -/
  demBase_eq : y.regs demBase = x.regs demBase
  /-- `ellIn` is preserved. -/
  ellIn_eq : y.regs ellIn = x.regs ellIn
  /-- `fr` is preserved. -/
  fr_eq : y.regs fr = x.regs fr
  /-- `one` holds `1`. -/
  one_eq : y.regs one = 1
  /-- `bitLen` holds `I.bitLength`. -/
  bitLen_eq : y.regs bitLen = I.bitLength
  /-- `limbW` holds `I.limbWidth`. -/
  limbW_eq : y.regs limbW = I.limbWidth

/-! ### Pass 1 subprogram proofs -/

/-- Persistent registers unchanged across Pass 1 helper calls. -/
private structure P1Fixed (n₀ m₀ e₀ d₀ ℓ f₀ : ℕ) (s : Data 32) : Prop where
  n_eq : s.regs nReg = n₀
  m_eq : s.regs mReg = m₀
  e_eq : s.regs edgeBase = e₀
  d_eq : s.regs demBase = d₀
  ell_eq : s.regs ellIn = ℓ
  fr_eq : s.regs fr = f₀
  one_eq : s.regs one = 1

/-- Any register `< 12` is outside `logBank`. -/
private theorem logBank_ne_of_lt {i : Fin 32} (hi : i.1 < 12) (j : Fin 4) : logBank j ≠ i := by
  intro h; have := congrArg Fin.val h; simp only [logBank] at this; omega

/-- Any register `< 12` is outside `bitsBank`. -/
private theorem bitsBank_ne_of_lt {i : Fin 32} (hi : i.1 < 12) (j : Fin 11) : bitsBank j ≠ i := by
  intro h; have := congrArg Fin.val h; simp only [bitsBank] at this; omega

/-- Reading another register after `Data.set` returns the original value. -/
private theorem set_regs_of_ne {r : ℕ} (x : Data r) {i j : Fin r} (h : j ≠ i) (v : ℕ) :
    (x.set i v).regs j = x.regs j := by
  simp only [Data.set, Function.update_of_ne h]

/-- Single `const` instruction on `Code .standard 32`. -/
private theorem exec_const32 {w : ℕ} (d : Fin 32) (v : ℕ) (x : Data 32) (hf : Fits w v) :
    ExecWithin w (Code.op (.const d v) : Code .standard 32) x (x.set d v) 1 :=
  ExecWithin.const hf

/-- Single `copy` instruction on `Code .standard 32`. -/
private theorem exec_copy32 {w : ℕ} (d s : Fin 32) (x : Data 32) {v : ℕ} (hv : x.regs s = v) :
    ExecWithin w (Code.op (.copy d s) : Code .standard 32) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.copy

/-- Single `load` instruction on `Code .standard 32`. -/
private theorem exec_load32 {w : ℕ} (d a : Fin 32) (x : Data 32) {v : ℕ}
    (hv : x.mem (x.regs a) = v) :
    ExecWithin w (Code.op (.load d a) : Code .standard 32) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.load

/-- Single `add` instruction on `Code .standard 32`. -/
private theorem exec_add32 {w : ℕ} (d i j : Fin 32) (x : Data 32) {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hf : Fits w (vi + vj)) :
    ExecWithin w (Code.op (.bin .add d i j) : Code .standard 32) x (x.set d (vi + vj)) 1 := by
  simpa only [BinOp.eval, hi, hj] using
    ExecWithin.bin (w := w) (f := .add) (d := d) (i := i) (j := j) (x := x)
      (by simpa only [BinOp.eval, hi, hj] using hf)

/-- Execution of `addWordBits`: adds `intBits v` to `bitLen` in `4 * Nat.log 2 v + 8` steps. -/
private theorem exec_addWordBits {w v : ℕ} {s : Data 32}
    (h1 : s.regs one = 1) (harg : s.regs logArg = v)
    (h2 : Fits w 2) (hv : Fits w v) (hadd : Fits w (s.regs bitLen + MinCostFlow.intBits (v : ℤ))) :
    ∃ t, ExecWithin w addWordBits s t (4 * Nat.log 2 v + 8) ∧
      t.mem = s.mem ∧ t.regs bitLen = s.regs bitLen + MinCostFlow.intBits (v : ℤ) ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → t.regs r = s.regs r := by
  have hca : (s.comap logBank).regs NatLog.arg = v := by
    simpa only [Data.comap, Function.comp_apply] using harg
  have hf_l1 : Fits w (Nat.log 2 v + 1) :=
    hadd.of_le (by unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega)
  obtain ⟨u, hu_exec, hu_post, hu_frame⟩ := ExecWithin.rename_post logBank_injective
    (NatLog.exec (w := w) (s.comap logBank) h2 (hca ▸ hv) (hca ▸ hf_l1))
  obtain ⟨hu_res, hu_mem, _, _⟩ := hu_post
  have hu_res' : u.regs logRes = Nat.log 2 v := by
    dsimp only [Data.comap, Function.comp_apply] at hu_res
    rw [harg] at hu_res; exact hu_res
  have hu_bl : u.regs bitLen = s.regs bitLen := hu_frame bitLen (logBank_ne_of_lt (by decide))
  have hu_one : u.regs one = 1 := by
    rw [hu_frame one (logBank_ne_of_lt (by decide)), h1]
  have hf_a1 : Fits w (s.regs bitLen + Nat.log 2 v) :=
    hadd.of_le (by unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega)
  have hf_a2 : Fits w (s.regs bitLen + Nat.log 2 v + 1) :=
    hadd.of_le (by unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega)
  have hf_a3 : Fits w (s.regs bitLen + Nat.log 2 v + 1 + 1) :=
    hadd.of_le (by unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega)
  have htail : ∃ t, ExecWithin w (ram[
      bitLen ← bitLen + logRes; bitLen ← bitLen + one; bitLen ← bitLen + one ] : Code .standard 32)
      u t 3 ∧ t.mem = s.mem ∧ t.regs bitLen = s.regs bitLen + MinCostFlow.intBits (v : ℤ) ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → t.regs r = s.regs r := by
    refine WP.exists_execWithin ?_
    wram_exec [hu_bl, hu_res', hu_one, hf_a1, hf_a2, hf_a3]
    have hu_m : u.mem = s.mem := hu_mem
    refine ⟨by wram_simp [hu_m],
      by wram_simp [MinCostFlow.intBits, Int.natAbs_natCast]; omega, fun r hr hne => ?_⟩
    wram_simp [hne]
    exact hu_frame r (logBank_ne_of_lt hr)
  obtain ⟨t, ht_exec, ht_mem, ht_bl, ht_fr⟩ := htail
  exact ⟨t, (hu_exec.seq ht_exec).mono (by rw [hca]), ht_mem, ht_bl, ht_fr⟩

/-- Execution of `addIntBitsAtPtr`: adds `intBits z` for `*ptr` and advances `ptr` by `1`, in
`4 * topDigitLog ℓ z.natAbs + 24` instructions. -/
private theorem exec_addIntBitsAtPtr {w ℓ : ℕ} {z : ℤ} {s : Data 32}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (h1 : s.regs one = 1) (hell : s.regs ellIn = ℓ)
    (hz : HoldsInt s.mem (s.mem (s.regs ptr)) ℓ z)
    (hf_addr : Fits w (s.mem (s.regs ptr) + 2 + intDigits ℓ z))
    (hf_ptr1 : Fits w (s.regs ptr + 1))
    (hf_add : Fits w (s.regs bitLen + MinCostFlow.intBits z)) :
    ∃ t, ExecWithin w addIntBitsAtPtr s t (4 * topDigitLog ℓ z.natAbs + 24) ∧
      t.mem = s.mem ∧ t.regs bitLen = s.regs bitLen + MinCostFlow.intBits z ∧
      t.regs ptr = s.regs ptr + 1 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → t.regs r = s.regs r := by
  let a := (s.set bAddr (s.mem (s.regs ptr))).set bEll ℓ
  have hpre : ExecWithin w (ram[ bAddr ← *ptr; bEll ← ellIn ] : Code .standard 32) s a 2 :=
    (exec_load32 bAddr ptr s rfl).seq
      (exec_copy32 bEll ellIn _ (v := ℓ) (by rw [set_regs_of_ne _ (by decide), hell]))
  have hca : (a.comap bitsBank).regs IntBitsCode.addr = s.mem (s.regs ptr) := by
    dsimp only [a, Data.comap, Function.comp_apply]; wram_simp
  have hce : (a.comap bitsBank).regs IntBitsCode.ell = ℓ := by
    dsimp only [a, Data.comap, Function.comp_apply]; wram_simp
  have hf_bits : Fits w (MinCostFlow.intBits z) := hf_add.of_le (by omega)
  obtain ⟨u, hu_exec, hu_spec, hu_frame⟩ := ExecWithin.rename_post bitsBank_injective
    (IntBitsCode.exec (w := w) (z := z) (a.comap bitsBank) (hce ▸ hℓ) (hce ▸ hf_pow)
      (by rw [hca, hce]; exact hz)
      (by rw [hca, hce]; exact hf_addr) hf_bits)
  have hu_mem : u.mem = s.mem := by
    have h := hu_spec.mem
    dsimp only [Data.comap, a, Data.set_mem] at h; exact h
  have hu_ib : u.regs bIbits = MinCostFlow.intBits z := by
    simpa only [Data.comap, Function.comp_apply] using hu_spec.ibits_eq
  have ha_lt : ∀ r : Fin 32, r.1 < 12 → a.regs r = s.regs r := fun r hr => by
    dsimp only [a]
    rw [set_regs_of_ne _ (bitsBank_ne_of_lt hr _).symm,
      set_regs_of_ne _ (bitsBank_ne_of_lt hr _).symm]
  have hu_lt : ∀ r : Fin 32, r.1 < 12 → u.regs r = s.regs r := fun r hr => by
    rw [hu_frame r (bitsBank_ne_of_lt hr), ha_lt r hr]
  have htail : ∃ t, ExecWithin w (ram[
      bitLen ← bitLen + bIbits; ptr ← ptr + one ] : Code .standard 32) u t 2 ∧
      t.mem = s.mem ∧ t.regs bitLen = s.regs bitLen + MinCostFlow.intBits z ∧
      t.regs ptr = s.regs ptr + 1 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → t.regs r = s.regs r := by
    refine WP.exists_execWithin ?_
    wram_exec [hu_lt bitLen (by decide), hu_lt ptr (by decide), hu_lt one (by decide),
      h1, hu_ib, hf_add, hf_ptr1]
    refine ⟨by wram_simp [hu_mem], by wram_simp, by wram_simp, fun r hr hne1 hne2 => ?_⟩
    wram_simp [hne1, hne2]
    exact hu_lt r hr
  obtain ⟨t, ht_exec, ht_mem, ht_bl, ht_ptr, ht_fr⟩ := htail
  have hcomb : ExecWithin w addIntBitsAtPtr s t (4 * topDigitLog ℓ z.natAbs + 24) := by
    obtain ⟨n₁, hn₁, he₁⟩ := hpre
    obtain ⟨n₂, hn₂, he₂⟩ := hu_exec
    obtain ⟨n₃, hn₃, he₃⟩ := ht_exec
    cases he₁ with
    | seq h11 h12 => exact ⟨_, by rw [hce] at hn₂; omega, h11.seq (h12.seq (he₂.seq he₃))⟩
  exact ⟨t, hcomb, ht_mem, ht_bl, ht_ptr, ht_fr⟩

/-- Helper: `Fits w 2` from `Fits w (2 ^ I.limbWidth)`. -/
private theorem fits_two_of_limbWidth {w : ℕ} {I : MinCostFlow.Instance}
    (hf : Fits w (2 ^ I.limbWidth)) : Fits w 2 :=
  hf.of_le (by
    have h2 := two_le_limbWidth I
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2
    omega)

/-- Helper: `load + addWordBits + ptr++` on a single word at `*ptr`. -/
private theorem exec_wordAtPtr {w v : ℕ} {s : Data 32}
    (h1 : s.regs one = 1) (hread : s.mem (s.regs ptr) = v)
    (h2 : Fits w 2) (hv : Fits w v) (hptr1 : Fits w (s.regs ptr + 1))
    (hadd : Fits w (s.regs bitLen + MinCostFlow.intBits (v : ℤ))) :
    ∃ t, ExecWithin w (ram[ logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one ] : Code .standard 32)
        s t (4 * Nat.log 2 v + 10) ∧
      t.mem = s.mem ∧ t.regs bitLen = s.regs bitLen + MinCostFlow.intBits (v : ℤ) ∧
      t.regs ptr = s.regs ptr + 1 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → t.regs r = s.regs r := by
  let s1 := s.set logArg v
  have hld := exec_load32 (w := w) logArg ptr s hread
  obtain ⟨s2, hs2_exec, hs2_mem, hs2_bl, hs2_fr⟩ :=
    exec_addWordBits (w := w) (v := v) (s := s1)
      (by dsimp only [s1]; rw [set_regs_of_ne _ (by decide), h1])
      (by dsimp only [s1]; wram_simp) h2 hv
      (by dsimp only [s1]; rw [set_regs_of_ne _ (by decide)]; exact hadd)
  let t := s2.set ptr (s.regs ptr + 1)
  have hinc := exec_add32 ptr ptr one s2
    (by rw [hs2_fr ptr (by decide) (by decide)]
        dsimp only [s1]; exact set_regs_of_ne _ (by decide) _)
    (by rw [hs2_fr one (by decide) (by decide)]; dsimp only [s1]
        rw [set_regs_of_ne _ (by decide), h1])
    hptr1
  refine ⟨t, (hld.seq (hs2_exec.seq hinc)).mono (by omega),
    by dsimp only [t]; rw [Data.set_mem, hs2_mem]; rfl,
    by dsimp only [t]; rw [set_regs_of_ne _ (by decide), hs2_bl]
       dsimp only [s1]; rw [set_regs_of_ne _ (by decide)],
    by dsimp only [t]; wram_simp, fun r hr hne1 hne2 => ?_⟩
  dsimp only [t]
  rw [set_regs_of_ne _ hne2, hs2_fr r hr hne1]
  dsimp only [s1]
  exact set_regs_of_ne _ (logBank_ne_of_lt hr _).symm _

/-- Frame-preserving copy of `P1Fixed` when registers `< 12` other than `bitLen`, `ptr`, `idx`
match. -/
private theorem P1Fixed.of_regs_lt {n₀ m₀ e₀ d₀ ℓ f₀ : ℕ} {s t : Data 32}
    (hsf : P1Fixed n₀ m₀ e₀ d₀ ℓ f₀ s)
    (heq : ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → r ≠ idx → t.regs r = s.regs r) :
    P1Fixed n₀ m₀ e₀ d₀ ℓ f₀ t :=
  ⟨by rw [heq nReg (by decide) (by decide) (by decide) (by decide), hsf.n_eq],
   by rw [heq mReg (by decide) (by decide) (by decide) (by decide), hsf.m_eq],
   by rw [heq edgeBase (by decide) (by decide) (by decide) (by decide), hsf.e_eq],
   by rw [heq demBase (by decide) (by decide) (by decide) (by decide), hsf.d_eq],
   by rw [heq ellIn (by decide) (by decide) (by decide) (by decide), hsf.ell_eq],
   by rw [heq fr (by decide) (by decide) (by decide) (by decide), hsf.fr_eq],
   by rw [heq one (by decide) (by decide) (by decide) (by decide), hsf.one_eq]⟩

/-- Count bits of `e.tail` and `e.head` in `pass1EdgeBody`. -/
private theorem pass1Edge_endpoints {w p ℓ f₀ : ℕ} {e : MinCostFlow.Edge} {m₀ : ℕ → ℕ}
    {s : Data 32} (h1 : s.regs one = 1) (hsm : s.mem = m₀) (hptr : s.regs ptr = p)
    (h2 : Fits w 2) (hf_tail : Fits w e.tail) (hf_head : Fits w e.head)
    (hf_fr : Fits w (f₀ + 1)) (hfit_bl : Fits w (s.regs bitLen + MinCostFlow.Edge.bits e))
    (he : HoldsEdge m₀ p ℓ e) (heb : EdgeBelow m₀ p ℓ f₀ e) :
    ∃ s2, ExecWithin w (ram[
        logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one;
        logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one ] : Code .standard 32) s s2
        (4 * Nat.log 2 e.tail + 4 * Nat.log 2 e.head + 20) ∧
      s2.mem = m₀ ∧ s2.regs ptr = p + 2 ∧
      s2.regs bitLen = s.regs bitLen + MinCostFlow.intBits e.tail + MinCostFlow.intBits e.head ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → s2.regs r = s.regs r := by
  have hf_p : ∀ k ≤ 2, Fits w (p + k) := fun k hk => hf_fr.of_le (by have := heb.rec_below; omega)
  obtain ⟨s1, hs1_exec, hs1_mem, hs1_bl, hs1_ptr, hs1_fr⟩ :=
    exec_wordAtPtr (s := s) h1 (by rw [hsm, hptr]; exact he.tail_eq) h2 hf_tail
      (by rw [hptr]; exact hf_p 1 (by omega))
      (hfit_bl.of_le (by unfold MinCostFlow.Edge.bits; omega))
  obtain ⟨s2, hs2_exec, hs2_mem, hs2_bl, hs2_ptr, hs2_fr⟩ :=
    exec_wordAtPtr (s := s1)
      (by rw [hs1_fr one (by decide) (by decide) (by decide), h1])
      (by rw [hs1_mem, hsm, hs1_ptr, hptr]; exact he.head_eq) h2 hf_head
      (by rw [hs1_ptr, hptr]; exact hf_p 2 (by omega))
      (hfit_bl.of_le (by rw [hs1_bl]; unfold MinCostFlow.Edge.bits; omega))
  have hcomb : ExecWithin w (ram[
      logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one;
      logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one ] : Code .standard 32) s s2
      (4 * Nat.log 2 e.tail + 4 * Nat.log 2 e.head + 20) := by
    obtain ⟨n1, hn1, he1⟩ := hs1_exec; obtain ⟨n2, hn2, he2⟩ := hs2_exec
    cases he1 with | seq ha hb => cases hb with | seq hb hc =>
    exact ⟨_, by omega, ha.seq (hb.seq (hc.seq he2))⟩
  exact ⟨s2, hcomb, hs2_mem.trans (hs1_mem.trans hsm), by rw [hs2_ptr, hs1_ptr, hptr],
    by rw [hs2_bl, hs1_bl], fun r hr h1' h2' => by rw [hs2_fr r hr h1' h2', hs1_fr r hr h1' h2']⟩

/-- Count bits of `e.lower`, `e.upper`, and `e.cost` in `pass1EdgeBody`. -/
private theorem pass1Edge_ints {w p ℓ f₀ : ℕ} {e : MinCostFlow.Edge} {m₀ : ℕ → ℕ}
    {s : Data 32} (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ))
    (h1 : s.regs one = 1) (hell : s.regs ellIn = ℓ) (hsm : s.mem = m₀) (hptr : s.regs ptr = p + 2)
    (hf_fr : Fits w (f₀ + 1))
    (hfit_bl : Fits w (s.regs bitLen + MinCostFlow.intBits e.lower +
      MinCostFlow.intBits e.upper + MinCostFlow.intBits e.cost))
    (he : HoldsEdge m₀ p ℓ e) (heb : EdgeBelow m₀ p ℓ f₀ e) :
    ∃ s5, ExecWithin w (addIntBitsAtPtr.seq (addIntBitsAtPtr.seq addIntBitsAtPtr)) s s5
        (4 * topDigitLog ℓ e.lower.natAbs + 4 * topDigitLog ℓ e.upper.natAbs +
          4 * topDigitLog ℓ e.cost.natAbs + 72) ∧
      s5.mem = m₀ ∧ s5.regs ptr = p + 5 ∧
      s5.regs bitLen = s.regs bitLen + MinCostFlow.intBits e.lower +
        MinCostFlow.intBits e.upper + MinCostFlow.intBits e.cost ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → s5.regs r = s.regs r := by
  have hf_p : ∀ k ≤ 5, Fits w (p + k) := fun k hk => hf_fr.of_le (by have := heb.rec_below; omega)
  obtain ⟨s3, hs3_exec, hs3_mem, hs3_bl, hs3_ptr, hs3_fr⟩ :=
    exec_addIntBitsAtPtr hℓ hf_pow (s := s) h1 hell
      (by rw [hsm, hptr]; exact he.lower_holds)
      (hf_fr.of_le (by rw [hsm, hptr]; have := heb.lower_below; omega))
      (by rw [hptr]; exact hf_p 3 (by omega)) (hfit_bl.of_le (by omega))
  obtain ⟨s4, hs4_exec, hs4_mem, hs4_bl, hs4_ptr, hs4_fr⟩ :=
    exec_addIntBitsAtPtr hℓ hf_pow (s := s3)
      (by rw [hs3_fr one (by decide) (by decide) (by decide), h1])
      (by rw [hs3_fr ellIn (by decide) (by decide) (by decide), hell])
      (by rw [hs3_mem, hsm, hs3_ptr, hptr]; exact he.upper_holds)
      (hf_fr.of_le (by
        rw [hs3_mem, hsm, hs3_ptr, hptr, show p + 2 + 1 = p + 3 by omega]
        have := heb.upper_below; omega))
      (by rw [hs3_ptr, hptr]; exact hf_p 4 (by omega))
      (hfit_bl.of_le (by rw [hs3_bl]; omega))
  obtain ⟨s5, hs5_exec, hs5_mem, hs5_bl, hs5_ptr, hs5_fr⟩ :=
    exec_addIntBitsAtPtr hℓ hf_pow (s := s4)
      (by rw [hs4_fr one (by decide) (by decide) (by decide),
              hs3_fr one (by decide) (by decide) (by decide), h1])
      (by rw [hs4_fr ellIn (by decide) (by decide) (by decide),
              hs3_fr ellIn (by decide) (by decide) (by decide), hell])
      (by rw [hs4_mem, hs3_mem, hsm, hs4_ptr, hs3_ptr, hptr,
              show p + 2 + 1 + 1 = p + 4 by omega]; exact he.cost_holds)
      (hf_fr.of_le (by
        rw [hs4_mem, hs3_mem, hsm, hs4_ptr, hs3_ptr, hptr, show p + 2 + 1 + 1 = p + 4 by omega]
        have := heb.cost_below; omega))
      (by rw [hs4_ptr, hs3_ptr, hptr]; exact hf_p 5 (by omega))
      (hfit_bl.of_le (by rw [hs4_bl, hs3_bl]))
  exact ⟨s5, (hs3_exec.seq (hs4_exec.seq hs5_exec)).mono (by omega),
    hs5_mem.trans (hs4_mem.trans (hs3_mem.trans hsm)), by rw [hs5_ptr, hs4_ptr, hs3_ptr, hptr],
    by rw [hs5_bl, hs4_bl, hs3_bl],
    fun r hr h1' h2' => by rw [hs5_fr r hr h1' h2', hs4_fr r hr h1' h2', hs3_fr r hr h1' h2']⟩

/-- Sequence the three stages of `pass1EdgeBody` (endpoints, integer fields, index increment). -/
private theorem pass1EdgeBody_seq {w t1 t2 t3 T : ℕ} {s s2 s5 t : Data 32}
    (h1 : ExecWithin w (ram[logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one;
      logArg ← *ptr; ⟪addWordBits⟫; ptr ← ptr + one] : Code .standard 32) s s2 t1)
    (h2 : ExecWithin w (ram[⟪addIntBitsAtPtr⟫; ⟪addIntBitsAtPtr⟫; ⟪addIntBitsAtPtr⟫] :
      Code .standard 32) s2 s5 t2)
    (h3 : ExecWithin w (ram[idx ← idx + one] : Code .standard 32) s5 t t3)
    (htime : t1 + t2 + t3 ≤ T) :
    ExecWithin w pass1EdgeBody s t T := by
  obtain ⟨n1, hn1, he1⟩ := h1; obtain ⟨n2, hn2, he2⟩ := h2; obtain ⟨n3, hn3, he3⟩ := h3
  cases he1 with | seq ha hb => cases hb with | seq hb hc => cases hc with | seq hc hd =>
  cases hd with | seq hd hf => cases hf with | seq hf hg =>
  cases he2 with | seq h3' h4' => cases h4' with | seq h4' h5' =>
  exact ⟨_, by omega,
    ha.seq (hb.seq (hc.seq (hd.seq (hf.seq (hg.seq (h3'.seq (h4'.seq (h5'.seq he3))))))))⟩

/-- One iteration of `pass1EdgeBody` on edge `i < I.m`. -/
private theorem pass1EdgeBody_step {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_ends : ∀ e ∈ I.edges, Fits w e.tail ∧ Fits w e.head)
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P1Fixed I.n I.m e₀ d₀ ℓ f₀ s) (hsm : s.mem = m₀)
    (hlt : s.regs idx < I.m) (hptr : s.regs ptr = e₀ + 5 * s.regs idx)
    (hbl : s.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
      ((I.edges.take (s.regs idx)).map MinCostFlow.Edge.bits).sum) :
    ∃ t, ExecWithin w pass1EdgeBody s t (4 * MinCostFlow.Edge.bits (I.edges[s.regs idx]'hlt) + 93) ∧
      P1Fixed I.n I.m e₀ d₀ ℓ f₀ t ∧ t.mem = m₀ ∧
      t.regs idx = s.regs idx + 1 ∧ t.regs ptr = e₀ + 5 * (s.regs idx + 1) ∧
      t.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
        ((I.edges.take (s.regs idx + 1)).map MinCostFlow.Edge.bits).sum := by
  let e := I.edges[s.regs idx]'hlt
  have he : HoldsEdge m₀ (e₀ + 5 * s.regs idx) ℓ e := hinst.edges (s.regs idx) hlt
  have heb : EdgeBelow m₀ (e₀ + 5 * s.regs idx) ℓ f₀ e := hbelow.edges_below (s.regs idx) hlt
  have hfit_bl : Fits w I.bitLength := hf_pow'.of_le (bitLength_lt_two_pow_limbWidth I).le
  have htake_e : ((I.edges.take (s.regs idx + 1)).map MinCostFlow.Edge.bits).sum =
      ((I.edges.take (s.regs idx)).map MinCostFlow.Edge.bits).sum + MinCostFlow.Edge.bits e := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
  have hbl_e : s.regs bitLen + MinCostFlow.Edge.bits e ≤ I.bitLength := by
    have hsub : ((I.edges.take (s.regs idx + 1)).map MinCostFlow.Edge.bits).sum ≤
        (I.edges.map MinCostFlow.Edge.bits).sum :=
      List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) (fun _ _ => Nat.zero_le _)
    rw [hbl, Nat.add_assoc, ← htake_e]; unfold MinCostFlow.Instance.bitLength; omega
  have ⟨hf_tail, hf_head⟩ := hf_ends e (List.getElem_mem hlt)
  have hf_f1 : Fits w (f₀ + 1) := hf_fr.of_le (by omega)
  have hf_i1 : Fits w (s.regs idx + 1) := hfit_bl.of_le (by
    have := ten_mul_m_le_edgeBits I; unfold MinCostFlow.Instance.bitLength; omega)
  obtain ⟨s2, hs2_exec, hs2_mem, hs2_ptr, hs2_bl, hs2_fr⟩ :=
    pass1Edge_endpoints hsf.one_eq hsm hptr (fits_two_of_limbWidth hf_pow') hf_tail hf_head
      hf_f1 (hfit_bl.of_le hbl_e) he heb
  obtain ⟨s5, hs5_exec, hs5_mem, hs5_ptr, hs5_bl, hs5_fr⟩ :=
    pass1Edge_ints hℓ hf_pow (s := s2)
      (by rw [hs2_fr one (by decide) (by decide) (by decide), hsf.one_eq])
      (by rw [hs2_fr ellIn (by decide) (by decide) (by decide), hsf.ell_eq])
      hs2_mem hs2_ptr hf_f1
      (hfit_bl.of_le (by rw [hs2_bl]; unfold MinCostFlow.Edge.bits at hbl_e; omega)) he heb
  have hs5_lt : ∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → r ≠ ptr → s5.regs r = s.regs r :=
    fun r hr h1 h2 => by rw [hs5_fr r hr h1 h2, hs2_fr r hr h1 h2]
  let t := s5.set idx (s.regs idx + 1)
  have hinc_i := exec_add32 idx idx one s5 (hs5_lt idx (by decide) (by decide) (by decide))
    (by rw [hs5_lt one (by decide) (by decide) (by decide), hsf.one_eq]) hf_i1
  have htime : (4 * Nat.log 2 e.tail + 4 * Nat.log 2 e.head + 20) +
      (4 * topDigitLog ℓ e.lower.natAbs + 4 * topDigitLog ℓ e.upper.natAbs +
        4 * topDigitLog ℓ e.cost.natAbs + 72) + 1 ≤ 4 * MinCostFlow.Edge.bits e + 93 := by
    have := topDigitLog_le_log (ℓ := ℓ) (n := e.lower.natAbs) hℓ
    have := topDigitLog_le_log (ℓ := ℓ) (n := e.upper.natAbs) hℓ
    have := topDigitLog_le_log (ℓ := ℓ) (n := e.cost.natAbs) hℓ
    unfold MinCostFlow.Edge.bits MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega
  refine ⟨t, pass1EdgeBody_seq hs2_exec hs5_exec hinc_i htime,
    hsf.of_regs_lt (fun r hr h1 h2 h3 => by
      dsimp only [t]; rw [set_regs_of_ne _ h3, hs5_lt r hr h1 h2]),
    by dsimp only [t]; rw [Data.set_mem, hs5_mem], by dsimp only [t]; wram_simp,
    by dsimp only [t]; wram_simp [hs5_ptr]; omega, ?_⟩
  dsimp only [t]; wram_simp [hs5_bl, hs2_bl, hbl, htake_e]; unfold MinCostFlow.Edge.bits; omega

/-- Full Pass 1 edge loop over `0 .. I.m - 1`. -/
private theorem exec_pass1EdgeLoop {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_ends : ∀ e ∈ I.edges, Fits w e.tail ∧ Fits w e.head)
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P1Fixed I.n I.m e₀ d₀ ℓ f₀ s) (hsm : s.mem = m₀)
    (hi0 : s.regs idx = 0) (hptr0 : s.regs ptr = e₀)
    (hbl0 : s.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m) :
    ∃ t, ExecWithin w (Code.loop (.lt idx mReg) pass1EdgeBody) s t
        (4 * (I.edges.map MinCostFlow.Edge.bits).sum + 95 * I.m + 2) ∧
      P1Fixed I.n I.m e₀ d₀ ℓ f₀ t ∧ t.mem = m₀ ∧
      t.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
        (I.edges.map MinCostFlow.Edge.bits).sum := by
  suffices ∀ R, ∀ {s : Data 32}, P1Fixed I.n I.m e₀ d₀ ℓ f₀ s → s.mem = m₀ →
      s.regs idx ≤ I.m → I.m - s.regs idx = R → s.regs ptr = e₀ + 5 * s.regs idx →
      s.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
        ((I.edges.take (s.regs idx)).map MinCostFlow.Edge.bits).sum →
      ∃ t, ExecWithin w (Code.loop (.lt idx mReg) pass1EdgeBody) s t
          (4 * ((I.edges.drop (s.regs idx)).map MinCostFlow.Edge.bits).sum + 95 * R + 2) ∧
        P1Fixed I.n I.m e₀ d₀ ℓ f₀ t ∧ t.mem = m₀ ∧
        t.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
          (I.edges.map MinCostFlow.Edge.bits).sum by
    have := this I.m hsf hsm (by omega) (by omega) (by omega)
      (by rw [hi0, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]; exact hbl0)
    rwa [hi0, List.drop_zero] at this
  intro R
  induction R with
  | zero =>
    intro s hsf hsm hle hR hptr hbl
    have heq : s.regs idx = I.m := by omega
    have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := pass1EdgeBody)
      (cond := .lt idx mReg) (x := s) (by simp only [Cond.holds_lt, hsf.m_eq]; omega)
    refine ⟨s, hexit.mono (by omega), hsf, hsm, ?_⟩
    rwa [heq, show I.m = I.edges.length from rfl, List.take_length] at hbl
  | succ R ih =>
    intro s hsf hsm hle hR hptr hbl
    have hlt : s.regs idx < I.m := by omega
    have hcond : (Cond.lt idx mReg).Holds s := by simp only [Cond.holds_lt, hsf.m_eq]; exact hlt
    have hdrop : ((I.edges.drop (s.regs idx)).map MinCostFlow.Edge.bits).sum =
        MinCostFlow.Edge.bits (I.edges[s.regs idx]'hlt) +
        ((I.edges.drop (s.regs idx + 1)).map MinCostFlow.Edge.bits).sum := by
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
    obtain ⟨u, hu_exec, huf, hum, hui, hup, hubl⟩ :=
      pass1EdgeBody_step hℓ hf_pow hf_pow' hf_ends hf_fr hinst hbelow hsf hsm hlt hptr hbl
    obtain ⟨t, ht_exec, htf, htm, htbl⟩ :=
      ih huf hum (by omega) (by omega) (by omega) (by rw [hui]; exact hubl)
    exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono (by rw [hui, hdrop]; omega),
      htf, htm, htbl⟩

/-- One iteration of `pass1DemBody` on vertex `v < I.n`. -/
private theorem pass1DemBody_step {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P1Fixed I.n I.m e₀ d₀ ℓ f₀ s) (hsm : s.mem = m₀)
    (hlt : s.regs idx < I.demand.length) (hptr : s.regs ptr = d₀ + s.regs idx)
    (hbl : s.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
      (I.edges.map MinCostFlow.Edge.bits).sum +
      ((I.demand.take (s.regs idx)).map MinCostFlow.intBits).sum) :
    ∃ t, ExecWithin w pass1DemBody s t (4 * MinCostFlow.intBits (I.demand[s.regs idx]'hlt) + 25) ∧
      P1Fixed I.n I.m e₀ d₀ ℓ f₀ t ∧ t.mem = m₀ ∧
      t.regs idx = s.regs idx + 1 ∧ t.regs ptr = d₀ + (s.regs idx + 1) ∧
      t.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
        (I.edges.map MinCostFlow.Edge.bits).sum +
        ((I.demand.take (s.regs idx + 1)).map MinCostFlow.intBits).sum := by
  let d := I.demand[s.regs idx]'hlt
  have hfit_bl : Fits w I.bitLength := hf_pow'.of_le (bitLength_lt_two_pow_limbWidth I).le
  have htake_d : ((I.demand.take (s.regs idx + 1)).map MinCostFlow.intBits).sum =
      ((I.demand.take (s.regs idx)).map MinCostFlow.intBits).sum + MinCostFlow.intBits d := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
  have hsum_le : s.regs bitLen + MinCostFlow.intBits d ≤ I.bitLength := by
    have hsub : ((I.demand.take (s.regs idx + 1)).map MinCostFlow.intBits).sum ≤
        (I.demand.map MinCostFlow.intBits).sum :=
      List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) (fun _ _ => Nat.zero_le _)
    rw [hbl, Nat.add_assoc, ← htake_d]; unfold MinCostFlow.Instance.bitLength; omega
  have hf_v1 : Fits w (s.regs idx + 1) := hfit_bl.of_le (by
    have := two_mul_demand_le_demBits I; unfold MinCostFlow.Instance.bitLength; omega)
  obtain ⟨u, hu_exec, hu_mem, hu_bl, hu_ptr, hu_fr⟩ :=
    exec_addIntBitsAtPtr hℓ hf_pow (s := s) hsf.one_eq hsf.ell_eq
      (by rw [hsm, hptr]; exact hinst.demands (s.regs idx) hlt)
      (hf_fr.of_le (by rw [hsm, hptr]; have := hbelow.demands_below (s.regs idx) hlt
                       dsimp only [d] at this ⊢; omega))
      (hf_fr.of_le (by rw [hptr]; have := hbelow.demArr_below; have := hinst.demand_len; omega))
      (hfit_bl.of_le hsum_le)
  let t := u.set idx (s.regs idx + 1)
  have hinc := exec_add32 idx idx one u
    (hu_fr idx (by decide) (by decide) (by decide))
    (by rw [hu_fr one (by decide) (by decide) (by decide), hsf.one_eq]) hf_v1
  have htl := topDigitLog_le_log (ℓ := ℓ) (n := d.natAbs) hℓ
  refine ⟨t, (hu_exec.seq hinc).mono (by
      unfold MinCostFlow.intBits; dsimp only [d] at htl ⊢; omega),
    ⟨by dsimp only [t]; wram_simp [hu_fr nReg (by decide) (by decide) (by decide), hsf.n_eq],
     by dsimp only [t]; wram_simp [hu_fr mReg (by decide) (by decide) (by decide), hsf.m_eq],
     by dsimp only [t]; wram_simp [hu_fr edgeBase (by decide) (by decide) (by decide), hsf.e_eq],
     by dsimp only [t]; wram_simp [hu_fr demBase (by decide) (by decide) (by decide), hsf.d_eq],
     by dsimp only [t]; wram_simp [hu_fr ellIn (by decide) (by decide) (by decide), hsf.ell_eq],
     by dsimp only [t]; wram_simp [hu_fr fr (by decide) (by decide) (by decide), hsf.fr_eq],
     by dsimp only [t]; wram_simp [hu_fr one (by decide) (by decide) (by decide), hsf.one_eq]⟩,
    by dsimp only [t]; rw [Data.set_mem, hu_mem, hsm],
    by dsimp only [t]; wram_simp, by dsimp only [t]; wram_simp [hu_ptr, hptr]; omega, ?_⟩
  dsimp only [t]; wram_simp [hu_bl, hbl, htake_d]; omega

/-- Full Pass 1 demand loop over `0 .. I.n - 1`. -/
private theorem exec_pass1DemLoop {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P1Fixed I.n I.m e₀ d₀ ℓ f₀ s) (hsm : s.mem = m₀)
    (hi0 : s.regs idx = 0) (hptr0 : s.regs ptr = d₀)
    (hbl0 : s.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
      (I.edges.map MinCostFlow.Edge.bits).sum) :
    ∃ t, ExecWithin w (Code.loop (.lt idx nReg) pass1DemBody) s t
        (4 * (I.demand.map MinCostFlow.intBits).sum + 27 * I.n + 2) ∧
      P1Fixed I.n I.m e₀ d₀ ℓ f₀ t ∧ t.mem = m₀ ∧ t.regs bitLen = I.bitLength := by
  suffices ∀ R, ∀ {s : Data 32}, P1Fixed I.n I.m e₀ d₀ ℓ f₀ s → s.mem = m₀ →
      s.regs idx ≤ I.n → I.n - s.regs idx = R → s.regs ptr = d₀ + s.regs idx →
      s.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
        (I.edges.map MinCostFlow.Edge.bits).sum +
        ((I.demand.take (s.regs idx)).map MinCostFlow.intBits).sum →
      ∃ t, ExecWithin w (Code.loop (.lt idx nReg) pass1DemBody) s t
          (4 * ((I.demand.drop (s.regs idx)).map MinCostFlow.intBits).sum + 27 * R + 2) ∧
        P1Fixed I.n I.m e₀ d₀ ℓ f₀ t ∧ t.mem = m₀ ∧ t.regs bitLen = I.bitLength by
    have := this I.n hsf hsm (by omega) (by omega) (by omega)
      (by rw [hi0, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]; exact hbl0)
    rwa [hi0, List.drop_zero] at this
  intro R
  induction R with
  | zero =>
    intro s hsf hsm hle hR hptr hbl
    have heq : s.regs idx = I.n := by omega
    have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := pass1DemBody)
      (cond := .lt idx nReg) (x := s) (by simp only [Cond.holds_lt, hsf.n_eq]; omega)
    refine ⟨s, hexit.mono (by omega), hsf, hsm, ?_⟩
    have htake_all : I.demand.take (s.regs idx) = I.demand := by
      rw [heq, ← hinst.demand_len, List.take_length]
    rw [htake_all] at hbl
    unfold MinCostFlow.Instance.bitLength; exact hbl
  | succ R ih =>
    intro s hsf hsm hle hR hptr hbl
    have hlt : s.regs idx < I.demand.length := by rw [hinst.demand_len]; omega
    have hcond : (Cond.lt idx nReg).Holds s := by
      simp only [Cond.holds_lt, hsf.n_eq]; rw [← hinst.demand_len]; exact hlt
    have hdrop : ((I.demand.drop (s.regs idx)).map MinCostFlow.intBits).sum =
        MinCostFlow.intBits (I.demand[s.regs idx]'hlt) +
        ((I.demand.drop (s.regs idx + 1)).map MinCostFlow.intBits).sum := by
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
    obtain ⟨u, hu_exec, huf, hum, hui, hup, hubl⟩ :=
      pass1DemBody_step hℓ hf_pow hf_pow' hf_fr hinst hbelow hsf hsm hlt hptr hbl
    obtain ⟨t, ht_exec, htf, htm, htbl⟩ :=
      ih huf hum (by omega) (by omega) (by omega) (by rw [hui]; exact hubl)
    exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono (by rw [hui, hdrop]; omega),
      htf, htm, htbl⟩

/-- First six instructions of `pass1`: count `intBits I.n + intBits I.m` into `bitLen`. -/
private theorem exec_pass1_header_nm {w : ℕ} {I : MinCostFlow.Instance} {x : Data 32}
    (hf_pow' : Fits w (2 ^ I.limbWidth)) (hn : x.regs nReg = I.n) (hm : x.regs mReg = I.m)
    (hinst : HoldsInstance x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) I) :
    ∃ s4, ExecWithin w (ram[one ← #1; bitLen ← #0; logArg ← nReg; ⟪addWordBits⟫;
        logArg ← mReg; ⟪addWordBits⟫] : Code .standard 32) x s4
        (4 * Nat.log 2 I.n + 4 * Nat.log 2 I.m + 20) ∧
      (∀ r : Fin 32, r.1 < 12 → r ≠ bitLen → s4.regs r = (x.set one 1).regs r) ∧
      s4.mem = x.mem ∧ s4.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m := by
  have h2 : Fits w 2 := fits_two_of_limbWidth hf_pow'
  have hfit_bl : Fits w I.bitLength := hf_pow'.of_le (bitLength_lt_two_pow_limbWidth I).le
  have hf_n : Fits w I.n := hfit_bl.of_le (by
    have := two_mul_demand_le_demBits I; rw [hinst.demand_len] at this
    unfold MinCostFlow.Instance.bitLength; omega)
  have hf_m : Fits w I.m := hfit_bl.of_le (by
    have := ten_mul_m_le_edgeBits I; unfold MinCostFlow.Instance.bitLength; omega)
  let s1 := ((x.set one 1).set bitLen 0).set logArg I.n
  have h1 : ExecWithin w (ram[ one ← #1; bitLen ← #0; logArg ← nReg ] : Code .standard 32)
      x s1 3 :=
    (exec_const32 one 1 x (h2.of_le (by omega))).seq
      ((exec_const32 bitLen 0 _ (fits_zero w)).seq
        (exec_copy32 logArg nReg _ (v := I.n) (by
          rw [set_regs_of_ne _ (by decide), set_regs_of_ne _ (by decide), hn])))
  obtain ⟨s2, hs2_exec, hs2_mem, hs2_bl, hs2_fr⟩ :=
    exec_addWordBits (w := w) (v := I.n) (s := s1)
      (by dsimp only [s1]; wram_simp) (by dsimp only [s1]; wram_simp) h2 hf_n
      (hfit_bl.of_le (by dsimp only [s1]; wram_simp; unfold MinCostFlow.Instance.bitLength; omega))
  let s3 := s2.set logArg I.m
  have h3 := exec_copy32 (w := w) logArg mReg s2 (v := I.m) (by
    rw [hs2_fr mReg (by decide) (by decide)]; dsimp only [s1]; wram_simp [hm])
  obtain ⟨s4, hs4_exec, hs4_mem, hs4_bl, hs4_fr⟩ :=
    exec_addWordBits (w := w) (v := I.m) (s := s3)
      (by dsimp only [s3]; rw [set_regs_of_ne _ (by decide), hs2_fr one (by decide) (by decide)]
          dsimp only [s1]; wram_simp)
      (by dsimp only [s3]; wram_simp) h2 hf_m
      (hfit_bl.of_le (by
        dsimp only [s3]; wram_simp [hs2_bl]; dsimp only [s1]; wram_simp
        unfold MinCostFlow.Instance.bitLength; omega))
  refine ⟨s4, ?_, fun r hr hne => by
      rw [hs4_fr r hr hne]; dsimp only [s3]
      rw [set_regs_of_ne _ (logBank_ne_of_lt hr _).symm, hs2_fr r hr hne]; dsimp only [s1]
      rw [set_regs_of_ne _ (logBank_ne_of_lt hr _).symm, set_regs_of_ne _ hne],
    by rw [hs4_mem]; dsimp only [s3]; rw [Data.set_mem, hs2_mem]; rfl,
    by rw [hs4_bl]; dsimp only [s3]; wram_simp [hs2_bl]; dsimp only [s1]; wram_simp⟩
  obtain ⟨_, _, he1⟩ := h1; obtain ⟨_, _, he2⟩ := hs2_exec
  obtain ⟨_, _, he3⟩ := h3; obtain ⟨_, _, he4⟩ := hs4_exec
  cases he1 with | seq ha hb => cases hb with | seq hb hc =>
  exact ⟨_, by omega, ha.seq (hb.seq (hc.seq (he2.seq (he3.seq he4))))⟩

/-- Preamble of `pass1`: count `intBits n + intBits m` and initialize `ptr ← edgeBase; idx ← 0`. -/
private theorem exec_pass1_header {w : ℕ} {I : MinCostFlow.Instance} {x : Data 32}
    (hf_pow' : Fits w (2 ^ I.limbWidth)) (hn : x.regs nReg = I.n) (hm : x.regs mReg = I.m)
    (hinst : HoldsInstance x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) I) :
    ∃ s5, ExecWithin w (ram[
        one ← #1; bitLen ← #0; logArg ← nReg; ⟪addWordBits⟫; logArg ← mReg; ⟪addWordBits⟫;
        ptr ← edgeBase; idx ← #0 ] : Code .standard 32) x s5
        (4 * Nat.log 2 I.n + 4 * Nat.log 2 I.m + 22) ∧
      P1Fixed I.n I.m (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr) s5 ∧
      s5.mem = x.mem ∧ s5.regs idx = 0 ∧ s5.regs ptr = x.regs edgeBase ∧
      s5.regs bitLen = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m := by
  obtain ⟨s4, hs4_exec, hs4_lt, hs4_mem', hs4_bl'⟩ := exec_pass1_header_nm hf_pow' hn hm hinst
  let s5 := (s4.set ptr (x.regs edgeBase)).set idx 0
  have h5 : ExecWithin w (ram[ ptr ← edgeBase; idx ← #0 ] : Code .standard 32) s4 s5 2 :=
    (exec_copy32 ptr edgeBase s4
      (by rw [hs4_lt edgeBase (by decide) (by decide)]; wram_simp)).seq
      (exec_const32 idx 0 _ (fits_zero w))
  have hcomb : ExecWithin w (ram[
      one ← #1; bitLen ← #0; logArg ← nReg; ⟪addWordBits⟫; logArg ← mReg; ⟪addWordBits⟫;
      ptr ← edgeBase; idx ← #0 ] : Code .standard 32) x s5
      (4 * Nat.log 2 I.n + 4 * Nat.log 2 I.m + 22) := by
    obtain ⟨_, _, he4⟩ := hs4_exec; obtain ⟨_, _, he5⟩ := h5
    cases he4 with | seq ha hb => cases hb with | seq hb hc => cases hc with | seq hc hd =>
    cases hd with | seq hd hf => cases hf with | seq hf hg =>
    exact ⟨_, by omega, ha.seq (hb.seq (hc.seq (hd.seq (hf.seq (hg.seq he5)))))⟩
  exact ⟨s5, hcomb,
    ⟨by dsimp only [s5]; wram_simp [hs4_lt nReg (by decide) (by decide), hn],
     by dsimp only [s5]; wram_simp [hs4_lt mReg (by decide) (by decide), hm],
     by dsimp only [s5]; wram_simp [hs4_lt edgeBase (by decide) (by decide)],
     by dsimp only [s5]; wram_simp [hs4_lt demBase (by decide) (by decide)],
     by dsimp only [s5]; wram_simp [hs4_lt ellIn (by decide) (by decide)],
     by dsimp only [s5]; wram_simp [hs4_lt fr (by decide) (by decide)],
     by dsimp only [s5]; wram_simp [hs4_lt one (by decide) (by decide)]⟩,
    by dsimp only [s5]; exact hs4_mem', by dsimp only [s5]; wram_simp,
    by dsimp only [s5]; wram_simp, by dsimp only [s5]; wram_simp [hs4_bl']⟩

/-- Epilogue of `pass1`: compute `limbW ← Nat.log 2 bitLen + 1`. -/
private theorem exec_pass1_finish {w : ℕ} {I : MinCostFlow.Instance} {x s8 : Data 32}
    (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hs8_f : P1Fixed I.n I.m (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr) s8)
    (hs8_mem : s8.mem = x.mem) (hs8_bl : s8.regs bitLen = I.bitLength) :
    ∃ y, ExecWithin w (ram[
        logArg ← bitLen; ⟪NatLog.program.rename logBank⟫; limbW ← logRes + one
      ] : Code .standard 32) s8 y (4 * Nat.log 2 I.bitLength + 7) ∧ Pass1Spec x y I := by
  have h2 : Fits w 2 := fits_two_of_limbWidth hf_pow'
  have hfit_bl : Fits w I.bitLength := hf_pow'.of_le (bitLength_lt_two_pow_limbWidth I).le
  have hf_lw : Fits w I.limbWidth := hfit_bl.of_le (limbWidth_le_bitLength I)
  let s9 := s8.set logArg I.bitLength
  have h9 := exec_copy32 (w := w) logArg bitLen s8 hs8_bl
  have hca9 : (s9.comap logBank).regs NatLog.arg = I.bitLength := by
    dsimp only [s9, Data.comap, Function.comp_apply]; wram_simp
  obtain ⟨s10, hs10_exec, hs10_post, hs10_fr⟩ := ExecWithin.rename_post logBank_injective
    (NatLog.exec (w := w) (s9.comap logBank) h2 (hca9 ▸ hfit_bl) (hca9 ▸ hf_lw))
  obtain ⟨hs10_res, hs10_mem, _, _⟩ := hs10_post
  have hs10_res' : s10.regs logRes = Nat.log 2 I.bitLength := by
    dsimp only [Data.comap, Function.comp_apply] at hs10_res
    rw [show s9.regs logArg = I.bitLength by dsimp only [s9]; wram_simp] at hs10_res
    exact hs10_res
  have hs10_lt : ∀ r : Fin 32, r.1 < 12 → s10.regs r = s8.regs r := fun r hr => by
    rw [hs10_fr r (logBank_ne_of_lt hr)]; dsimp only [s9]
    exact set_regs_of_ne _ (logBank_ne_of_lt hr _).symm _
  let y := s10.set limbW I.limbWidth
  have h11 : ExecWithin w (Code.op (.bin .add limbW logRes one) : Code .standard 32) s10 y 1 := by
    simpa only [y, MinCostFlow.Instance.limbWidth] using
      exec_add32 limbW logRes one s10 hs10_res'
        (by rw [hs10_lt one (by decide), hs8_f.one_eq]) hf_lw
  exact ⟨y, (h9.seq (hs10_exec.seq h11)).mono (by rw [hca9]; omega),
    ⟨by dsimp only [y]; rw [Data.set_mem]; exact hs10_mem.trans hs8_mem,
     by dsimp only [y]; wram_simp [hs10_lt nReg (by decide), hs8_f.n_eq],
     by dsimp only [y]; wram_simp [hs10_lt mReg (by decide), hs8_f.m_eq],
     by dsimp only [y]; wram_simp [hs10_lt edgeBase (by decide), hs8_f.e_eq],
     by dsimp only [y]; wram_simp [hs10_lt demBase (by decide), hs8_f.d_eq],
     by dsimp only [y]; wram_simp [hs10_lt ellIn (by decide), hs8_f.ell_eq],
     by dsimp only [y]; wram_simp [hs10_lt fr (by decide), hs8_f.fr_eq],
     by dsimp only [y]; wram_simp [hs10_lt one (by decide), hs8_f.one_eq],
     by dsimp only [y]; wram_simp [hs10_lt bitLen (by decide), hs8_bl],
     by dsimp only [y]; wram_simp⟩⟩

/-- Execution of `pass1`: computes `I.bitLength` and `I.limbWidth` without modifying memory. -/
theorem exec_pass1 {w : ℕ} {I : MinCostFlow.Instance} (x : Data 32)
    (hℓ : 1 ≤ x.regs ellIn) (hf_pow : Fits w (2 ^ x.regs ellIn))
    (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_ends : ∀ e ∈ I.edges, Fits w e.tail ∧ Fits w e.head)
    (hf_fr : Fits w (x.regs fr + 1 + I.encode.length))
    (hn : x.regs nReg = I.n) (hm : x.regs mReg = I.m)
    (hinst : HoldsInstance x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) I)
    (hbelow : InstanceBelow x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr) I) :
    ∃ y, ExecWithin w pass1 x y (8 * I.bitLength + 95 * I.m + 27 * I.n + 35) ∧
      Pass1Spec x y I := by
  obtain ⟨s5, hs5_exec, hs5_f, hs5_mem, hs5_idx, hs5_ptr, hs5_bl⟩ :=
    exec_pass1_header hf_pow' hn hm hinst
  obtain ⟨s6, hs6_exec, hs6_f, hs6_mem, hs6_bl⟩ :=
    exec_pass1EdgeLoop hℓ hf_pow hf_pow' hf_ends hf_fr hinst hbelow hs5_f hs5_mem hs5_idx hs5_ptr
      hs5_bl
  let s7 := (s6.set ptr (x.regs demBase)).set idx 0
  have h7 : ExecWithin w (ram[ ptr ← demBase; idx ← #0 ] : Code .standard 32) s6 s7 2 :=
    (exec_copy32 ptr demBase s6 hs6_f.d_eq).seq (exec_const32 idx 0 _ (fits_zero w))
  have hs7_f : P1Fixed I.n I.m (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr) s7 :=
    hs6_f.of_regs_lt (fun r _ _ h2 h3 => by
      dsimp only [s7]; rw [set_regs_of_ne _ h3, set_regs_of_ne _ h2])
  obtain ⟨s8, hs8_exec, hs8_f, hs8_mem, hs8_bl⟩ :=
    exec_pass1DemLoop hℓ hf_pow hf_pow' hf_fr hinst hbelow hs7_f
      (by dsimp only [s7]; exact hs6_mem) (by dsimp only [s7]; wram_simp)
      (by dsimp only [s7]; wram_simp) (by dsimp only [s7]; wram_simp [hs6_bl])
  obtain ⟨y, hy_exec, hy_spec⟩ := exec_pass1_finish hf_pow' hs8_f hs8_mem hs8_bl
  have hlog_bl : Nat.log 2 I.bitLength ≤ I.bitLength := Nat.log_le_self 2 _
  have hlog_n : Nat.log 2 I.n ≤ MinCostFlow.intBits I.n := by
    unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega
  have hlog_m : Nat.log 2 I.m ≤ MinCostFlow.intBits I.m := by
    unfold MinCostFlow.intBits; simp only [Int.natAbs_natCast]; omega
  have hbl_def : I.bitLength = MinCostFlow.intBits I.n + MinCostFlow.intBits I.m +
      (I.edges.map MinCostFlow.Edge.bits).sum + (I.demand.map MinCostFlow.intBits).sum := rfl
  have hcomb : ExecWithin w pass1 x y (8 * I.bitLength + 95 * I.m + 27 * I.n + 35) := by
    obtain ⟨_, _, he5⟩ := hs5_exec; obtain ⟨_, _, he6⟩ := hs6_exec
    obtain ⟨_, _, he7⟩ := h7; obtain ⟨_, _, he8⟩ := hs8_exec; obtain ⟨_, _, he9⟩ := hy_exec
    cases he5 with | seq h1 h2 => cases h2 with | seq h2 h3 => cases h3 with | seq h3 h4 =>
    cases h4 with | seq h4 h5 => cases h5 with | seq h5 h6 => cases h6 with | seq h6 h7' =>
    cases h7' with | seq h7' h8' => cases he7 with | seq hf hg =>
    exact ⟨_, by omega, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7'.seq (h8'.seq
      (he6.seq (hf.seq (hg.seq (he8.seq he9)))))))))))⟩
  exact ⟨y, hcomb, hy_spec⟩

end EncodeInstance

end Papers.arxiv_2608_30945.RAM.Lib
