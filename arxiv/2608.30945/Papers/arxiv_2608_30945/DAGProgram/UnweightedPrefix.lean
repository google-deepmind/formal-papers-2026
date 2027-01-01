/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.Layout

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Unweighted-to-unit-weighted input prefix (`insertUnitWeightsCode`)

This file implements and verifies the structured word-RAM prefix `insertUnitWeightsCode`, which
transforms the initial memory `Data.init I.words` of an unweighted instance `I : Instance` into
the exact initial memory `Data.init I.toUnitWeighted.words` of the unit-weighted instance in
`12 * I.n + 7 * I.m + 19` instructions:

1. `insertUnitWeightsSetup`: reads `n`, `k`, and `L_u = mem[0]`, computes the weight-insertion
   point `wtStart = 3 + 2 * k` and tail length `n + m`, updates `mem[0] ← L_u + n`, and initializes
   source/destination pointers `rJ = L_u` and `rJEnd = L_u + n`.
2. `shiftTailLoop`: shifts the `n + m` cells of degrees and flat out-neighbour lists up by `n`
   positions from top to bottom so no unread cell is overwritten.
3. `fillUnitWeightsCode`: writes `1` into the `n` cells `[3 + 2 * k .. 3 + 2 * k + n - 1]`.

We also prove `fitsEnvelope_toUnitWeighted_of_logWidth`: word width `w ≥ logWidth 4 I.words.length`
already satisfies `FitsEnvelope I.toUnitWeighted w` for the longer unit-weighted input.
-/

public section

namespace Papers.arxiv_2608_30945

/-- Equip an unweighted instance `I` with unit vertex weights `w_v = 1` for all `v`, as in the
proof of Corollary 6.1 (Section 6). -/
@[expose] def Instance.toUnitWeighted (I : Instance) : WeightedInstance where
  adj := I.adj
  terminals := I.terminals
  capacities := I.capacities
  weights := List.replicate I.n 1

namespace DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Unweighted word-list length and word-size envelope -/

/-- For a valid `Instance`, `I.words.length = 2 + 2 * k + n + m`. -/
theorem unweighted_words_length_eq {I : Instance} (h : I.IsValid) :
    I.words.length = 2 + 2 * I.terminals.length + I.n + I.m := by
  simp only [Instance.words, Instance.m, Instance.n, List.length_cons, List.length_append,
    List.length_map, List.length_flatten, h.capacities_length]
  omega

/-- At word width `w ≥ logWidth 4 I.words.length`, `FitsEnvelope I.toUnitWeighted w` holds for any
valid unweighted instance `I`. -/
theorem fitsEnvelope_toUnitWeighted_of_logWidth {I : Instance} {w : ℕ}
    (h : I.IsValid) (hw : logWidth 4 I.words.length ≤ w) :
    FitsEnvelope I.toUnitWeighted w := by
  have hlen : I.words.length = 2 + 2 * I.terminals.length + I.n + I.m :=
    unweighted_words_length_eq h
  set N := I.words.length
  have hN2 : 2 ≤ N := by omega
  have hk : I.terminals.length ≤ N := by omega
  have hn : I.n ≤ N := by omega
  have hm : I.m ≤ N := by omega
  have hkn : I.terminals.length * I.n ≤ N * N := Nat.mul_le_mul hk hn
  have htop : topAddr I.toUnitWeighted.n I.toUnitWeighted.terminals.length
      I.toUnitWeighted.m + 10 < (N + 1) ^ 4 := by
    rw [show I.toUnitWeighted.n = I.n from rfl,
      show I.toUnitWeighted.terminals.length = I.terminals.length from rfl,
      show I.toUnitWeighted.m = I.m from rfl, topAddr_eq]
    have hsq : 9 * (N + 1) ^ 2 ≤ (N + 1) ^ 4 := by
      have h3 : 9 ≤ (N + 1) ^ 2 := by nlinarith
      calc 9 * (N + 1) ^ 2 ≤ (N + 1) ^ 2 * (N + 1) ^ 2 := Nat.mul_le_mul_right _ h3
        _ = (N + 1) ^ 4 := by ring
    nlinarith
  exact (fits_of_lt_pow htop).trans_le (Nat.pow_le_pow_right Nat.two_pos hw)

/-! ### Pointwise comparison of `Data.init I.words` and `Data.init I.toUnitWeighted.words` -/

private theorem init_words_split (I : Instance) :
    I.words = (I.n :: I.terminals.length :: (I.terminals ++ I.capacities)) ++
      (I.adj.map List.length ++ I.adj.flatten) := by
  simp only [Instance.words, List.cons_append, List.append_assoc]

private theorem init_toUnitWeighted_words_split (I : Instance) :
    I.toUnitWeighted.words =
      (I.n :: I.terminals.length :: (I.terminals ++ I.capacities)) ++
      List.replicate I.n 1 ++
      (I.adj.map List.length ++ I.adj.flatten) := by
  simp only [WeightedInstance.words, Instance.toUnitWeighted, List.cons_append, List.append_assoc]

private theorem mem_toUnitWeighted_eq_of_lt {I : Instance} (h : I.IsValid) {a : ℕ}
    (h1 : 1 ≤ a) (h2 : a < 3 + 2 * I.terminals.length) :
    (Data.init I.toUnitWeighted.words : Data 40).mem a =
      (Data.init I.words : Data 40).mem a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Data.init_mem_succ, Data.init_mem_succ, init_toUnitWeighted_words_split, init_words_split]
  set pref := I.n :: I.terminals.length :: (I.terminals ++ I.capacities)
  have hplen : pref.length = 2 + 2 * I.terminals.length := by
    simp only [pref, List.length_cons, List.length_append, h.capacities_length]; omega
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

private theorem mem_toUnitWeighted_eq_one {I : Instance} (h : I.IsValid) {a : ℕ}
    (h1 : 3 + 2 * I.terminals.length ≤ a) (h2 : a < 3 + 2 * I.terminals.length + I.n) :
    (Data.init I.toUnitWeighted.words : Data 40).mem a = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Data.init_mem_succ, init_toUnitWeighted_words_split]
  set pref := I.n :: I.terminals.length :: (I.terminals ++ I.capacities)
  have hplen : pref.length = 2 + 2 * I.terminals.length := by
    simp only [pref, List.length_cons, List.length_append, h.capacities_length]; omega
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by rw [List.length_replicate]; omega),
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
    List.getElem_replicate, Option.getD_some]

private theorem mem_toUnitWeighted_eq_shift {I : Instance} (h : I.IsValid) {a : ℕ}
    (h1 : 3 + 2 * I.terminals.length + I.n ≤ a)
    (h2 : a < 3 + 2 * I.terminals.length + 2 * I.n + I.m) :
    (Data.init I.toUnitWeighted.words : Data 40).mem a =
      (Data.init I.words : Data 40).mem (a - I.n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hsub : j + 1 - I.n = (j - I.n) + 1 := by omega
  rw [hsub, Data.init_mem_succ, Data.init_mem_succ, init_toUnitWeighted_words_split,
    init_words_split]
  set pref := I.n :: I.terminals.length :: (I.terminals ++ I.capacities)
  have hplen : pref.length = 2 + 2 * I.terminals.length := by
    simp only [pref, List.length_cons, List.length_append, h.capacities_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hlhs : ((pref ++ List.replicate I.n 1) ++ (I.adj.map List.length ++ I.adj.flatten))[j]? =
      (I.adj.map List.length ++ I.adj.flatten)[j - (pref.length + I.n)]? := by
    rw [List.getElem?_append_right (by rw [List.length_append, List.length_replicate]; omega),
      List.length_append, List.length_replicate]
  have hrhs : (pref ++ (I.adj.map List.length ++ I.adj.flatten))[j - I.n]? =
      (I.adj.map List.length ++ I.adj.flatten)[j - I.n - pref.length]? :=
    List.getElem?_append_right (by omega)
  rw [hlhs, hrhs]
  congr 2; omega

private theorem mem_toUnitWeighted_eq_zero {I : Instance} (h : I.IsValid) {a : ℕ}
    (h1 : 3 + 2 * I.terminals.length + 2 * I.n + I.m ≤ a) :
    (Data.init I.toUnitWeighted.words : Data 40).mem a = 0 ∧
      (Data.init I.words : Data 40).mem a = 0 := by
  have hlu := unweighted_words_length_eq h
  have hlw : I.toUnitWeighted.words.length = 2 + 2 * I.terminals.length + 2 * I.n + I.m :=
    words_length_eq ⟨h, List.length_replicate⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Data.init_mem_succ, Data.init_mem_succ,
    List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  exact ⟨rfl, rfl⟩

/-! ### Word-RAM prefix program -/

/-- Straight-line setup for `insertUnitWeightsCode`: loads `n`, `k`, `L_u`, writes
`mem[0] ← L_u + n`, and initializes `rWtB = 3 + 2*k`, `rRem = n + m`, `rJ = L_u`,
`rJEnd = L_u + n`. -/
@[expose] def insertUnitWeightsSetup : Code .standard 40 :=
  ram[
    cZero ← #0;
    cOne ← #1;
    rN ← *cOne;
    rPos ← #2;
    rK ← *rPos;
    rVal1 ← *cZero;
    rWtB ← #3;
    rWtB ← rWtB + rK;
    rWtB ← rWtB + rK;
    rVal2 ← rVal1 + rN;
    *cZero ← rVal2;
    rJ ← rVal1;
    rJEnd ← rVal2;
    rVal2 ← rWtB - cOne;
    rRem ← rVal1 - rVal2
  ]

/-- Top-down copy shifting `[3 + 2*k .. L_u]` up by `n` cells into `[3 + 2*k + n .. L_u + n]`. -/
@[expose] def shiftTailLoop : Code .standard 40 :=
  ram[
    while cZero < rRem do [
      rKey1 ← *rJ;
      *rJEnd ← rKey1;
      rJ ← rJ - cOne;
      rJEnd ← rJEnd - cOne;
      rRem ← rRem - cOne
    ]
  ]

/-- Fill `[3 + 2*k .. 3 + 2*k + n - 1]` with `1`s. -/
@[expose] def fillUnitWeightsLoop : Code .standard 40 :=
  ram[
    while rPos < rN do [
      rVal1 ← rWtB + rPos;
      *rVal1 ← cOne;
      rPos ← rPos + cOne
    ]
  ]

/-- Wrapper setting `rPos ← 0` and running `fillUnitWeightsLoop`. -/
@[expose] def fillUnitWeightsCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    ⟪fillUnitWeightsLoop⟫
  ]

/-- Complete structured prefix turning `Data.init I.words` into `Data.init I.toUnitWeighted.words`
in `12 * n + 7 * m + 20` instructions. -/
@[expose] def insertUnitWeightsCode : Code .standard 40 :=
  insertUnitWeightsSetup.seq (shiftTailLoop.seq fillUnitWeightsCode)

/-- `insertUnitWeightsCode` is `rand`-free. -/
theorem isRandFree_insertUnitWeightsCode : insertUnitWeightsCode.IsRandFree := by decide +kernel

/-! ### Correctness proofs for the three prefix stages -/

private theorem insertUnitWeightsSetup_spec {I : Instance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I.toUnitWeighted w) :
    let Lu := 2 + 2 * I.terminals.length + I.n + I.m
    ∃ y, ExecWithin w insertUnitWeightsSetup (Data.init I.words) y 15 ∧
      y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs rN = I.n ∧
      y.regs rWtB = 3 + 2 * I.terminals.length ∧
      y.regs rJ = Lu ∧ y.regs rJEnd = Lu + I.n ∧ y.regs rRem = I.n + I.m ∧
      y.mem 0 = Lu + I.n ∧
      ∀ a, 1 ≤ a → y.mem a = (Data.init I.words : Data 40).mem a := by
  intro Lu
  have hlu : I.words.length = Lu := unweighted_words_length_eq hvalid
  have hm0 : (Data.init I.words : Data 40).mem 0 = Lu := (Data.init_mem_zero I.words).trans hlu
  have hm1 : (Data.init I.words : Data 40).mem 1 = I.n := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Data.init_mem_succ]; rfl
  have hm2 : (Data.init I.words : Data 40).mem 2 = I.terminals.length := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Data.init_mem_succ]; rfl
  have htop : topAddr I.toUnitWeighted.n I.toUnitWeighted.terminals.length I.toUnitWeighted.m =
      6 + 5 * I.terminals.length + 11 * I.n + 2 * I.m + 2 * (I.terminals.length * I.n) :=
    topAddr_eq I.n I.terminals.length I.m
  have hf : ∀ v, v ≤ topAddr I.toUnitWeighted.n I.toUnitWeighted.terminals.length
      I.toUnitWeighted.m → Fits w v := fun v hv => hfit.of_le (by omega)
  have hf0 : Fits w 0 := hf 0 (by omega)
  have hf1 : Fits w 1 := hf 1 (by omega)
  have hf2 : Fits w 2 := hf 2 (by omega)
  have hf3 : Fits w 3 := hf 3 (by omega)
  have hf_k3 : Fits w (3 + I.terminals.length) := hf _ (by omega)
  have hf_2k3 : Fits w (3 + I.terminals.length + I.terminals.length) := hf _ (by omega)
  have hf_lw : Fits w (Lu + I.n) := hf _ (by simp only [Lu]; omega)
  have hf_2k2 : Fits w (3 + I.terminals.length + I.terminals.length - 1) := hf _ (by omega)
  have hf_rem : Fits w (Lu - (3 + I.terminals.length + I.terminals.length - 1)) :=
    hf _ (by simp only [Lu]; omega)
  apply WP.exists_execWithin
  unfold insertUnitWeightsSetup
  wram_exec [hm0, hm1, hm2]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega,
    by wram_simp, by wram_simp, by wram_simp; simp only [Lu]; omega,
    by simp only [Data.set_mem, Data.write_mem, Function.update_self],
    fun a ha => by
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]⟩

/-- One copy step of `shiftTailLoop` preserves the low, shifted, and high memory regions. -/
private theorem shiftTail_step_inv {I : Instance} {rem : ℕ} {mem mem' : ℕ → ℕ}
    (hlow : ∀ a, 1 ≤ a → a ≤ 2 + 2 * I.terminals.length + (rem + 1) →
      mem a = (Data.init I.words : Data 40).mem a)
    (hdone : ∀ a, 3 + 2 * I.terminals.length + I.n + (rem + 1) ≤ a →
      a < 3 + 2 * I.terminals.length + 2 * I.n + I.m →
      mem a = (Data.init I.words : Data 40).mem (a - I.n))
    (hhigh : ∀ a, 3 + 2 * I.terminals.length + 2 * I.n + I.m ≤ a → mem a = 0)
    (hrem_le : rem + 1 ≤ I.n + I.m)
    (hmem : mem' = Function.update mem (2 + 2 * I.terminals.length + I.n + (rem + 1))
      (mem (2 + 2 * I.terminals.length + (rem + 1)))) :
    (∀ a, 1 ≤ a → a ≤ 2 + 2 * I.terminals.length + rem →
      mem' a = (Data.init I.words : Data 40).mem a) ∧
    (∀ a, 3 + 2 * I.terminals.length + I.n + rem ≤ a →
      a < 3 + 2 * I.terminals.length + 2 * I.n + I.m →
      mem' a = (Data.init I.words : Data 40).mem (a - I.n)) ∧
    (∀ a, 3 + 2 * I.terminals.length + 2 * I.n + I.m ≤ a → mem' a = 0) := by
  set src := 2 + 2 * I.terminals.length + (rem + 1)
  set dst := 2 + 2 * I.terminals.length + I.n + (rem + 1)
  refine ⟨fun a ha1 ha2 => ?_, fun a ha1 ha2 => ?_, fun a ha => ?_⟩
  · rw [hmem, Function.update_of_ne (by simp only [dst]; omega)]
    exact hlow a ha1 (by omega)
  · rw [hmem]
    by_cases had : a = dst
    · subst had
      rw [Function.update_self, hlow src (by simp only [src]; omega) (by simp only [src]; omega)]
      congr 1; simp only [src, dst]; omega
    · rw [Function.update_of_ne had]
      exact hdone a (by simp only [dst] at had; omega) ha2
  · rw [hmem, Function.update_of_ne (by simp only [dst]; omega)]
    exact hhigh a ha

private theorem shiftTailLoop_spec {I : Instance} {w : ℕ}
    (hfit : FitsEnvelope I.toUnitWeighted w)
    (rem : ℕ) (x : Data 40) (hrem_le : rem ≤ I.n + I.m)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (hN : x.regs rN = I.n)
    (hWtB : x.regs rWtB = 3 + 2 * I.terminals.length)
    (hJ : x.regs rJ = 2 + 2 * I.terminals.length + rem)
    (hJE : x.regs rJEnd = 2 + 2 * I.terminals.length + I.n + rem)
    (hRem : x.regs rRem = rem)
    (hm0 : x.mem 0 = 2 + 2 * I.terminals.length + 2 * I.n + I.m)
    (hlow : ∀ a, 1 ≤ a → a ≤ 2 + 2 * I.terminals.length + rem →
      x.mem a = (Data.init I.words : Data 40).mem a)
    (hdone : ∀ a, 3 + 2 * I.terminals.length + I.n + rem ≤ a →
      a < 3 + 2 * I.terminals.length + 2 * I.n + I.m →
      x.mem a = (Data.init I.words : Data 40).mem (a - I.n))
    (hhigh : ∀ a, 3 + 2 * I.terminals.length + 2 * I.n + I.m ≤ a → x.mem a = 0) :
    ∃ y, ExecWithin w shiftTailLoop x y (7 * rem + 2) ∧
      y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs rN = I.n ∧
      y.regs rWtB = 3 + 2 * I.terminals.length ∧
      y.mem 0 = 2 + 2 * I.terminals.length + 2 * I.n + I.m ∧
      (∀ a, 1 ≤ a → a < 3 + 2 * I.terminals.length →
        y.mem a = (Data.init I.words : Data 40).mem a) ∧
      (∀ a, 3 + 2 * I.terminals.length + I.n ≤ a →
        a < 3 + 2 * I.terminals.length + 2 * I.n + I.m →
        y.mem a = (Data.init I.words : Data 40).mem (a - I.n)) ∧
      (∀ a, 3 + 2 * I.terminals.length + 2 * I.n + I.m ≤ a → y.mem a = 0) := by
  induction rem generalizing x with
  | zero =>
    apply WP.exists_execWithin; unfold shiftTailLoop
    apply WP.loop_exit (by simp only [Cond.Holds]; rw [h0, hRem]; omega)
    exact ⟨by omega, h0, h1, hN, hWtB, hm0,
      fun a ha1 ha2 => hlow a ha1 (by omega), fun a ha1 ha2 => hdone a (by omega) ha2, hhigh⟩
  | succ rem ih =>
    have htop : topAddr I.toUnitWeighted.n I.toUnitWeighted.terminals.length I.toUnitWeighted.m =
        6 + 5 * I.terminals.length + 11 * I.n + 2 * I.m + 2 * (I.terminals.length * I.n) :=
      topAddr_eq I.n I.terminals.length I.m
    have hfJ : Fits w (2 + 2 * I.terminals.length + (rem + 1) - 1) := hfit.of_le (by omega)
    have hfJE : Fits w (2 + 2 * I.terminals.length + I.n + (rem + 1) - 1) := hfit.of_le (by omega)
    have hfR : Fits w (rem + 1 - 1) := hfit.of_le (by omega)
    apply WP.exists_execWithin; unfold shiftTailLoop
    apply WP.loop_iter (by simp only [Cond.Holds]; rw [h0, hRem]; omega)
    wram_exec [h1, hJ, hJE, hRem]
    apply WP.name; intro s₁ hs₁
    have hs₁_mem : s₁.mem = Function.update x.mem (2 + 2 * I.terminals.length + I.n + (rem + 1))
        (x.mem (2 + 2 * I.terminals.length + (rem + 1))) := by
      subst hs₁; simp only [Data.set_mem, Data.write_mem]
    obtain ⟨hlow1, hdone1, hhigh1⟩ := shiftTail_step_inv hlow hdone hhigh hrem_le hs₁_mem
    obtain ⟨y, hy_ex, hy0, hy1, hyN, hyWt, hym0, hylow, hydone, hyhigh⟩ :=
      ih s₁ (by omega) (by subst hs₁; wram_simp [h0]) (by subst hs₁; wram_simp [h1])
        (by subst hs₁; wram_simp [hN]) (by subst hs₁; wram_simp [hWtB])
        (by subst hs₁; wram_simp; omega) (by subst hs₁; wram_simp; omega)
        (by rw [hs₁, Data.set_regs_self])
        (by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hm0) hlow1 hdone1 hhigh1
    apply WP.of_execWithin hy_ex
    exact ⟨by omega, hy0, hy1, hyN, hyWt, hym0, hylow, hydone, hyhigh⟩

private theorem fillUnitWeightsLoop_spec {I : Instance} {w : ℕ}
    (hfit : FitsEnvelope I.toUnitWeighted w)
    (cnt idx : ℕ) (x : Data 40) (hcnt : I.n - idx ≤ cnt) (hidx : idx ≤ I.n)
    (h1 : x.regs cOne = 1) (hN : x.regs rN = I.n)
    (hWtB : x.regs rWtB = 3 + 2 * I.terminals.length)
    (hPos : x.regs rPos = idx)
    (hfilled : ∀ j, j < idx → x.mem (3 + 2 * I.terminals.length + j) = 1) :
    ∃ y, ExecWithin w fillUnitWeightsLoop x y (5 * (I.n - idx) + 2) ∧
      (∀ j, j < I.n → y.mem (3 + 2 * I.terminals.length + j) = 1) ∧
      (∀ a, ¬(3 + 2 * I.terminals.length ≤ a ∧ a < 3 + 2 * I.terminals.length + I.n) →
        y.mem a = x.mem a) := by
  induction cnt generalizing idx x with
  | zero =>
    have heq : idx = I.n := by omega
    subst heq
    apply WP.exists_execWithin; unfold fillUnitWeightsLoop
    apply WP.loop_exit (by simp only [Cond.Holds]; rw [hPos, hN]; omega)
    exact ⟨by omega, hfilled, fun _ _ => rfl⟩
  | succ cnt ih =>
    by_cases hdone : idx = I.n
    · subst hdone
      apply WP.exists_execWithin; unfold fillUnitWeightsLoop
      apply WP.loop_exit (by simp only [Cond.Holds]; rw [hPos, hN]; omega)
      exact ⟨by omega, hfilled, fun _ _ => rfl⟩
    · have htop : topAddr I.toUnitWeighted.n I.toUnitWeighted.terminals.length I.toUnitWeighted.m =
          6 + 5 * I.terminals.length + 11 * I.n + 2 * I.m + 2 * (I.terminals.length * I.n) :=
        topAddr_eq I.n I.terminals.length I.m
      have hfA : Fits w (3 + 2 * I.terminals.length + idx) := hfit.of_le (by omega)
      have hfP : Fits w (idx + 1) := hfit.of_le (by omega)
      apply WP.exists_execWithin; unfold fillUnitWeightsLoop
      apply WP.loop_iter (by simp only [Cond.Holds]; rw [hPos, hN]; omega)
      wram_exec [h1, hWtB, hPos]
      apply WP.name; intro s₁ hs₁
      have hs₁_mem : s₁.mem = Function.update x.mem (3 + 2 * I.terminals.length + idx) 1 := by
        subst hs₁; simp only [Data.set_mem, Data.write_mem]
      have hfilled1 : ∀ j, j < idx + 1 → s₁.mem (3 + 2 * I.terminals.length + j) = 1 := by
        intro j hj; rw [hs₁_mem]
        by_cases hji : j = idx
        · subst hji; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hfilled j (by omega)
      obtain ⟨y, hy_ex, hy_fill, hy_out⟩ :=
        ih (idx + 1) s₁ (by omega) (by omega)
          (by subst hs₁; wram_simp [h1]) (by subst hs₁; wram_simp [hN])
          (by subst hs₁; wram_simp [hWtB]) (by rw [hs₁, Data.set_regs_self]) hfilled1
      apply WP.of_execWithin hy_ex
      refine ⟨by omega, hy_fill, fun a ha => ?_⟩
      rw [hy_out a ha, hs₁_mem, Function.update_of_ne (by omega)]

/-- Specification of `insertUnitWeightsCode`: transforms `Data.init I.words` into a state whose
memory is pointwise identical to `Data.init I.toUnitWeighted.words`, in
`12 * I.n + 7 * I.m + 20` instructions. -/
theorem insertUnitWeightsCode_spec {I : Instance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I.toUnitWeighted w) :
    ∃ y, ExecWithin w insertUnitWeightsCode (Data.init I.words) y (12 * I.n + 7 * I.m + 20) ∧
      y.mem = (Data.init I.toUnitWeighted.words : Data 40).mem := by
  obtain ⟨s₁, hs₁_ex, hs₁_0, hs₁_1, hs₁_N, hs₁_Wt, hs₁_J, hs₁_JE, hs₁_R, hs₁_m0, hs₁_hi⟩ :=
    insertUnitWeightsSetup_spec hvalid hfit
  have hs₁_high : ∀ a, 3 + 2 * I.terminals.length + 2 * I.n + I.m ≤ a → s₁.mem a = 0 := by
    intro a ha
    rw [hs₁_hi a (by omega)]
    exact (mem_toUnitWeighted_eq_zero hvalid ha).2
  obtain ⟨s₂, hs₂_ex, hs₂_0, hs₂_1, hs₂_N, hs₂_Wt, hs₂_m0, hs₂_low, hs₂_done, hs₂_high⟩ :=
    shiftTailLoop_spec hfit (I.n + I.m) s₁ le_rfl hs₁_0 hs₁_1 hs₁_N hs₁_Wt
      (by rw [hs₁_J]; omega) (by rw [hs₁_JE]; omega) hs₁_R (by rw [hs₁_m0]; omega)
      (fun a ha1 _ => hs₁_hi a ha1) (fun _ ha1 ha2 => by omega) hs₁_high
  have hs₃_ex : ∃ y, ExecWithin w fillUnitWeightsCode s₂ y (5 * I.n + 3) ∧
      (∀ j, j < I.n → y.mem (3 + 2 * I.terminals.length + j) = 1) ∧
      (∀ a, ¬(3 + 2 * I.terminals.length ≤ a ∧ a < 3 + 2 * I.terminals.length + I.n) →
        y.mem a = s₂.mem a) := by
    apply WP.exists_execWithin
    unfold fillUnitWeightsCode
    wram_exec [hs₂_0]
    apply WP.name; intro s₃ hs₃
    obtain ⟨y, hy_ex, hy_fill, hy_out⟩ :=
      fillUnitWeightsLoop_spec hfit I.n 0 s₃ (by omega) (Nat.zero_le _)
        (by subst hs₃; wram_simp [hs₂_1]) (by subst hs₃; wram_simp [hs₂_N])
        (by subst hs₃; wram_simp [hs₂_Wt]) (by rw [hs₃, Data.set_regs_self])
        (fun _ hj => by omega)
    apply WP.of_execWithin hy_ex
    exact ⟨by omega, hy_fill, fun a ha => (hy_out a ha).trans (by subst hs₃; rfl)⟩
  obtain ⟨y, hy_ex, hy_fill, hy_out⟩ := hs₃_ex
  refine ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono (by omega), ?_⟩
  funext a
  by_cases ha0 : a = 0
  · subst ha0
    rw [hy_out 0 (by omega), hs₂_m0, Data.init_mem_zero,
      words_length_eq (I := I.toUnitWeighted) ⟨hvalid, List.length_replicate⟩]
    rfl
  · by_cases ha_low : a < 3 + 2 * I.terminals.length
    · rw [hy_out a (by omega), hs₂_low a (by omega) ha_low,
        mem_toUnitWeighted_eq_of_lt hvalid (by omega) ha_low]
    · by_cases ha_wt : a < 3 + 2 * I.terminals.length + I.n
      · have h1 := hy_fill (a - (3 + 2 * I.terminals.length)) (by omega)
        rw [show 3 + 2 * I.terminals.length + (a - (3 + 2 * I.terminals.length)) = a by omega] at h1
        rw [h1, mem_toUnitWeighted_eq_one hvalid (by omega) ha_wt]
      · by_cases ha_suf : a < 3 + 2 * I.terminals.length + 2 * I.n + I.m
        · rw [hy_out a (by omega), hs₂_done a (by omega) ha_suf,
            mem_toUnitWeighted_eq_shift hvalid (by omega) ha_suf]
        · rw [hy_out a (by omega), hs₂_high a (by omega),
            (mem_toUnitWeighted_eq_zero hvalid (by omega)).1]

end DAGProgram

end Papers.arxiv_2608_30945

end
