/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumBasic
public import Papers.arxiv_2608_30945.RAM.Lib.NumConvert
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.SplitCost.DecodeCosts
import Papers.arxiv_2608_30945.RAM.SplitCost.SumWeights

/-!
# Writing the Proposition 3.6 split-assignment output on the word RAM

This file implements `WriteSplitCostOutput`: given a feasibility flag `feasible ∈ {0, 1}`, a flow
limb width `ℓ'`, an input/output limb width `ℓ`, and (when feasible) a held flow-pointer matrix
`HoldsFlowPtrMatrix`, it writes the length-prefixed Proposition 3.6 output at the frontier `fr`:

* if `feasible = 0`: `[0]` (`[1, 0]` in length-prefixed form) in `O(1)` instructions;
* if `feasible = 1`: `1 :: (List.finRange n).flatMap fun v => ts.flatMap fun t => encodeNum ℓ
  (edgeFlowOn edges vals v.1 t)` using `WriteZero` for zero-pointer entries and `ConvertInt` for
  positive-pointer entries, in `(17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28) * (n * k) + 18`
  instructions when every entry is at most `B`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure list helper: flattening an `n × k` grid over `List.range (n * k)` -/

/-- Flattening over `List.range (n * k)` with `(idx / k, idx % k)` equals nested flattening over
`List.finRange n` and `ts` when `ts.length = k`. -/
theorem flatMap_range_mul_eq_nested {α : Type*} {n k : ℕ} {ts : List ℕ} (hk : ts.length = k)
    (f : ℕ → ℕ → List α) :
    (List.range (n * k)).flatMap (fun idx => f (idx / k) (ts.getD (idx % k) 0)) =
      (List.finRange n).flatMap fun v => ts.flatMap fun t => f v.1 t := by
  by_cases hk0 : k = 0
  · subst hk0
    have hts : ts = [] := List.eq_nil_of_length_eq_zero hk
    subst hts
    simp only [Nat.mul_zero, List.range_zero, List.flatMap_nil]
    symm
    refine List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    induction n with
    | zero => simp only [Nat.zero_mul, List.range_zero, List.finRange_zero, List.flatMap_nil]
    | succ m ih =>
      have hrange : List.range ((m + 1) * k) =
          List.range (m * k) ++ (List.range k).map (m * k + ·) := by
        rw [Nat.add_mul, one_mul, List.range_add]
      have hfin : List.finRange (m + 1) =
          (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
        refine List.ext_getElem (by simp only [List.length_finRange, List.length_append,
          List.length_map, List.length_singleton]) fun j hj _ => ?_
        simp only [List.length_finRange] at hj
        by_cases hjm : j < m
        · rw [List.getElem_append_left (by
              simp only [List.length_map, List.length_finRange]; omega),
            List.getElem_map, List.getElem_finRange, List.getElem_finRange]
          rfl
        · have hjeq : j = m := by omega
          subst hjeq
          rw [List.getElem_append_right (by
            simp only [List.length_map, List.length_finRange]; omega)]
          simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton,
            List.getElem_finRange, Fin.cast_mk, Fin.last]
      rw [hrange, List.flatMap_append, ih, hfin, List.flatMap_append, List.flatMap_map,
        List.flatMap_singleton]
      congr 1
      · rw [List.flatMap_map]
        refine List.flatMap_congr fun _ _ => rfl
      · have hts_eq : ts = (List.range k).map fun i => ts.getD i 0 := by
          refine List.ext_getElem (by simp only [List.length_map, List.length_range, hk])
            fun j hj _ => ?_
          simp only [List.getElem_map, List.getElem_range]
          exact (List.getD_eq_getElem _ _ hj).symm
        conv_rhs => rw [hts_eq, List.flatMap_map]
        refine List.flatMap_congr fun i hi => ?_
        have hik : i < k := List.mem_range.mp hi
        have hdiv : (m * k + i) / k = m := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hik, Nat.zero_add]
        have hmod : (m * k + i) % k = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hik]
        simp only [hdiv, hmod, Fin.val_last]

/-! ## `WriteSplitCostOutput`: write `[0]` or the base-`2 ^ ℓ` split-assignment matrix -/

namespace WriteSplitCostOutput

/-- Number of vertices `n` (preserved). -/
abbrev nReg : Fin 32 := 0
/-- Number of terminals `k` (preserved). -/
abbrev kReg : Fin 32 := 1
/-- Flow limb width `ℓ'` (preserved). -/
abbrev ellIn : Fin 32 := 2
/-- Output limb width `ℓ` (preserved). -/
abbrev ellOut : Fin 32 := 3
/-- Feasibility flag (`0` or `1`, preserved). -/
abbrev feasible : Fin 32 := 4
/-- Base of `n * k` flow-pointer matrix (preserved). -/
abbrev ptrAddr : Fin 32 := 5
/-- Frontier address (advanced past the written output). -/
abbrev fr : Fin 32 := 6
/-- Output address where length-prefixed output starts (initial `fr`). -/
abbrev outAddr : Fin 32 := 7
/-- Constant `0`. -/
abbrev zero : Fin 32 := 8
/-- Constant `1`. -/
abbrev one : Fin 32 := 9
/-- Total entries `n * k` (also scratch for length write). -/
abbrev total : Fin 32 := 10
/-- Loop index over `0 .. n * k - 1`. -/
abbrev idx : Fin 32 := 11

/-- Register bank for `ConvertInt` (`12..31`). -/
@[expose] def ciBank : Fin 20 → Fin 32 := fun r => ⟨12 + r.1, by omega⟩
/-- Register bank for `WriteZero` (`12..15`). -/
@[expose] def wzBank : Fin 4 → Fin 32 := fun r => ⟨12 + r.1, by omega⟩

private theorem ciBank_injective : Function.Injective ciBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [ciBank] at this; omega)

private theorem wzBank_injective : Function.Injective wzBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [wzBank] at this; omega)

/-- `ConvertInt.src` in the caller register file. -/
abbrev ciSrc : Fin 32 := ciBank ConvertInt.src
/-- `ConvertInt.ellIn` in the caller register file. -/
abbrev ciEllIn : Fin 32 := ciBank ConvertInt.ellIn
/-- `ConvertInt.ellOut` in the caller register file. -/
abbrev ciEllOut : Fin 32 := ciBank ConvertInt.ellOut
/-- `ConvertInt.fr` in the caller register file. -/
abbrev ciFr : Fin 32 := ciBank ConvertInt.fr
/-- `WriteZero.fr` in the caller register file. -/
abbrev wzFr : Fin 32 := wzBank WriteZero.fr

/-- Positive-pointer branch: convert the base-`2 ^ ℓ'` number at `ciSrc` to base `2 ^ ℓ`. -/
@[expose] def convertBranch : Code .standard 32 := ram[
  ⟪ram[ ciEllIn ← ellIn; ciEllOut ← ellOut; ciFr ← fr ]⟫;
  ⟪ConvertInt.program.rename ciBank⟫;
  ⟪ram[ fr ← ciFr ]⟫ ]

/-- Zero-pointer branch: write `encodeNum ℓ 0 = [0, 0]` at the frontier. -/
@[expose] def zeroBranch : Code .standard 32 := ram[
  ⟪ram[ wzFr ← fr ]⟫;
  ⟪WriteZero.program.rename wzBank⟫;
  ⟪ram[ fr ← wzFr ]⟫ ]

/-- One loop iteration: write entry `idx` of the `n × k` split-assignment matrix at `fr`. -/
@[expose] def body : Code .standard 32 := ram[
  ⟪ram[ ciSrc ← ptrAddr + idx; ciSrc ← *ciSrc ]⟫;
  if zero < ciSrc then [ ⟪convertBranch⟫ ] else [ ⟪zeroBranch⟫ ];
  idx ← idx + one ]

/-- Feasible branch: write `len :: 1 :: encoded matrix` starting at `outAddr`. -/
@[expose] def feasibleBranch : Code .standard 32 := ram[
  ⟪ram[ fr ← fr + one; *fr ← one; fr ← fr + one; total ← nReg * kReg; idx ← #0 ]⟫;
  while idx < total do [ ⟪body⟫ ];
  ⟪ram[ total ← fr - outAddr; total ← total - one; *outAddr ← total ]⟫ ]

/-- Infeasible branch: write `[1, 0]` (`outputList = [0]`) at `outAddr`. -/
@[expose] def infeasibleBranch : Code .standard 32 := ram[
  *fr ← one;
  fr ← fr + one;
  *fr ← zero;
  fr ← fr + one ]

/-- Complete `WriteSplitCostOutput` program. -/
@[expose] def program : Code .standard 32 := ram[
  ⟪ram[ zero ← #0; one ← #1; outAddr ← fr ]⟫;
  if zero < feasible then [ ⟪feasibleBranch⟫ ] else [ ⟪infeasibleBranch⟫ ] ]

theorem isRandFree : program.IsRandFree := by
  simp only [program, feasibleBranch, infeasibleBranch, body, convertBranch, zeroBranch,
    Code.IsRandFree, true_and, and_true]
  exact ⟨RAM.isRandFree_rename ciBank ConvertInt.isRandFree,
    RAM.isRandFree_rename wzBank WriteZero.isRandFree⟩

/-- Expected output word list for `(feasible, n, ts, ℓ, edges, vals)`. -/
@[expose] def expectedOutput (feas n ℓ : ℕ) (ts : List ℕ) (edges : List MinCostFlow.Edge)
    (vals : List ℤ) : List ℕ :=
  if 0 < feas then
    1 :: (List.finRange n).flatMap fun v =>
      ts.flatMap fun t => encodeNum ℓ (edgeFlowOn edges vals v.1 t)
  else
    [0]

/-- Postcondition of `WriteSplitCostOutput.program`. -/
structure Spec (x y : Data 32) (n k ℓ : ℕ) (ts : List ℕ) (edges : List MinCostFlow.Edge)
    (vals : List ℤ) : Prop where
  /-- `outAddr` equals the initial frontier `x.regs fr`. -/
  outAddr_eq : y.regs outAddr = x.regs fr
  /-- `outputList` at `outAddr` equals `expectedOutput`. -/
  output_eq : outputList y.mem (y.regs outAddr) =
    expectedOutput (x.regs feasible) n ℓ ts edges vals
  /-- Frontier equals `x.regs fr + 1 + out.length`. -/
  fr_eq : y.regs fr = x.regs fr + 1 +
    (expectedOutput (x.regs feasible) n ℓ ts edges vals).length
  /-- Memory outside `[x.regs fr, y.regs fr)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (y.regs fr)

/-- Prefix of the flattened encoded matrix for the first `j` grid indices `0 .. j - 1`. -/
private def prefixWords (k ℓ : ℕ) (ts : List ℕ) (edges : List MinCostFlow.Edge)
    (vals : List ℤ) (j : ℕ) : List ℕ :=
  (List.range j).flatMap fun r => encodeNum ℓ (edgeFlowOn edges vals (r / k) (ts.getD (r % k) 0))

private theorem prefixWords_zero (k ℓ : ℕ) (ts : List ℕ) (edges : List MinCostFlow.Edge)
    (vals : List ℤ) : prefixWords k ℓ ts edges vals 0 = [] := by
  simp only [prefixWords, List.range_zero, List.flatMap_nil]

private theorem prefixWords_succ (k ℓ : ℕ) (ts : List ℕ) (edges : List MinCostFlow.Edge)
    (vals : List ℤ) (j : ℕ) :
    prefixWords k ℓ ts edges vals (j + 1) =
      prefixWords k ℓ ts edges vals j ++
        encodeNum ℓ (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)) := by
  simp only [prefixWords, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem prefixWords_length_le {n k ℓ B : ℕ} {ts : List ℕ} {edges : List MinCostFlow.Edge}
    {vals : List ℤ} (hℓ : 1 ≤ ℓ) (hk : ts.length = k)
    (hB : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ B)
    {j : ℕ} (hj : j ≤ n * k) :
    (prefixWords k ℓ ts edges vals j).length ≤ j * (2 + numDigits ℓ B) := by
  induction j with
  | zero => simp only [prefixWords_zero, List.length_nil, Nat.zero_mul, le_rfl]
  | succ m ih =>
    have hpos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      subst this; simp only [Nat.mul_zero] at hj; omega
    have hv : m / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hi : m % k < ts.length := hk.symm ▸ Nat.mod_lt m hpos
    have hts_d : ts.getD (m % k) 0 = ts[m % k]'hi := List.getD_eq_getElem _ _ hi
    have hnd : numDigits ℓ (edgeFlowOn edges vals (m / k) (ts.getD (m % k) 0)) ≤
        numDigits ℓ B := by
      rw [hts_d]; exact numDigits_le_of_le hℓ (hB (m / k) hv (m % k) hi)
    rw [prefixWords_succ, List.length_append, encodeNum_length, Nat.add_mul, one_mul]
    have hih := ih (by omega)
    omega

/-- Fixed caller registers across the loop of `feasibleBranch`. -/
private structure Fixed (n k ℓ' ℓ pAddr f₀ : ℕ) (s : Data 32) : Prop where
  ellIn_eq : s.regs ellIn = ℓ'
  ellOut_eq : s.regs ellOut = ℓ
  ptrAddr_eq : s.regs ptrAddr = pAddr
  outAddr_eq : s.regs outAddr = f₀
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  total_eq : s.regs total = n * k

/-- Loop invariant after emitting `j` matrix entries. -/
private structure LoopInv (n k ℓ' ℓ pAddr f₀ : ℕ) (ts : List ℕ) (edges : List MinCostFlow.Edge)
    (vals : List ℤ) (m₀ : ℕ → ℕ) (j : ℕ) (s : Data 32) : Prop where
  fixed : Fixed n k ℓ' ℓ pAddr f₀ s
  flag_eq : s.mem (f₀ + 1) = 1
  fr_eq : s.regs fr = f₀ + 2 + (prefixWords k ℓ ts edges vals j).length
  holds : Block.HoldsList (f₀ + 2) (prefixWords k ℓ ts edges vals j) s.mem
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length)

/-- Execute `convertBranch` when `a > 0` holds `v = edgeFlowOn ...` in base `2 ^ ℓ'`. -/
private theorem convertBranch_spec {w ℓ' ℓ v a f : ℕ} {s : Data 32}
    (hℓ' : 1 ≤ ℓ') (hℓ : 1 ≤ ℓ) (hf_pow' : Fits w (2 ^ ℓ')) (hf_pow : Fits w (2 ^ ℓ))
    (hs_src : s.regs ciSrc = a) (hs_in : s.regs ellIn = ℓ') (hs_out : s.regs ellOut = ℓ)
    (hs_fr : s.regs fr = f)
    (hv : HoldsNum s.mem a ℓ' v) (hdisj : a + 2 + numDigits ℓ' v ≤ f)
    (hfit : Fits w (f + 2 + numDigits ℓ v)) :
    ∃ z, ExecWithin w convertBranch s z (17 * numDigits ℓ' v + 8 * numDigits ℓ v + 19) ∧
      HoldsNum z.mem f ℓ v ∧ z.regs fr = f + 2 + numDigits ℓ v ∧
      MemUnchangedOutside s.mem z.mem f (f + 2 + numDigits ℓ v) ∧
      (∀ r : Fin 32, r.1 < 12 → r ≠ fr → z.regs r = s.regs r) := by
  have hp1 : ∃ s₁, ExecWithin w
      (ram[ ciEllIn ← ellIn; ciEllOut ← ellOut; ciFr ← fr ] : Code .standard 32) s s₁ 3 ∧
      s₁.mem = s.mem ∧ s₁.regs ciSrc = a ∧ s₁.regs ciEllIn = ℓ' ∧ s₁.regs ciEllOut = ℓ ∧
      s₁.regs ciFr = f ∧ (∀ r : Fin 32, r.1 < 12 → s₁.regs r = s.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec [hs_in, hs_out, hs_fr]
    refine ⟨rfl, by wram_simp [hs_src], by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
    have h1 : r ≠ ciEllIn := fun h => by
      subst h; simp only [ciEllIn, ciBank, ConvertInt.ellIn] at hr; omega
    have h2 : r ≠ ciEllOut := fun h => by
      subst h; simp only [ciEllOut, ciBank, ConvertInt.ellOut] at hr; omega
    have h3 : r ≠ ciFr := fun h => by
      subst h; simp only [ciFr, ciBank, ConvertInt.fr] at hr; omega
    wram_simp [h1, h2, h3]
  obtain ⟨s₁, hs1, hs1_mem, hs1_src, hs1_in, hs1_out, hs1_fr, hs1_low⟩ := hp1
  have hci := ConvertInt.exec (w := w) (z := (v : ℤ)) (s₁.comap ciBank)
    (by rw [Data.comap_regs, hs1_in]; exact hℓ')
    (by rw [Data.comap_regs, hs1_out]; exact hℓ)
    (by rw [Data.comap_regs, hs1_in]; exact hf_pow')
    (by rw [Data.comap_regs, hs1_out]; exact hf_pow)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, hs1_mem, hs1_src, hs1_in]
        exact (holdsNum_iff_holdsInt _ _ _ _).mp hv)
    (by rw [Data.comap_regs, Data.comap_regs, Data.comap_regs, hs1_src, hs1_in, hs1_fr,
          intDigits_natCast]; exact hdisj)
    (by rw [Data.comap_regs, Data.comap_regs, hs1_fr, hs1_out, intDigits_natCast]; exact hfit)
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post ciBank_injective hci
  have hs2_low : ∀ r : Fin 32, r.1 < 12 → s₂.regs r = s.regs r := fun r hr => by
    rw [hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [ciBank] at this; omega,
      hs1_low r hr]
  have hs2_fr : s₂.regs ciFr = f + 2 + numDigits ℓ v := by
    simpa only [Data.comap_regs, hs1_fr, hs1_out, intDigits_natCast] using hs2_spec.fr_eq
  have hs2_holds : HoldsNum s₂.mem f ℓ v := by
    rw [holdsNum_iff_holdsInt]
    simpa only [Data.comap_mem, Data.comap_regs, hs1_fr, hs1_out] using hs2_spec.holds
  have hs2_f : MemUnchangedOutside s.mem s₂.mem f (f + 2 + numDigits ℓ v) := by
    simpa only [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr, hs1_out, intDigits_natCast] using
      hs2_spec.frame
  have hp3 : ∃ z, ExecWithin w (ram[ fr ← ciFr ] : Code .standard 32) s₂ z 1 ∧
      HoldsNum z.mem f ℓ v ∧ z.regs fr = f + 2 + numDigits ℓ v ∧
      MemUnchangedOutside s.mem z.mem f (f + 2 + numDigits ℓ v) ∧
      (∀ r : Fin 32, r.1 < 12 → r ≠ fr → z.regs r = s.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec [hs2_fr]
    exact ⟨hs2_holds, by wram_simp, hs2_f, fun r hr hne => by wram_simp [hne, hs2_low r hr]⟩
  obtain ⟨z, hz, hz_holds, hz_fr, hz_f, hz_low⟩ := hp3
  have hs2' : ExecWithin w (ConvertInt.program.rename ciBank) s₁ s₂
      (17 * numDigits ℓ' v + 8 * numDigits ℓ v + 15) := by
    simpa only [Data.comap_regs, hs1_in, hs1_out, intDigits_natCast] using hs2
  exact ⟨z, (hs1.seq (hs2'.seq hz)).mono (by omega), hz_holds, hz_fr, hz_f, hz_low⟩

/-- Execute `zeroBranch` when `a = 0` to write `[0, 0] = encodeNum ℓ 0` at `f`. -/
private theorem zeroBranch_spec {w ℓ f : ℕ} {s : Data 32}
    (hs_fr : s.regs fr = f) (hfit : Fits w (f + 2)) :
    ∃ z, ExecWithin w zeroBranch s z 9 ∧
      HoldsNum z.mem f ℓ 0 ∧ z.regs fr = f + 2 ∧
      MemUnchangedOutside s.mem z.mem f (f + 2) ∧
      (∀ r : Fin 32, r.1 < 12 → r ≠ fr → z.regs r = s.regs r) := by
  have hp1 : ∃ s₁, ExecWithin w (ram[ wzFr ← fr ] : Code .standard 32) s s₁ 1 ∧
      s₁.mem = s.mem ∧ s₁.regs wzFr = f ∧ (∀ r : Fin 32, r.1 < 12 → s₁.regs r = s.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec [hs_fr]
    refine ⟨rfl, by wram_simp, fun r hr => ?_⟩
    have h1 : r ≠ wzFr := fun h => by subst h; simp only [wzFr, wzBank, WriteZero.fr] at hr; omega
    wram_simp [h1]
  obtain ⟨s₁, hs1, hs1_mem, hs1_fr, hs1_low⟩ := hp1
  have hwz := WriteZero.exec (w := w) ℓ (s₁.comap wzBank)
    (by rw [Data.comap_regs, hs1_fr]; exact hfit)
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post wzBank_injective hwz
  have hs2_low : ∀ r : Fin 32, r.1 < 12 → s₂.regs r = s.regs r := fun r hr => by
    rw [hs2_frame r fun q h => by have := congrArg Fin.val h; simp only [wzBank] at this; omega,
      hs1_low r hr]
  have hs2_fr : s₂.regs wzFr = f + 2 := by
    simpa only [Data.comap_regs, hs1_fr] using hs2_spec.fr_eq
  have hs2_holds : HoldsNum s₂.mem f ℓ 0 := by
    simpa only [Data.comap_mem, Data.comap_regs, hs1_fr] using hs2_spec.holds
  have hs2_f : MemUnchangedOutside s.mem s₂.mem f (f + 2) := by
    simpa only [Data.comap_mem, Data.comap_regs, hs1_mem, hs1_fr] using hs2_spec.frame
  have hp3 : ∃ z, ExecWithin w (ram[ fr ← wzFr ] : Code .standard 32) s₂ z 1 ∧
      HoldsNum z.mem f ℓ 0 ∧ z.regs fr = f + 2 ∧
      MemUnchangedOutside s.mem z.mem f (f + 2) ∧
      (∀ r : Fin 32, r.1 < 12 → r ≠ fr → z.regs r = s.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec [hs2_fr]
    exact ⟨hs2_holds, by wram_simp, hs2_f, fun r hr hne => by wram_simp [hne, hs2_low r hr]⟩
  obtain ⟨z, hz, hz_holds, hz_fr, hz_f, hz_low⟩ := hp3
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono (by omega), hz_holds, hz_fr, hz_f, hz_low⟩

/-- Helper: branch step of `WriteSplitCostOutput.body`, converting a positive pointer or writing
zero. -/
private theorem body_branch {w n k ℓ' ℓ pAddr f₀ B j : ℕ} {ts : List ℕ}
    {edges : List MinCostFlow.Edge} {vals : List ℤ} {m₀ : ℕ → ℕ} {s s₁ : Data 32}
    (hℓ' : 1 ≤ ℓ') (hℓ : 1 ≤ ℓ) (hf_pow' : Fits w (2 ^ ℓ')) (hf_pow : Fits w (2 ^ ℓ))
    (hk : ts.length = k) (hj : j < n * k)
    (hptr : HoldsFlowPtrMatrix m₀ pAddr n k ℓ' f₀ ts edges vals)
    (hB : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ B)
    (hfit : Fits w (f₀ + 2 + (n * k) * (2 + numDigits ℓ B)))
    (hs : LoopInv n k ℓ' ℓ pAddr f₀ ts edges vals m₀ j s)
    (hs1_mem : s₁.mem = s.mem) (hs1_src : s₁.regs ciSrc = m₀ (pAddr + (j / k) * k + j % k))
    (hs1_low : ∀ r : Fin 32, r.1 < 12 → s₁.regs r = s.regs r) :
    let fl := edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)
    ∃ s₂, ExecWithin w
      (ram[ if zero < ciSrc then [ ⟪convertBranch⟫ ] else [ ⟪zeroBranch⟫ ] ] :
        Code .standard 32) s₁ s₂ (17 * numDigits ℓ' B + 8 * numDigits ℓ B + 23) ∧
      HoldsNum s₂.mem (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length) ℓ fl ∧
      s₂.regs fr = f₀ + 2 + (prefixWords k ℓ ts edges vals j).length + 2 + numDigits ℓ fl ∧
      MemUnchangedOutside s.mem s₂.mem (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length)
        (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length + 2 + numDigits ℓ fl) ∧
      (∀ r : Fin 32, r.1 < 12 → r ≠ fr → s₂.regs r = s.regs r) := by
  have hkpos : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    subst this; simp only [Nat.mul_zero] at hj; omega
  have hv : j / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hi_k : j % k < k := Nat.mod_lt j hkpos
  have hi : j % k < ts.length := hk.symm ▸ hi_k
  have hts_d : ts.getD (j % k) 0 = ts[j % k]'hi := List.getD_eq_getElem _ _ hi
  have hfl_le_B : edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0) ≤ B := by
    rw [hts_d]; exact hB (j / k) hv (j % k) hi
  have hnd_out := numDigits_le_of_le hℓ hfl_le_B
  have hnd_in := numDigits_le_of_le hℓ' hfl_le_B
  have hpref_le := prefixWords_length_le hℓ hk hB (j := j) (by omega)
  have hfit_step : Fits w (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length + 2 +
      numDigits ℓ (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0))) := by
    refine hfit.of_le ?_
    have hmul : (j + 1) * (2 + numDigits ℓ B) ≤ (n * k) * (2 + numDigits ℓ B) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul; omega
  rcases hptr.at_entry (j / k) hv (j % k) hi hi_k with ⟨ha0, hfl0⟩ | ⟨ha_pos, ha_num, ha_end⟩
  · have hfl0' : edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0) = 0 := by rw [hts_d]; exact hfl0
    have hwz := zeroBranch_spec (w := w) (ℓ := ℓ) (s := s₁)
      ((hs1_low fr (by decide)).trans hs.fr_eq) (hfit_step.of_le (by omega))
    refine WP.exists_execWithin ?_
    wram_exec [(hs1_low zero (by decide)).trans hs.fixed.zero_eq, hs1_src, ha0]
    exact WP.of_spec hwz fun s₂ ⟨hnum, hfr, hframe, hlow⟩ =>
      ⟨by omega, by rwa [hfl0'], by rw [hfl0', numDigits_zero, Nat.add_zero]; exact hfr,
       by rw [hfl0', numDigits_zero, Nat.add_zero]; exact hs1_mem ▸ hframe,
       fun r hr hne => (hlow r hr hne).trans (hs1_low r hr)⟩
  · have ha_num_s1 : HoldsNum s₁.mem (m₀ (pAddr + (j / k) * k + j % k)) ℓ'
        (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)) := by
      rw [hs1_mem, hts_d]
      exact ha_num.of_memUnchangedOutside_left hs.frame (by rw [encodeNum_length] at ha_end; omega)
    have hdisj : m₀ (pAddr + (j / k) * k + j % k) + 2 +
        numDigits ℓ' (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)) ≤
        f₀ + 2 + (prefixWords k ℓ ts edges vals j).length := by
      rw [hts_d]; rw [encodeNum_length] at ha_end; omega
    have hcb := convertBranch_spec hℓ' hℓ hf_pow' hf_pow hs1_src
      ((hs1_low ellIn (by decide)).trans hs.fixed.ellIn_eq)
      ((hs1_low ellOut (by decide)).trans hs.fixed.ellOut_eq)
      ((hs1_low fr (by decide)).trans hs.fr_eq) ha_num_s1 hdisj hfit_step
    refine WP.exists_execWithin ?_
    wram_exec [(hs1_low zero (by decide)).trans hs.fixed.zero_eq, hs1_src, ha_pos]
    exact WP.of_spec hcb fun s₂ ⟨hnum, hfr, hframe, hlow⟩ =>
      ⟨by omega, hnum, hfr, hs1_mem ▸ hframe, fun r hr hne => (hlow r hr hne).trans (hs1_low r hr)⟩

/-- Helper: increment `idx` and lift `LoopInv` from `j` to `j + 1` in `WriteSplitCostOutput.body`.
-/
private theorem body_finish {w n k ℓ' ℓ pAddr f₀ j : ℕ} {ts : List ℕ}
    {edges : List MinCostFlow.Edge} {vals : List ℤ} {m₀ : ℕ → ℕ} {s s₂ : Data 32}
    (hs : LoopInv n k ℓ' ℓ pAddr f₀ ts edges vals m₀ j s) (hj_eq : s.regs idx = j)
    (hs2_num : HoldsNum s₂.mem (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length) ℓ
      (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)))
    (hs2_fr : s₂.regs fr = f₀ + 2 + (prefixWords k ℓ ts edges vals j).length + 2 +
      numDigits ℓ (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)))
    (hs2_f : MemUnchangedOutside s.mem s₂.mem (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length)
      (f₀ + 2 + (prefixWords k ℓ ts edges vals j).length + 2 +
        numDigits ℓ (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0))))
    (hs2_low : ∀ r : Fin 32, r.1 < 12 → r ≠ fr → s₂.regs r = s.regs r)
    (hf_j1 : Fits w (j + 1)) :
    ∃ z, ExecWithin w (ram[ idx ← idx + one ] : Code .standard 32) s₂ z 1 ∧
      LoopInv n k ℓ' ℓ pAddr f₀ ts edges vals m₀ (j + 1) z ∧ z.regs idx = j + 1 := by
  have h2idx : s₂.regs idx = j := (hs2_low idx (by decide) (by decide)).trans hj_eq
  have h2one : s₂.regs one = 1 := (hs2_low one (by decide) (by decide)).trans hs.fixed.one_eq
  refine WP.exists_execWithin ?_
  wram_exec [h2idx, h2one, hf_j1]
  have hlen_succ : (prefixWords k ℓ ts edges vals (j + 1)).length =
      (prefixWords k ℓ ts edges vals j).length + 2 +
        numDigits ℓ (edgeFlowOn edges vals (j / k) (ts.getD (j % k) 0)) := by
    rw [prefixWords_succ, List.length_append, encodeNum_length]; omega
  refine ⟨⟨⟨by wram_simp [(hs2_low ellIn (by decide) (by decide)).trans hs.fixed.ellIn_eq],
    by wram_simp [(hs2_low ellOut (by decide) (by decide)).trans hs.fixed.ellOut_eq],
    by wram_simp [(hs2_low ptrAddr (by decide) (by decide)).trans hs.fixed.ptrAddr_eq],
    by wram_simp [(hs2_low outAddr (by decide) (by decide)).trans hs.fixed.outAddr_eq],
    by wram_simp [(hs2_low zero (by decide) (by decide)).trans hs.fixed.zero_eq],
    by wram_simp [h2one],
    by wram_simp [(hs2_low total (by decide) (by decide)).trans hs.fixed.total_eq]⟩,
    ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [hs2_f.eq_of_lt (by omega)]; exact hs.flag_eq
  · wram_simp [hs2_fr, hlen_succ]; omega
  · wram_simp [prefixWords_succ]
    exact Block.holdsList_append_iff.mpr
      ⟨holdsList_of_memUnchangedOutside_left hs.holds hs2_f (by omega), hs2_num⟩
  · wram_simp [hlen_succ]
    exact (hs.frame.trans_adj hs2_f (by omega) (by omega)).mono le_rfl (by omega)

/-- One iteration of `WriteSplitCostOutput.body` takes at most
`17 * numDigits ℓ' B + 8 * numDigits ℓ B + 26` instructions. -/
private theorem body_spec {w n k ℓ' ℓ pAddr f₀ B : ℕ} {ts : List ℕ}
    {edges : List MinCostFlow.Edge} {vals : List ℤ} {m₀ : ℕ → ℕ}
    (hℓ' : 1 ≤ ℓ') (hℓ : 1 ≤ ℓ) (hf_pow' : Fits w (2 ^ ℓ')) (hf_pow : Fits w (2 ^ ℓ))
    (hk : ts.length = k)
    (hptr : HoldsFlowPtrMatrix m₀ pAddr n k ℓ' f₀ ts edges vals)
    (hptr_le : pAddr + n * k ≤ f₀)
    (hB : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ B)
    (hfit : Fits w (f₀ + 2 + (n * k) * (2 + numDigits ℓ B)))
    {s : Data 32} (hs : LoopInv n k ℓ' ℓ pAddr f₀ ts edges vals m₀ (s.regs idx) s)
    (hlt : s.regs idx < n * k) :
    ∃ z, ExecWithin w body s z (17 * numDigits ℓ' B + 8 * numDigits ℓ B + 26) ∧
      LoopInv n k ℓ' ℓ pAddr f₀ ts edges vals m₀ (s.regs idx + 1) z ∧
      z.regs idx = s.regs idx + 1 := by
  set j := s.regs idx with hj_def
  have hjk_eq : (j / k) * k + j % k = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j k
  have hread_a : s.mem (pAddr + j) = m₀ (pAddr + (j / k) * k + j % k) := by
    rw [hs.frame.eq_of_lt (by omega), Nat.add_assoc, hjk_eq]
  have hf_pa : Fits w (pAddr + j) := hfit.of_le (by omega)
  have hp1 : ∃ s₁, ExecWithin w
      (ram[ ciSrc ← ptrAddr + idx; ciSrc ← *ciSrc ] : Code .standard 32) s s₁ 2 ∧
      s₁.mem = s.mem ∧ s₁.regs ciSrc = m₀ (pAddr + (j / k) * k + j % k) ∧
      (∀ r : Fin 32, r.1 < 12 → s₁.regs r = s.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec [hs.fixed.ptrAddr_eq, ← hj_def, hread_a, hf_pa]
    refine ⟨rfl, by wram_simp, fun r hr => ?_⟩
    have h1 : r ≠ ciSrc := fun h => by
      subst h; simp only [ciSrc, ciBank, ConvertInt.src] at hr; omega
    wram_simp [h1]
  obtain ⟨s₁, hs1, hs1_mem, hs1_src, hs1_low⟩ := hp1
  obtain ⟨s₂, hs2, hs2_num, hs2_fr, hs2_f, hs2_low⟩ :=
    body_branch hℓ' hℓ hf_pow' hf_pow hk hlt hptr hB hfit hs hs1_mem hs1_src hs1_low
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by
    have := Nat.le_mul_of_pos_right (n * k) (show 0 < 2 + numDigits ℓ B by omega); omega)
  obtain ⟨z, hz, hinv, hidx⟩ := body_finish hs hj_def.symm hs2_num hs2_fr hs2_f hs2_low hf_j1
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono (by omega), hinv, hidx⟩

/-- Helper: finalize `feasibleBranch` by writing the output word count to `outAddr`. -/
private theorem feasibleBranch_finish {w n k ℓ' ℓ B : ℕ} {ts : List ℕ}
    {edges : List MinCostFlow.Edge} {vals : List ℤ} {x s₁ : Data 32}
    (hℓ : 1 ≤ ℓ) (hk : ts.length = k) (hfeas : 0 < x.regs feasible)
    (hB : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ B)
    (hfit : Fits w (x.regs fr + 2 + (n * k) * (2 + numDigits ℓ B)))
    (hinv1 : LoopInv n k ℓ' ℓ (x.regs ptrAddr) (x.regs fr) ts edges vals x.mem (n * k) s₁) :
    ∃ y, ExecWithin w
      (ram[ total ← fr - outAddr; total ← total - one; *outAddr ← total ] : Code .standard 32)
      s₁ y 3 ∧ Spec x y n k ℓ ts edges vals := by
  have hflat : prefixWords k ℓ ts edges vals (n * k) =
      (List.finRange n).flatMap fun v =>
        ts.flatMap fun t => encodeNum ℓ (edgeFlowOn edges vals v.1 t) :=
    flatMap_range_mul_eq_nested hk fun v t => encodeNum ℓ (edgeFlowOn edges vals v t)
  have hexp : expectedOutput (x.regs feasible) n ℓ ts edges vals =
      1 :: prefixWords k ℓ ts edges vals (n * k) := by
    simp only [expectedOutput, hfeas, ↓reduceIte, hflat]
  have hlen_le := prefixWords_length_le hℓ hk hB (j := n * k) le_rfl
  have hf_sub1 : Fits w (x.regs fr + 2 + (prefixWords k ℓ ts edges vals (n * k)).length -
      x.regs fr) := hfit.of_le (by omega)
  have hf_sub2 : Fits w (x.regs fr + 2 + (prefixWords k ℓ ts edges vals (n * k)).length -
      x.regs fr - 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hinv1.fr_eq, hinv1.fixed.outAddr_eq, hinv1.fixed.one_eq, hf_sub1, hf_sub2]
  refine ⟨by wram_simp [hinv1.fixed.outAddr_eq], ?_, ?_, ?_⟩
  · rw [hexp, outputList_eq_iff]
    refine ⟨by wram_simp [hinv1.fixed.outAddr_eq, Function.update_self, List.length_cons]; omega,
      ?_⟩
    rw [Block.holdsList_cons_iff]
    refine ⟨by wram_simp [hinv1.fixed.outAddr_eq]; exact hinv1.flag_eq, ?_⟩
    wram_simp [hinv1.fixed.outAddr_eq, Nat.add_assoc]
    exact hinv1.holds.frame fun a ha _ => Function.update_of_ne (by omega) _ _
  · wram_simp [hexp, hinv1.fr_eq, List.length_cons]; omega
  · wram_simp [hexp, hinv1.fr_eq, List.length_cons]
    exact (hinv1.frame.update (by omega) (by omega)).mono le_rfl (by omega)

/-- Execute `feasibleBranch` when `0 < x.regs feasible`. -/
private theorem feasibleBranch_spec {w n k ℓ' ℓ B : ℕ} {ts : List ℕ}
    {edges : List MinCostFlow.Edge} {vals : List ℤ} {x s : Data 32}
    (hℓ' : 1 ≤ ℓ') (hℓ : 1 ≤ ℓ) (hf_pow' : Fits w (2 ^ ℓ')) (hf_pow : Fits w (2 ^ ℓ))
    (hk : ts.length = k) (hfeas : 0 < x.regs feasible)
    (hptr : HoldsFlowPtrMatrix x.mem (x.regs ptrAddr) n k ℓ' (x.regs fr) ts edges vals)
    (hptr_le : x.regs ptrAddr + n * k ≤ x.regs fr)
    (hB : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ B)
    (hfit : Fits w (x.regs fr + 2 + (n * k) * (2 + numDigits ℓ B)))
    (hs_mem : s.mem = x.mem) (hs_n : s.regs nReg = n) (hs_k : s.regs kReg = k)
    (hs_in : s.regs ellIn = ℓ') (hs_out : s.regs ellOut = ℓ)
    (hs_pa : s.regs ptrAddr = x.regs ptrAddr) (hs_fr : s.regs fr = x.regs fr)
    (hs_oa : s.regs outAddr = x.regs fr) (hs_z : s.regs zero = 0) (hs_1 : s.regs one = 1) :
    ∃ y, ExecWithin w feasibleBranch s y
        ((17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28) * (n * k) + 10) ∧
      Spec x y n k ℓ ts edges vals := by
  have hf_f1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
  have hf_f2 : Fits w (x.regs fr + 1 + 1) := hfit.of_le (by omega)
  have hf_nk : Fits w (n * k) := hfit.of_le (by
    have := Nat.le_mul_of_pos_right (n * k) (show 0 < 2 + numDigits ℓ B by omega); omega)
  have hp1 : ∃ s₀, ExecWithin w
      (ram[ fr ← fr + one; *fr ← one; fr ← fr + one; total ← nReg * kReg; idx ← #0 ] :
        Code .standard 32) s s₀ 5 ∧
      LoopInv n k ℓ' ℓ (x.regs ptrAddr) (x.regs fr) ts edges vals x.mem 0 s₀ ∧
      s₀.regs idx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hs_n, hs_k, hs_fr, hs_1, hf_f1, hf_f2, hf_nk]
    refine ⟨⟨⟨by wram_simp [hs_in], by wram_simp [hs_out], by wram_simp [hs_pa],
      by wram_simp [hs_oa], by wram_simp [hs_z], by wram_simp [hs_1], by wram_simp⟩,
      by wram_simp [Function.update_self],
      by wram_simp [prefixWords_zero, List.length_nil], ?_, ?_⟩, by wram_simp⟩
    · intro ⟨j, hj⟩; simp only [prefixWords_zero, List.length_nil] at hj; omega
    · wram_simp [hs_mem, prefixWords_zero, List.length_nil]
      exact (MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
        (by omega) (by omega)
  obtain ⟨s₀, hs0, hinv0, hidx0⟩ := hp1
  obtain ⟨s₁, hs1, hinv1, _⟩ := ExecWithin.loop_count (w := w) (N := n * k)
    (T := 17 * numDigits ℓ' B + 8 * numDigits ℓ B + 26)
    (x := s₀) (index := idx) (limit := total) (body := body)
    (LoopInv n k ℓ' ℓ (x.regs ptrAddr) (x.regs fr) ts edges vals x.mem)
    (fun _ ht => ht.fixed.total_eq)
    (fun _ ht hlt => body_spec hℓ' hℓ hf_pow' hf_pow hk hptr hptr_le hB hfit ht hlt)
    (by rw [hidx0]; exact Nat.zero_le _) (hidx0 ▸ hinv0)
  rw [hidx0, Nat.sub_zero] at hs1
  obtain ⟨y, hy, hspec⟩ := feasibleBranch_finish hℓ hk hfeas hB hfit hinv1
  have hT : 5 + ((n * k) * (17 * numDigits ℓ' B + 8 * numDigits ℓ B + 26 + 2) + 2 + 3) ≤
      (17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28) * (n * k) + 10 := by
    have h28 : 17 * numDigits ℓ' B + 8 * numDigits ℓ B + 26 + 2 =
        17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28 := by omega
    rw [h28, Nat.mul_comm (n * k)]; omega
  exact ⟨y, (hs0.seq (hs1.seq hy)).mono hT, hspec⟩

/-- `WriteSplitCostOutput.program` writes `[0]` (when `feasible = 0`) or the base-`2 ^ ℓ`
split-assignment matrix (when `feasible > 0`) in
`(17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28) * (n * k) + 18` instructions. -/
theorem exec {w n k ℓ' ℓ B : ℕ} {ts : List ℕ} {edges : List MinCostFlow.Edge} {vals : List ℤ}
    (x : Data 32)
    (hn : x.regs nReg = n) (hk_reg : x.regs kReg = k) (hk : ts.length = k)
    (hℓ'_reg : x.regs ellIn = ℓ') (hℓ_reg : x.regs ellOut = ℓ)
    (hℓ' : 1 ≤ ℓ') (hℓ : 1 ≤ ℓ) (hf_pow' : Fits w (2 ^ ℓ')) (hf_pow : Fits w (2 ^ ℓ))
    (hptr : 0 < x.regs feasible →
      HoldsFlowPtrMatrix x.mem (x.regs ptrAddr) n k ℓ' (x.regs fr) ts edges vals)
    (hptr_le : 0 < x.regs feasible → x.regs ptrAddr + n * k ≤ x.regs fr)
    (hB : ∀ v < n, ∀ i (hi : i < ts.length), edgeFlowOn edges vals v ts[i] ≤ B)
    (hfit : Fits w (x.regs fr + 2 + (n * k) * (2 + numDigits ℓ B))) :
    ∃ y, ExecWithin w program x y
        ((17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28) * (n * k) + 18) ∧
      Spec x y n k ℓ ts edges vals := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hp1 : ∃ s, ExecWithin w (ram[ zero ← #0; one ← #1; outAddr ← fr ] : Code .standard 32)
      x s 3 ∧ s.mem = x.mem ∧ s.regs nReg = n ∧ s.regs kReg = k ∧
      s.regs ellIn = ℓ' ∧ s.regs ellOut = ℓ ∧ s.regs feasible = x.regs feasible ∧
      s.regs ptrAddr = x.regs ptrAddr ∧ s.regs fr = x.regs fr ∧ s.regs outAddr = x.regs fr ∧
      s.regs zero = 0 ∧ s.regs one = 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [hfit1]
    exact ⟨rfl, by wram_simp [hn], by wram_simp [hk_reg], by wram_simp [hℓ'_reg],
      by wram_simp [hℓ_reg], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
  obtain ⟨s, hs, hs_mem, hs_n, hs_k, hs_in, hs_out, hs_feas, hs_pa, hs_fr, hs_oa, hs_z, hs_1⟩ := hp1
  by_cases hfeas : 0 < x.regs feasible
  · have hfb := feasibleBranch_spec (x := x) (s := s) hℓ' hℓ hf_pow' hf_pow hk hfeas
      (hptr hfeas) (hptr_le hfeas) hB hfit hs_mem hs_n hs_k hs_in hs_out hs_pa hs_fr hs_oa hs_z hs_1
    have hbr : ∃ y, ExecWithin w
        (ram[ if zero < feasible then [ ⟪feasibleBranch⟫ ] else [ ⟪infeasibleBranch⟫ ] ] :
          Code .standard 32) s y
        ((17 * numDigits ℓ' B + 8 * numDigits ℓ B + 28) * (n * k) + 15) ∧
        Spec x y n k ℓ ts edges vals := by
      refine WP.exists_execWithin ?_
      wram_exec [hs_z, hs_feas, hfeas]
      exact WP.of_spec hfb fun y hy => ⟨by omega, hy⟩
    obtain ⟨y, hy, hspec⟩ := hbr
    exact ⟨y, (hs.seq hy).mono (by omega), hspec⟩
  · have hf_f1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
    have hf_f2 : Fits w (x.regs fr + 1 + 1) := hfit.of_le (by omega)
    have hbr : ∃ y, ExecWithin w
        (ram[ if zero < feasible then [ ⟪feasibleBranch⟫ ] else [ ⟪infeasibleBranch⟫ ] ] :
          Code .standard 32) s y 8 ∧ Spec x y n k ℓ ts edges vals := by
      refine WP.exists_execWithin ?_
      wram_exec [hs_z, hs_feas, hfeas, hs_fr, hs_1, hf_f1, hf_f2]
      unfold infeasibleBranch
      wram_exec [hs_fr, hs_z, hs_1, hf_f1, hf_f2]
      have hexp : expectedOutput (x.regs feasible) n ℓ ts edges vals = [0] := by
        simp only [expectedOutput, hfeas, ↓reduceIte]
      refine ⟨by wram_simp [hs_oa], ?_, by wram_simp [hexp, List.length_singleton], ?_⟩
      · rw [hexp, outputList_eq_iff]
        refine ⟨by
          wram_simp [hs_oa, Function.update_of_ne (show x.regs fr ≠ x.regs fr + 1 by omega),
            Function.update_self, List.length_singleton], ?_⟩
        rw [Block.holdsList_cons_iff]
        exact ⟨by wram_simp [hs_oa, Function.update_self],
          fun ⟨j, hj⟩ => by simp only [List.length_nil] at hj; omega⟩
      · wram_simp [hexp, hs_mem, List.length_singleton]
        exact ((MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
          (by omega) (by omega)).update (by omega) (by omega)
    obtain ⟨y, hy, hspec⟩ := hbr
    exact ⟨y, (hs.seq hy).mono (by omega), hspec⟩

end WriteSplitCostOutput

end Papers.arxiv_2608_30945.RAM.SplitCost
