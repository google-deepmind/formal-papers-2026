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
# Initialization pass for the word-RAM DAG program

This file defines and verifies `initLayoutCode`, which runs from `Data.init I.words` on any valid
weighted instance `I` in `O(1 + n)` instructions:

1. `setupRegsCode`: loads `n`, `k`, `m` and computes all 26 Band-0 base-address registers
   (`LayoutRegs I.n I.terminals.length I.m`), and writes the output header `mem[outBase] = n`.
2. `initTermsCode`: marks `isTerm[t_i] = 1`, `used[t_i] = 1`, and copies `remCap[i] = cap[i]` for
   `0 ≤ i < k`.
3. `initPartFwdOffCode`: initializes `part[v] = v` and computes the forward CSR offsets
   `fwdOff[v] = fwdOffset I.adj v` for `0 ≤ v ≤ n`.

All other scratch arrays (`inDeg`, `queue`, `rank`, `revOff`, `revCur`, `revEdge`, `heapSize`,
`inHeap`, `heapData`) remain untouched at `0`, and `InputMem I` is preserved.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Phase 0a: Band-0 register setup (`setupRegsCode`) -/

/-- Straight-line setup of Band-0 registers and output header `mem[outBase] = n`. -/
@[expose] def setupRegsCode : Code .standard 40 :=
  ram[
    cZero ← #0;
    cOne ← #1;
    rN ← *cOne;
    rPos ← #2;
    rK ← *rPos;
    rTermB ← #3;
    rCapB ← rTermB + rK;
    rWtB ← rCapB + rK;
    rDegB ← rWtB + rN;
    rEdgeB ← rDegB + rN;
    rOutB ← *cZero;
    rOutB ← rOutB + cOne;
    rM ← rOutB - rEdgeB;
    rPartB ← rOutB + cOne;
    rIsTermB ← rPartB + rN;
    rFwdOffB ← rIsTermB + rN;
    rStride ← rN + cOne;
    rInDegB ← rFwdOffB + rStride;
    rQueueB ← rInDegB + rN;
    rRankB ← rQueueB + rN;
    rRevOffB ← rRankB + rN;
    rRevCurB ← rRevOffB + rStride;
    rRevEdgeB ← rRevCurB + rN;
    rUsedB ← rRevEdgeB + rM;
    rRemCapB ← rUsedB + rN;
    rHeapSzB ← rRemCapB + rK;
    rInHeapB ← rHeapSzB + rK;
    rPos ← rK * rN;
    rHeapDatB ← rInHeapB + rPos;
    *rOutB ← rN
  ]

/-- `setupRegsCode` is `rand`-free. -/
theorem isRandFree_setupRegsCode : setupRegsCode.IsRandFree := by decide +kernel

/-- Postcondition verification after executing `setupRegsCode`. -/
private theorem setupRegs_post {I : WeightedInstance} (hvalid : I.IsValid)
    {x : Data 40} (hx : x.mem = (Data.init I.words : Data 40).mem) :
    let m' := Function.update x.mem (2 + 2 * I.terminals.length + 2 * I.n + I.m + 1) I.n
    InputMem I m' ∧ m' (outBase I.n I.terminals.length I.m) = I.n ∧
      ∀ a, outBase I.n I.terminals.length I.m < a → m' a = 0 := by
  intro m'
  refine ⟨(inputMem_init hvalid).of_eq_below fun a ha => ?_, ?_, fun a ha => ?_⟩
  · dsimp only [m']; rw [Function.update_of_ne (by simp only [outBase] at ha; omega), hx]
  · simp only [m', show outBase I.n I.terminals.length I.m =
      2 + 2 * I.terminals.length + 2 * I.n + I.m + 1 by simp only [outBase]; omega,
      Function.update_self]
  · dsimp only [m']; rw [Function.update_of_ne (by simp only [outBase] at ha; omega), hx]
    exact init_mem_eq_zero_of_ge_outBase hvalid (by omega)

/-- Specification of `setupRegsCode` in `30` instructions from any state whose memory matches
`Data.init I.words`. -/
theorem setupRegsCode_spec_of_mem {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w)
    {x : Data 40} (hx : x.mem = (Data.init I.words : Data 40).mem) :
    ∃ y, ExecWithin w setupRegsCode x y 30 ∧
      LayoutRegs I.n I.terminals.length I.m y ∧ InputMem I y.mem ∧
      y.mem (outBase I.n I.terminals.length I.m) = I.n ∧
      ∀ a, outBase I.n I.terminals.length I.m < a → y.mem a = 0 := by
  set n := I.n; set k := I.terminals.length; set m := I.m
  have hm0 : x.mem 0 = 2 + 2 * k + 2 * n + m := by
    rw [hx]; exact (init_mem_zero I).trans (words_length_eq hvalid)
  have hm1 : x.mem 1 = n := by rw [hx]; exact init_mem_one I
  have hm2 : x.mem 2 = k := by rw [hx]; exact init_mem_two I
  have htop := topAddr_eq n k m
  have hfit' : Fits w (topAddr n k m + 10) := hfit
  have hf : ∀ v, v ≤ topAddr n k m → Fits w v := fun v hv => hfit'.of_le (by omega)
  have hf0 := hf 0 (by omega); have hf1 := hf 1 (by omega)
  have hf2 := hf 2 (by omega); have hf3 := hf 3 (by omega)
  have hf_cap := hf (3 + k) (by omega); have hf_wt := hf (3 + k + k) (by omega)
  have hf_deg := hf (3 + k + k + n) (by omega); have hf_edge := hf (3 + k + k + n + n) (by omega)
  have hf_out := hf (2 + 2 * k + 2 * n + m + 1) (by omega)
  have hf_m := hf (2 + 2 * k + 2 * n + m + 1 - (3 + k + k + n + n)) (by omega)
  have hf_part := hf (2 + 2 * k + 2 * n + m + 1 + 1) (by omega)
  have hf_it := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n) (by omega)
  have hf_fo := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n) (by omega)
  have hf_st := hf (n + 1) (by omega)
  have hf_id := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1)) (by omega)
  have hf_q := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n) (by omega)
  have hf_rk := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n) (by omega)
  have hf_ro := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n) (by omega)
  have hf_rc := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1))
    (by omega)
  have hf_re := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1) + n)
    (by omega)
  have hf_u := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1) + n +
      (2 + 2 * k + 2 * n + m + 1 - (3 + k + k + n + n))) (by omega)
  have hf_rm := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1) + n +
      (2 + 2 * k + 2 * n + m + 1 - (3 + k + k + n + n)) + n) (by omega)
  have hf_hs := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1) + n +
      (2 + 2 * k + 2 * n + m + 1 - (3 + k + k + n + n)) + n + k) (by omega)
  have hf_ih := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1) + n +
      (2 + 2 * k + 2 * n + m + 1 - (3 + k + k + n + n)) + n + k + k) (by omega)
  have hf_kn := hf (k * n) (by omega)
  have hf_hd := hf (2 + 2 * k + 2 * n + m + 1 + 1 + n + n + (n + 1) + n + n + n + (n + 1) + n +
      (2 + 2 * k + 2 * n + m + 1 - (3 + k + k + n + n)) + n + k + k + k * n) (by omega)
  apply WP.exists_execWithin; unfold setupRegsCode
  wram_exec [hm0, hm1, hm2]
  obtain ⟨hin, hhdr, hzero⟩ := setupRegs_post hvalid hx
  refine ⟨?_, hin, hhdr, hzero⟩
  constructor <;> (
    wram_simp
    try simp only [termBase, capBase, wtBase, degBase, edgeBase, outBase, partBase, isTermBase,
      fwdOffBase, inDegBase, queueBase, rankBase, revOffBase, revCurBase, revEdgeBase, usedBase,
      remCapBase, heapSizeBase, inHeapBase, heapDataBase])
  all_goals omega

/-- Specification of `setupRegsCode` in `30` instructions from `Data.init I.words`. -/
theorem setupRegsCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) :
    ∃ y, ExecWithin w setupRegsCode (Data.init I.words) y 30 ∧
      LayoutRegs I.n I.terminals.length I.m y ∧
      InputMem I y.mem ∧
      y.mem (outBase I.n I.terminals.length I.m) = I.n ∧
      ∀ a, outBase I.n I.terminals.length I.m < a → y.mem a = 0 :=
  setupRegsCode_spec_of_mem hvalid hfit rfl

/-! ### Phase 0b: Mark terminals and copy capacities (`initTermsCode`) -/

/-- Marks `isTerm[t_i] = 1`, `used[t_i] = 1`, and copies `remCap[i] = cap[i]` for `0 ≤ i < k`. -/
@[expose] def initTermsCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    while rPos < rK do [
      rVal1 ← rTermB + rPos;
      rVal1 ← *rVal1;
      rKey1 ← rIsTermB + rVal1;
      *rKey1 ← cOne;
      rKey1 ← rUsedB + rVal1;
      *rKey1 ← cOne;
      rVal2 ← rCapB + rPos;
      rVal2 ← *rVal2;
      rKey2 ← rRemCapB + rPos;
      *rKey2 ← rVal2;
      rPos ← rPos + cOne
    ]
  ]

/-- `initTermsCode` is `rand`-free. -/
theorem isRandFree_initTermsCode : initTermsCode.IsRandFree := by decide +kernel

/-- Memory-region ordering bounds used by one iteration of `initTermsCode`. -/
private theorem initTerms_addr_bounds (n k m i : ℕ) (hi : i < k) :
    isTermBase n k m + n ≤ usedBase n k m ∧ usedBase n k m + n ≤ remCapBase n k m ∧
      outBase n k m ≤ isTermBase n k m ∧ remCapBase n k m + k ≤ topAddr n k m ∧
      capBase n k m + i < outBase n k m ∧ termBase n k m + i < outBase n k m := by
  refine ⟨by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase,
      inDegBase, fwdOffBase]; omega,
    by simp only [remCapBase]; omega, by simp only [isTermBase, partBase]; omega,
    by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase]; omega,
    by simp only [capBase, outBase]; omega, by simp only [termBase, outBase]; omega⟩

/-- One step of `initTermsCode` updates `isTerm`, `used`, `remCap`, and preserves `InputMem`. -/
private theorem initTerms_step_inv {I : WeightedInstance} {i : ℕ} {mem mem' : ℕ → ℕ}
    (hi : i < I.terminals.length) (ht_lt : I.terminals[i] < I.n)
    (hin : InputMem I mem)
    (hit : ∀ v, v < I.n → mem (isTermBase I.n I.terminals.length I.m + v) =
      if (I.terminals.take i).contains v then 1 else 0)
    (hused : ∀ v, v < I.n → mem (usedBase I.n I.terminals.length I.m + v) =
      if (I.terminals.take i).contains v then 1 else 0)
    (hrc : ∀ j, j < i → mem (remCapBase I.n I.terminals.length I.m + j) = I.capacities.getD j 0)
    (hmem : mem' = Function.update
      (Function.update
        (Function.update mem (isTermBase I.n I.terminals.length I.m + I.terminals[i]) 1)
        (usedBase I.n I.terminals.length I.m + I.terminals[i]) 1)
      (remCapBase I.n I.terminals.length I.m + i) (I.capacities.getD i 0)) :
    (∀ v, v < I.n → mem' (isTermBase I.n I.terminals.length I.m + v) =
      if (I.terminals.take (i + 1)).contains v then 1 else 0) ∧
    (∀ v, v < I.n → mem' (usedBase I.n I.terminals.length I.m + v) =
      if (I.terminals.take (i + 1)).contains v then 1 else 0) ∧
    (∀ j, j < i + 1 → mem' (remCapBase I.n I.terminals.length I.m + j) = I.capacities.getD j 0) ∧
    InputMem I mem' := by
  obtain ⟨h1, h2, h3, _, _, _⟩ := initTerms_addr_bounds I.n I.terminals.length I.m i hi
  have htake : ∀ v, (I.terminals.take (i + 1)).contains v =
      ((I.terminals.take i).contains v || (v == I.terminals[i])) := fun v => by
    simp only [List.take_succ_eq_append_getElem hi, List.contains_append, List.contains_cons,
      List.contains_nil, Bool.or_false]
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun j hj => ?_, hin.of_eq_below fun a ha => ?_⟩
  · rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), htake]
    by_cases hvt : v = I.terminals[i]
    · subst hvt; simp only [Function.update_self, beq_self_eq_true, Bool.or_true, ↓reduceIte]
    · rw [Function.update_of_ne (by omega), hit v hv]
      simp only [beq_eq_false_iff_ne.mpr hvt, Bool.or_false]
  · rw [hmem, Function.update_of_ne (by omega), htake]
    by_cases hvt : v = I.terminals[i]
    · subst hvt; simp only [Function.update_self, beq_self_eq_true, Bool.or_true, ↓reduceIte]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hused v hv]
      simp only [beq_eq_false_iff_ne.mpr hvt, Bool.or_false]
  · rw [hmem]
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hrc j (by omega)
  · rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-- Loop invariant proof for `initTermsCode`. -/
private theorem initTermsLoop_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) :
    ∀ (rem i : ℕ) (x : Data 40),
      i + rem = I.terminals.length → LayoutRegs I.n I.terminals.length I.m x →
      InputMem I x.mem → x.regs rPos = i →
      (∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
        if (I.terminals.take i).contains v then 1 else 0) →
      (∀ v, v < I.n → x.mem (usedBase I.n I.terminals.length I.m + v) =
        if (I.terminals.take i).contains v then 1 else 0) →
      (∀ j, j < i → x.mem (remCapBase I.n I.terminals.length I.m + j) = I.capacities.getD j 0) →
      ∃ y, ExecWithin w
          (ram[
            while rPos < rK do [
              rVal1 ← rTermB + rPos; rVal1 ← *rVal1; rKey1 ← rIsTermB + rVal1; *rKey1 ← cOne;
              rKey1 ← rUsedB + rVal1; *rKey1 ← cOne; rVal2 ← rCapB + rPos; rVal2 ← *rVal2;
              rKey2 ← rRemCapB + rPos; *rKey2 ← rVal2; rPos ← rPos + cOne
            ]
          ]) x y (13 * rem + 2) ∧
        (∀ v, v < I.n → y.mem (isTermBase I.n I.terminals.length I.m + v) =
          if I.terminals.contains v then 1 else 0) ∧
        (∀ v, v < I.n → y.mem (usedBase I.n I.terminals.length I.m + v) =
          if I.terminals.contains v then 1 else 0) ∧
        (∀ j, j < I.terminals.length →
          y.mem (remCapBase I.n I.terminals.length I.m + j) = I.capacities.getD j 0) ∧
        (∀ a, ¬(isTermBase I.n I.terminals.length I.m ≤ a ∧
            a < isTermBase I.n I.terminals.length I.m + I.n) →
          ¬(usedBase I.n I.terminals.length I.m ≤ a ∧
            a < usedBase I.n I.terminals.length I.m + I.n) →
          ¬(remCapBase I.n I.terminals.length I.m ≤ a ∧
            a < remCapBase I.n I.terminals.length I.m + I.terminals.length) →
          y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  intro rem; induction rem with
  | zero =>
    intro i x hik hL _ hpos hit hused hrc
    have hik' : i = I.terminals.length := by omega
    subst hik'
    have hexit : ¬ (Cond.lt rPos rK).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rK_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega),
      fun v hv => by simpa only [List.take_length] using hit v hv,
      fun v hv => by simpa only [List.take_length] using hused v hv,
      hrc, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro i x hik hL hin hpos hit hused hrc
    have hi : i < I.terminals.length := by omega
    have ht_lt : I.terminals[i] < I.n := hvalid.data.terminals_lt _ (List.getElem_mem hi)
    have htop := topAddr_eq I.n I.terminals.length I.m
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := initTerms_addr_bounds I.n I.terminals.length I.m i hi
    have hf1 : Fits w (termBase I.n I.terminals.length I.m + i) := hfit.of_le (by omega)
    have hf2 : Fits w (isTermBase I.n I.terminals.length I.m + I.terminals[i]) :=
      hfit.of_le (by omega)
    have hf3 : Fits w (usedBase I.n I.terminals.length I.m + I.terminals[i]) :=
      hfit.of_le (by omega)
    have hf4 : Fits w (capBase I.n I.terminals.length I.m + i) := hfit.of_le (by omega)
    have hf5 : Fits w (remCapBase I.n I.terminals.length I.m + i) := hfit.of_le (by omega)
    have hf6 : Fits w (i + 1) := hfit.of_le (by omega)
    have hne_c1 : capBase I.n I.terminals.length I.m + i ≠
        isTermBase I.n I.terminals.length I.m + I.terminals[i] := by omega
    have hne_c2 : capBase I.n I.terminals.length I.m + i ≠
        usedBase I.n I.terminals.length I.m + I.terminals[i] := by omega
    apply WP.exists_execWithin
    apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rK_eq]; omega)
    wram_exec [hL.regs_cOne_eq, hL.regs_rTermB_eq, hL.regs_rIsTermB_eq, hL.regs_rUsedB_eq,
      hL.regs_rCapB_eq, hL.regs_rRemCapB_eq,
      hpos, hin.term i hi, hin.cap i hi, hne_c1, hne_c2]
    apply WP.name; intro s₁ hs₁
    have hmem_s₁ : s₁.mem = Function.update (Function.update
        (Function.update x.mem (isTermBase I.n I.terminals.length I.m + I.terminals[i]) 1)
        (usedBase I.n I.terminals.length I.m + I.terminals[i]) 1)
        (remCapBase I.n I.terminals.length I.m + i) (I.capacities.getD i 0) := by
      subst hs₁; simp only [Data.set_mem, Data.write_mem]
    obtain ⟨hit1, hused1, hrc1, hin1⟩ := initTerms_step_inv hi ht_lt hin hit hused hrc hmem_s₁
    obtain ⟨y, hy_ex, hy_it, hy_used, hy_rc, hy_out, hy_reg⟩ :=
      ih (i + 1) s₁ (by omega) (hL.of_eq fun r hr => by subst hs₁; wram_simp) hin1
        (by rw [hs₁, Data.set_regs_self]) hit1 hused1 hrc1
    apply WP.of_execWithin hy_ex
    refine ⟨by omega, hy_it, hy_used, hy_rc, fun a ha1 ha2 ha3 => ?_,
      fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩
    rw [hy_out a ha1 ha2 ha3, hmem_s₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Specification of `initTermsCode` in `13 * k + 3` instructions. -/
theorem initTermsCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit0 : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) = 0)
    (hu0 : ∀ v, v < I.n → x.mem (usedBase I.n I.terminals.length I.m + v) = 0) :
    ∃ y, ExecWithin w initTermsCode x y (13 * I.terminals.length + 3) ∧
      (∀ v, v < I.n → y.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) ∧
      (∀ v, v < I.n → y.mem (usedBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) ∧
      (∀ j, j < I.terminals.length →
        y.mem (remCapBase I.n I.terminals.length I.m + j) = I.capacities.getD j 0) ∧
      (∀ a, ¬(isTermBase I.n I.terminals.length I.m ≤ a ∧
          a < isTermBase I.n I.terminals.length I.m + I.n) →
        ¬(usedBase I.n I.terminals.length I.m ≤ a ∧
          a < usedBase I.n I.terminals.length I.m + I.n) →
        ¬(remCapBase I.n I.terminals.length I.m ≤ a ∧
          a < remCapBase I.n I.terminals.length I.m + I.terminals.length) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  apply WP.exists_execWithin
  unfold initTermsCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₁ hs₁
  obtain ⟨y, hy_ex, hy_it, hy_used, hy_rc, hy_out, hy_reg⟩ :=
    initTermsLoop_spec hvalid hfit I.terminals.length 0 s₁ (by omega)
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by subst hs₁; exact hin)
      (by rw [hs₁, Data.set_regs_self])
      (fun v hv => by subst hs₁; simp only [Data.set_mem, List.take_zero, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte]; exact hit0 v hv)
      (fun v hv => by subst hs₁; simp only [Data.set_mem, List.take_zero, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte]; exact hu0 v hv)
      (fun _ hj => by omega)
  apply WP.of_execWithin hy_ex
  exact ⟨by omega, hy_it, hy_used, hy_rc, fun a ha1 ha2 ha3 =>
    (hy_out a ha1 ha2 ha3).trans (by subst hs₁; rfl),
    fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩

/-! ### Phase 0c: Initialize `part[v] = v` and forward CSR offsets `fwdOff` -/

/-- Initializes `part[v] = v` (`0 ≤ v < n`) and computes `fwdOff[v] = fwdOffset I.adj v`
(`0 ≤ v ≤ n`). -/
@[expose] def initPartFwdOffCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    rBest ← cZero;
    while rPos < rN do [
      rVal1 ← rPartB + rPos;
      *rVal1 ← rPos;
      rVal2 ← rFwdOffB + rPos;
      *rVal2 ← rBest;
      rKey1 ← rDegB + rPos;
      rKey1 ← *rKey1;
      rBest ← rBest + rKey1;
      rPos ← rPos + cOne
    ];
    rVal2 ← rFwdOffB + rN;
    *rVal2 ← rBest
  ]

/-- `initPartFwdOffCode` is `rand`-free. -/
theorem isRandFree_initPartFwdOffCode : initPartFwdOffCode.IsRandFree := by decide +kernel

/-- Memory-region bounds and post-step invariants for one iteration of `initPartFwdOffCode`. -/
private theorem initPartFwdOff_step_inv {I : WeightedInstance} {v : ℕ} {mem mem' : ℕ → ℕ}
    (hv : v < I.n) (hin : InputMem I mem)
    (hpart : ∀ u, u < v → mem (partBase I.n I.terminals.length I.m + u) = u)
    (hfo : ∀ u, u < v → mem (fwdOffBase I.n I.terminals.length I.m + u) = fwdOffset I.adj u)
    (hmem : mem' = Function.update
      (Function.update mem (partBase I.n I.terminals.length I.m + v) v)
      (fwdOffBase I.n I.terminals.length I.m + v) (fwdOffset I.adj v)) :
    (∀ u, u < v + 1 → mem' (partBase I.n I.terminals.length I.m + u) = u) ∧
    (∀ u, u < v + 1 → mem' (fwdOffBase I.n I.terminals.length I.m + u) = fwdOffset I.adj u) ∧
    InputMem I mem' := by
  have hdisj : partBase I.n I.terminals.length I.m + I.n ≤
      fwdOffBase I.n I.terminals.length I.m := by simp only [fwdOffBase, isTermBase]; omega
  have hdisj_out : outBase I.n I.terminals.length I.m <
      partBase I.n I.terminals.length I.m := by simp only [partBase]; omega
  refine ⟨fun u hu => ?_, fun u hu => ?_, hin.of_eq_below fun a ha => ?_⟩
  · rw [hmem, Function.update_of_ne (by omega)]
    by_cases huv : u = v
    · subst huv; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hpart u (by omega)
  · rw [hmem]
    by_cases huv : u = v
    · subst huv; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfo u (by omega)
  · rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Word-size and disjointness bounds for one iteration of `initPartFwdOffLoop`. -/
private theorem initPartFwdOff_bounds {I : WeightedInstance} {w v : ℕ}
    (hfit : FitsEnvelope I w) (hv : v < I.n) :
    fwdOffset I.adj (v + 1) = fwdOffset I.adj v + I.adj[v].length ∧
    Fits w (partBase I.n I.terminals.length I.m + v) ∧
    Fits w (fwdOffBase I.n I.terminals.length I.m + v) ∧
    Fits w (degBase I.n I.terminals.length I.m + v) ∧
    Fits w (fwdOffset I.adj v + I.adj[v].length) ∧
    Fits w (v + 1) ∧
    degBase I.n I.terminals.length I.m + v ≠ partBase I.n I.terminals.length I.m + v ∧
    degBase I.n I.terminals.length I.m + v ≠ fwdOffBase I.n I.terminals.length I.m + v := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hfo_succ := fwdOffset_succ hv
  have hfo_le : fwdOffset I.adj (v + 1) ≤ I.m := by
    have h1 := fwdOffset_mono I.adj (by omega : v + 1 ≤ I.n); rw [fwdOffset_length] at h1; exact h1
  have hdisj : partBase I.n I.terminals.length I.m + I.n ≤
      fwdOffBase I.n I.terminals.length I.m := by simp only [fwdOffBase, isTermBase]; omega
  have hdisj_out : outBase I.n I.terminals.length I.m <
      partBase I.n I.terminals.length I.m := by simp only [partBase]; omega
  have hdeg_lt : degBase I.n I.terminals.length I.m + v <
      outBase I.n I.terminals.length I.m := by simp only [degBase, outBase]; omega
  have hfo_top : fwdOffBase I.n I.terminals.length I.m + (I.n + 1) ≤
      topAddr I.n I.terminals.length I.m := by
    simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase,
      revEdgeBase, revCurBase, revOffBase, rankBase, queueBase, inDegBase]; omega
  exact ⟨hfo_succ, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), by omega, by omega⟩

/-- Loop invariant proof for `initPartFwdOffCode`. -/
private theorem initPartFwdOffLoop_spec {I : WeightedInstance} {w : ℕ}
    (hfit : FitsEnvelope I w) :
    ∀ (rem v : ℕ) (x : Data 40),
      v + rem = I.n → LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      x.regs rPos = v → x.regs rBest = fwdOffset I.adj v →
      (∀ u, u < v → x.mem (partBase I.n I.terminals.length I.m + u) = u) →
      (∀ u, u < v → x.mem (fwdOffBase I.n I.terminals.length I.m + u) = fwdOffset I.adj u) →
      ∃ y, ExecWithin w
          (ram[
            while rPos < rN do [
              rVal1 ← rPartB + rPos; *rVal1 ← rPos; rVal2 ← rFwdOffB + rPos; *rVal2 ← rBest;
              rKey1 ← rDegB + rPos; rKey1 ← *rKey1; rBest ← rBest + rKey1; rPos ← rPos + cOne
            ]
          ]) x y (10 * rem + 2) ∧
        y.regs rBest = I.m ∧
        (∀ u, u < I.n → y.mem (partBase I.n I.terminals.length I.m + u) = u) ∧
        (∀ u, u < I.n → y.mem (fwdOffBase I.n I.terminals.length I.m + u) = fwdOffset I.adj u) ∧
        (∀ a, ¬(partBase I.n I.terminals.length I.m ≤ a ∧
            a < partBase I.n I.terminals.length I.m + I.n) →
          ¬(fwdOffBase I.n I.terminals.length I.m ≤ a ∧
            a < fwdOffBase I.n I.terminals.length I.m + I.n) → y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  intro rem; induction rem with
  | zero =>
    intro v x hvn hL _ hpos hbest hpart hfo
    have hvn' : v = I.n := by omega
    subst hvn'
    have hexit : ¬ (Cond.lt rPos rN).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega),
      hbest.trans (fwdOffset_length I.adj), hpart, hfo,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro v x hvn hL hin hpos hbest hpart hfo
    have hv : v < I.n := by omega
    obtain ⟨hfo_succ, hf1, hf2, hf3, hf4, hf5, hne_d1, hne_d2⟩ := initPartFwdOff_bounds hfit hv
    apply WP.exists_execWithin
    apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
    wram_exec [hL.regs_cOne_eq, hL.regs_rPartB_eq, hL.regs_rFwdOffB_eq, hL.regs_rDegB_eq, hpos,
      hbest, hin.deg v hv,
      hne_d1, hne_d2]
    apply WP.name; intro s₁ hs₁
    have hmem_s₁ : s₁.mem = Function.update
        (Function.update x.mem (partBase I.n I.terminals.length I.m + v) v)
        (fwdOffBase I.n I.terminals.length I.m + v) (fwdOffset I.adj v) := by
      subst hs₁; simp only [Data.set_mem, Data.write_mem]
    obtain ⟨hpart1, hfo1, hin1⟩ := initPartFwdOff_step_inv hv hin hpart hfo hmem_s₁
    obtain ⟨y, hy_ex, hy_best, hy_part, hy_fo, hy_out, hy_reg⟩ :=
      ih (v + 1) s₁ (by omega) (hL.of_eq fun r hr => by subst hs₁; wram_simp) hin1
        (by rw [hs₁, Data.set_regs_self])
        (by subst hs₁; wram_simp; exact hfo_succ.symm) hpart1 hfo1
    apply WP.of_execWithin hy_ex
    refine ⟨by omega, hy_best, hy_part, hy_fo, fun a ha1 ha2 => ?_,
      fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩
    rw [hy_out a ha1 ha2, hmem_s₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-- Specification of `initPartFwdOffCode` in `10 * n + 6` instructions. -/
theorem initPartFwdOffCode_spec {I : WeightedInstance} {w : ℕ}
    (hfit : FitsEnvelope I w) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem) :
    ∃ y, ExecWithin w initPartFwdOffCode x y (10 * I.n + 6) ∧
      (∀ u, u < I.n → y.mem (partBase I.n I.terminals.length I.m + u) = u) ∧
      (∀ u, u ≤ I.n → y.mem (fwdOffBase I.n I.terminals.length I.m + u) = fwdOffset I.adj u) ∧
      (∀ a, ¬(partBase I.n I.terminals.length I.m ≤ a ∧
          a < partBase I.n I.terminals.length I.m + I.n) →
        ¬(fwdOffBase I.n I.terminals.length I.m ≤ a ∧
          a < fwdOffBase I.n I.terminals.length I.m + (I.n + 1)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hf_end : Fits w (fwdOffBase I.n I.terminals.length I.m + I.n) :=
    hfit.of_le (by simp only [fwdOffBase, isTermBase, partBase, outBase]; omega)
  have hdisj : partBase I.n I.terminals.length I.m + I.n ≤
      fwdOffBase I.n I.terminals.length I.m := by simp only [fwdOffBase, isTermBase]; omega
  apply WP.exists_execWithin
  unfold initPartFwdOffCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₁ hs₁
  obtain ⟨s₂, hs₂_ex, hs₂_best, hs₂_part, hs₂_fo, hs₂_out, hs₂_reg⟩ :=
    initPartFwdOffLoop_spec hfit I.n 0 s₁ (by omega)
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by subst hs₁; exact hin)
      (by subst hs₁; wram_simp)
      (by rw [hs₁, Data.set_regs_self]; exact (fwdOffset_zero I.adj).symm)
      (fun _ hu => by omega) (fun _ hu => by omega)
  have hs₂_L := hL.of_eq fun r hr => (hs₂_reg r (by omega)).trans (by subst hs₁; wram_simp)
  apply WP.of_execWithin hs₂_ex
  wram_exec [hs₂_L.regs_rFwdOffB_eq, hs₂_L.regs_rN_eq, hs₂_best]
  refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
  · intro u hu
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hs₂_part u hu
  · intro u hu
    simp only [Data.set_mem, Data.write_mem]
    by_cases hun : u = I.n
    · subst hun; rw [Function.update_self]; exact (fwdOffset_length I.adj).symm
    · rw [Function.update_of_ne (by omega)]; exact hs₂_fo u (by omega)
  · intro a ha1 ha2
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact (hs₂_out a ha1 (by omega)).trans (by subst hs₁; rfl)
  · wram_simp
    exact (hs₂_reg r hr).trans (by subst hs₁; wram_simp)

/-! ### Combined initialization pass (`initLayoutCode`) -/

/-- Complete initialization: Band-0 setup, terminal marks & capacities, `part`, and `fwdOff`. -/
@[expose] def initLayoutCode : Code .standard 40 :=
  setupRegsCode.seq (initTermsCode.seq initPartFwdOffCode)

/-- `initLayoutCode` is `rand`-free. -/
theorem isRandFree_initLayoutCode : initLayoutCode.IsRandFree := by decide +kernel

/-- Postcondition bundle of `initLayoutCode`. -/
structure InitState (I : WeightedInstance) (y : Data 40) : Prop where
  /-- Band-0 registers match `(n, k, m)`. -/
  layout : LayoutRegs I.n I.terminals.length I.m y
  /-- Read-only input memory is preserved. -/
  input : InputMem I y.mem
  /-- Output header holds `n`. -/
  out_header : y.mem (outBase I.n I.terminals.length I.m) = I.n
  /-- `part[v] = v` for `0 ≤ v < n`. -/
  part : ∀ v, v < I.n → y.mem (partBase I.n I.terminals.length I.m + v) = v
  /-- `isTerm[v] = 1` iff `v ∈ I.terminals`. -/
  is_term : ∀ v, v < I.n → y.mem (isTermBase I.n I.terminals.length I.m + v) =
    if I.terminals.contains v then 1 else 0
  /-- `fwdOff[v] = fwdOffset I.adj v` for `0 ≤ v ≤ n`. -/
  fwd_off : ∀ v, v ≤ I.n → y.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v
  /-- `used[v] = 1` iff `v ∈ I.terminals`. -/
  used : ∀ v, v < I.n → y.mem (usedBase I.n I.terminals.length I.m + v) =
    if I.terminals.contains v then 1 else 0
  /-- `remCap[i] = I.capacities.getD i 0` for `0 ≤ i < k`. -/
  rem_cap : ∀ i, i < I.terminals.length →
    y.mem (remCapBase I.n I.terminals.length I.m + i) = I.capacities.getD i 0
  /-- Scratch arrays `inDeg .. revEdge` are all `0`. -/
  zero_mid : ∀ a, inDegBase I.n I.terminals.length I.m ≤ a →
    a < usedBase I.n I.terminals.length I.m → y.mem a = 0
  /-- Heap arrays `heapSize`, `inHeap`, `heapData` and everything above are all `0`. -/
  zero_high : ∀ a, heapSizeBase I.n I.terminals.length I.m ≤ a → y.mem a = 0

/-- Region-ordering inequalities showing `part`, `isTerm`, `fwdOff`, `inDeg..rev_edge`, `used`,
`remCap`, and `heapSize` are disjoint in order. -/
private theorem initLayout_region_order (n k m : ℕ) :
    outBase n k m < partBase n k m ∧ partBase n k m + n ≤ isTermBase n k m ∧
      isTermBase n k m + n ≤ fwdOffBase n k m ∧
      fwdOffBase n k m + (n + 1) ≤ inDegBase n k m ∧
      inDegBase n k m ≤ usedBase n k m ∧ usedBase n k m + n ≤ remCapBase n k m ∧
      remCapBase n k m + k ≤ heapSizeBase n k m := by
  refine ⟨by simp only [partBase]; omega, by simp only [isTermBase]; omega,
    by simp only [fwdOffBase]; omega, by simp only [inDegBase]; omega,
    by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase]; omega,
    by simp only [remCapBase]; omega, by simp only [heapSizeBase]; omega⟩

/-- Assembling `InitState I y` from the postconditions of the three initialization phases. -/
private theorem initLayout_assemble {I : WeightedInstance} {s₁ s₂ y : Data 40}
    (hs₁_hdr : s₁.mem (outBase I.n I.terminals.length I.m) = I.n)
    (hs₁_zero : ∀ a, outBase I.n I.terminals.length I.m < a → s₁.mem a = 0)
    (hs₂_it : ∀ v, v < I.n → s₂.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hs₂_u : ∀ v, v < I.n → s₂.mem (usedBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hs₂_rc : ∀ i, i < I.terminals.length →
      s₂.mem (remCapBase I.n I.terminals.length I.m + i) = I.capacities.getD i 0)
    (hs₂_out : ∀ a, ¬(isTermBase I.n I.terminals.length I.m ≤ a ∧
        a < isTermBase I.n I.terminals.length I.m + I.n) →
      ¬(usedBase I.n I.terminals.length I.m ≤ a ∧ a < usedBase I.n I.terminals.length I.m + I.n) →
      ¬(remCapBase I.n I.terminals.length I.m ≤ a ∧
        a < remCapBase I.n I.terminals.length I.m + I.terminals.length) → s₂.mem a = s₁.mem a)
    (hy_L : LayoutRegs I.n I.terminals.length I.m y) (hy_in : InputMem I y.mem)
    (hy_part : ∀ u, u < I.n → y.mem (partBase I.n I.terminals.length I.m + u) = u)
    (hy_fo : ∀ u, u ≤ I.n → y.mem (fwdOffBase I.n I.terminals.length I.m + u) = fwdOffset I.adj u)
    (hy_out : ∀ a, ¬(partBase I.n I.terminals.length I.m ≤ a ∧
        a < partBase I.n I.terminals.length I.m + I.n) →
      ¬(fwdOffBase I.n I.terminals.length I.m ≤ a ∧
        a < fwdOffBase I.n I.terminals.length I.m + (I.n + 1)) → y.mem a = s₂.mem a) :
    InitState I y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := initLayout_region_order I.n I.terminals.length I.m
  refine ⟨hy_L, hy_in, ?_, hy_part, ?_, hy_fo, ?_, ?_, ?_, ?_⟩
  · rw [hy_out _ (by omega) (by omega), hs₂_out _ (by omega) (by omega) (by omega)]; exact hs₁_hdr
  · intro v hv; rw [hy_out _ (by omega) (by omega)]; exact hs₂_it v hv
  · intro v hv; rw [hy_out _ (by omega) (by omega)]; exact hs₂_u v hv
  · intro i hi; rw [hy_out _ (by omega) (by omega)]; exact hs₂_rc i hi
  · intro a ha1 ha2
    rw [hy_out a (by omega) (by omega), hs₂_out a (by omega) (by omega) (by omega)]
    exact hs₁_zero a (by omega)
  · intro a ha
    rw [hy_out a (by omega) (by omega), hs₂_out a (by omega) (by omega) (by omega)]
    exact hs₁_zero a (by omega)

/-- Specification of `initLayoutCode` in `23 * n + 39` instructions from any state whose memory
matches `Data.init I.words`. -/
theorem initLayoutCode_spec_of_mem {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w)
    {x : Data 40} (hx : x.mem = (Data.init I.words : Data 40).mem) :
    ∃ y, ExecWithin w initLayoutCode x y (23 * I.n + 39) ∧
      InitState I y := by
  have hk_le : I.terminals.length ≤ I.n := terminals_length_le_n hvalid
  obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := initLayout_region_order I.n I.terminals.length I.m
  obtain ⟨s₁, hs₁_ex, hs₁_L, hs₁_in, hs₁_hdr, hs₁_zero⟩ :=
    setupRegsCode_spec_of_mem hvalid hfit hx
  obtain ⟨s₂, hs₂_ex, hs₂_it, hs₂_u, hs₂_rc, hs₂_out, hs₂_reg⟩ :=
    initTermsCode_spec hvalid hfit hs₁_L hs₁_in
      (fun v _ => hs₁_zero _ (by omega)) (fun v _ => hs₁_zero _ (by omega))
  have hs₂_L := hs₁_L.of_eq fun r hr => hs₂_reg r (by omega)
  have hs₂_in : InputMem I s₂.mem := hs₁_in.of_eq_below fun a ha =>
    hs₂_out a (by omega) (by omega) (by omega)
  obtain ⟨y, hy_ex, hy_part, hy_fo, hy_out, hy_reg⟩ :=
    initPartFwdOffCode_spec hfit hs₂_L hs₂_in
  have hy_L := hs₂_L.of_eq fun r hr => hy_reg r (by omega)
  have hy_in : InputMem I y.mem := hs₂_in.of_eq_below fun a ha => hy_out a (by omega) (by omega)
  exact ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono (by omega),
    initLayout_assemble hs₁_hdr hs₁_zero hs₂_it hs₂_u hs₂_rc hs₂_out hy_L hy_in hy_part hy_fo
      hy_out⟩

/-- Specification of `initLayoutCode` in `23 * n + 39` instructions from `Data.init I.words`. -/
theorem initLayoutCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) :
    ∃ y, ExecWithin w initLayoutCode (Data.init I.words) y (23 * I.n + 39) ∧
      InitState I y :=
  initLayoutCode_spec_of_mem hvalid hfit rfl

end Papers.arxiv_2608_30945.DAGProgram

end
