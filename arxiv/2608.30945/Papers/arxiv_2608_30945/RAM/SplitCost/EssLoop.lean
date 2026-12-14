/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Essential.Routine
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Computing essential-terminal CSR tables for all non-terminals

This file implements two word-RAM routines used by Proposition 3.6:

1. `PackEssCSR`: given an array `ptrArr[0 .. |ps| - 1]` of pointers to length-prefixed
   essential-terminal lists `ess ps[i]`, copies them contiguously into CSR format
   (`essOff`, `essTgt`) satisfying `HoldsEssCSR`, in `11 * |ps| + 9 * essTotal ps ess + 11` steps.
   Unlike `RAM.IO.BuildGraph`/`BuildOffsets` (which expect contiguous degree and target arrays from
   input), `PackEssCSR` dereferences scattered pointer-addressed lists returned by
   `essentialRoutineCode`.
2. `ComputeEssCSR F`: loops over every non-terminal `v ∈ ps`, calls `essentialRoutineCode F`
   (`RAM/Essential/Routine.lean`) on a held graph `HoldsGraph`, records each returned list pointer
   in `ptrArr`, and finishes with `PackEssCSR` to produce `HoldsEssCSR` for an essential-terminal
   assignment `ess` characterizing `IsEssential`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure CSR helper lemmas -/

/-- For every `i < ps.length`, `essOffset ps ess (i + 1) = essOffset ps ess i + (ess ps[i]).length`.
-/
private theorem essOffset_succ_get {ps : List ℕ} {ess : ℕ → List ℕ} {i : ℕ} (hi : i < ps.length) :
    essOffset ps ess (i + 1) = essOffset ps ess i + (ess ps[i]).length := by
  unfold essOffset
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- Total essential entries is bounded by `ps.length * k` when every list has length `≤ k`. -/
theorem essTotal_le_mul {ps : List ℕ} {ess : ℕ → List ℕ} {k : ℕ}
    (hlen : ∀ v ∈ ps, (ess v).length ≤ k) :
    essTotal ps ess ≤ ps.length * k := by
  induction ps with
  | nil => simp only [essTotal, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, le_rfl]
  | cons v vs ih =>
    simp only [essTotal, List.map_cons, List.sum_cons, List.length_cons]
    have hv : (ess v).length ≤ k := hlen v (List.mem_cons_self)
    have hvs : (vs.map fun v => (ess v).length).sum ≤ vs.length * k :=
      ih fun u hu => hlen u (List.mem_cons_of_mem v hu)
    have hmul : (vs.length + 1) * k = vs.length * k + k := Nat.succ_mul vs.length k
    omega

/-- Decompose any index `e < essTotal ps ess` as `essOffset ps ess i + j`. -/
private theorem decomp_essTotal {ps : List ℕ} {ess : ℕ → List ℕ} :
    ∀ {e : ℕ}, e < essTotal ps ess →
      ∃ i j, ∃ hi : i < ps.length, j < (ess ps[i]).length ∧ e = essOffset ps ess i + j := by
  induction ps with
  | nil => intro e he; simp only [essTotal, List.map_nil, List.sum_nil] at he; omega
  | cons v vs ih =>
    intro e he
    simp only [essTotal, List.map_cons, List.sum_cons] at he
    by_cases hlt : e < (ess v).length
    · exact ⟨0, e, Nat.zero_lt_succ _, hlt, by simp only [essOffset_zero, zero_add]⟩
    · obtain ⟨i, j, hi, hj, heq⟩ := ih (e := e - (ess v).length) (by unfold essTotal; omega)
      refine ⟨i + 1, j, Nat.succ_lt_succ hi, hj, ?_⟩
      simp only [essOffset, List.take_succ_cons, List.map_cons, List.sum_cons]
      unfold essOffset at heq
      omega

/-! ## `PackEssCSR`: concatenate length-prefixed lists into CSR format -/

namespace PackEssCSR

/-- Input: non-terminal count `|ps|` (preserved). -/
abbrev psLen : Fin 14 := 0
/-- Input: pointer array `ptrArr[0 .. |ps| - 1]` (preserved). -/
abbrev ptrArr : Fin 14 := 1
/-- Input/output: memory frontier `fr`. -/
abbrev fr : Fin 14 := 2
/-- Output: CSR offset array base `essOff` (`|ps| + 1` words). -/
abbrev essOff : Fin 14 := 3
/-- Output: CSR target array base `essTgt` (`essTotal ps ess` words). -/
abbrev essTgt : Fin 14 := 4
/-- Scratch: constant `1`. -/
abbrev one : Fin 14 := 5
/-- Scratch: outer loop index `i`. -/
abbrev iReg : Fin 14 := 6
/-- Scratch: running total `essOffset ps ess i`. -/
abbrev total : Fin 14 := 7
/-- Scratch: current list base pointer `p = ptrArr[i]`. -/
abbrev pReg : Fin 14 := 8
/-- Scratch: current list length `len = *p`. -/
abbrev lenReg : Fin 14 := 9
/-- Scratch: inner loop index `j`. -/
abbrev jReg : Fin 14 := 10
/-- Scratch: source address. -/
abbrev addr1 : Fin 14 := 11
/-- Scratch: destination address. -/
abbrev addr2 : Fin 14 := 12
/-- Scratch: copied terminal value. -/
abbrev val : Fin 14 := 13

/-- Inner loop body: copy `*(pReg + 1 + jReg)` to `*(essTgt + total)` and increment counters. -/
@[expose] def innerBody : Code .standard 14 := ram[
  addr1 ← pReg + one;
  addr1 ← addr1 + jReg;
  val ← *addr1;
  addr2 ← essTgt + total;
  *addr2 ← val;
  total ← total + one;
  jReg ← jReg + one ]

/-- Outer loop body: write `essOff[i] = total` and copy `*(ptrArr[i])` into `essTgt`. -/
@[expose] def outerBody : Code .standard 14 := ram[
  addr1 ← essOff + iReg;
  *addr1 ← total;
  addr1 ← ptrArr + iReg;
  pReg ← *addr1;
  lenReg ← *pReg;
  jReg ← #0;
  while jReg < lenReg do [ ⟪innerBody⟫ ];
  iReg ← iReg + one ]

/-- Complete `PackEssCSR` program. -/
@[expose] def program : Code .standard 14 := ram[
  one ← #1;
  essOff ← fr;
  essTgt ← fr + psLen;
  essTgt ← essTgt + one;
  total ← #0;
  iReg ← #0;
  while iReg < psLen do [ ⟪outerBody⟫ ];
  addr1 ← essOff + psLen;
  *addr1 ← total;
  fr ← essTgt + total ]

/-- `PackEssCSR.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `PackEssCSR.program`. -/
structure Spec (x y : Data 14) (ps : List ℕ) (ess : ℕ → List ℕ) : Prop where
  /-- `psLen` is preserved. -/
  psLen_eq : y.regs psLen = x.regs psLen
  /-- `ptrArr` is preserved. -/
  ptrArr_eq : y.regs ptrArr = x.regs ptrArr
  /-- `essOff` starts at the initial frontier `fr`. -/
  essOff_eq : y.regs essOff = x.regs fr
  /-- `essTgt` starts right after the `|ps| + 1` offset entries. -/
  essTgt_eq : y.regs essTgt = x.regs fr + ps.length + 1
  /-- Frontier advances past both `essOff` and `essTgt`. -/
  fr_eq : y.regs fr = x.regs fr + ps.length + 1 + essTotal ps ess
  /-- Offsets match `essOffset ps ess i` for `i ≤ ps.length`. -/
  off_eq : ∀ i, i ≤ ps.length → y.mem (x.regs fr + i) = essOffset ps ess i
  /-- Targets match `(ess ps[i])[j]` at `essTgt + essOffset ps ess i + j`. -/
  tgt_eq : ∀ (i : ℕ) (hi : i < ps.length) (j : ℕ) (hj : j < (ess ps[i]).length),
    y.mem (x.regs fr + ps.length + 1 + essOffset ps ess i + j) = (ess ps[i])[j]
  /-- Memory outside `[fr, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + ps.length + 1 + essTotal ps ess)

private structure InnerInv (pArr f₀ i₀ p₀ : ℕ) (ps : List ℕ) (ess : ℕ → List ℕ)
    (m₀ : ℕ → ℕ) (hi₀ : i₀ < ps.length) (j : ℕ) (s : Data 14) : Prop where
  psLen_eq : s.regs psLen = ps.length
  ptrArr_eq : s.regs ptrArr = pArr
  essOff_eq : s.regs essOff = f₀
  essTgt_eq : s.regs essTgt = f₀ + ps.length + 1
  one_eq : s.regs one = 1
  iReg_eq : s.regs iReg = i₀
  pReg_eq : s.regs pReg = p₀
  lenReg_eq : s.regs lenReg = (ess ps[i₀]).length
  total_eq : s.regs total = essOffset ps ess i₀ + j
  off_eq : ∀ i, i ≤ i₀ → s.mem (f₀ + i) = essOffset ps ess i
  tgt_prev : ∀ (i : ℕ) (hi : i < i₀) (k : ℕ) (hk : k < (ess ps[i]).length),
    s.mem (f₀ + ps.length + 1 + essOffset ps ess i + k) = (ess ps[i])[k]
  tgt_cur : ∀ (k : ℕ), k < j → (hk : k < (ess ps[i₀]).length) →
    s.mem (f₀ + ps.length + 1 + essOffset ps ess i₀ + k) = (ess ps[i₀])[k]
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + ps.length + 1 + essTotal ps ess)

private structure OuterInv (pArr f₀ : ℕ) (ps : List ℕ) (ess : ℕ → List ℕ)
    (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 14) : Prop where
  psLen_eq : s.regs psLen = ps.length
  ptrArr_eq : s.regs ptrArr = pArr
  essOff_eq : s.regs essOff = f₀
  essTgt_eq : s.regs essTgt = f₀ + ps.length + 1
  one_eq : s.regs one = 1
  iReg_eq : s.regs iReg = i
  total_eq : s.regs total = essOffset ps ess i
  off_eq : ∀ i', i' < i → s.mem (f₀ + i') = essOffset ps ess i'
  tgt_eq : ∀ (i' : ℕ), i' < i → ∀ (hi_len : i' < ps.length)
      (k : ℕ) (hk : k < (ess ps[i']).length),
    s.mem (f₀ + ps.length + 1 + essOffset ps ess i' + k) = (ess ps[i'])[k]
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + ps.length + 1 + essTotal ps ess)

/-- Helper: one iteration of `PackEssCSR.innerBody` copies one element from `ess ps[i₀]` into
`essTgt`. -/
private theorem exec_innerBody {w pArr f₀ i₀ p₀ : ℕ} {ps : List ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {hi₀ : i₀ < ps.length}
    (hp_le : p₀ + 1 + (ess ps[i₀]).length ≤ f₀)
    (hp_holds : Block.HoldsList (p₀ + 1) (ess ps[i₀]) m₀)
    (hlt_tot : essOffset ps ess i₀ + (ess ps[i₀]).length ≤ essTotal ps ess)
    (hfit : Fits w (f₀ + ps.length + 1 + essTotal ps ess)) {u : Data 14}
    (hu : InnerInv pArr f₀ i₀ p₀ ps ess m₀ hi₀ (u.regs jReg) u)
    (hlt : u.regs jReg < (ess ps[i₀]).length) :
    ∃ z, ExecWithin w innerBody u z 7 ∧
      InnerInv pArr f₀ i₀ p₀ ps ess m₀ hi₀ (u.regs jReg + 1) z ∧ z.regs jReg = u.regs jReg + 1 := by
  have hf_p1 : Fits w (p₀ + 1) := hfit.of_le (by omega)
  have hf_src : Fits w (p₀ + 1 + u.regs jReg) := hfit.of_le (by omega)
  have hf_dst : Fits w (f₀ + ps.length + 1 + (essOffset ps ess i₀ + u.regs jReg)) :=
    hfit.of_le (by omega)
  have hf_tot1 : Fits w (essOffset ps ess i₀ + u.regs jReg + 1) := hfit.of_le (by omega)
  have hf_j1 : Fits w (u.regs jReg + 1) := hfit.of_le (by omega)
  have hsrc : u.mem (p₀ + 1 + u.regs jReg) = (ess ps[i₀])[u.regs jReg] := by
    rw [hu.frame.eq_of_lt (by omega)]; exact hp_holds.get (u.regs jReg) hlt
  refine WP.exists_execWithin ?_
  unfold innerBody
  wram_exec [hu.pReg_eq, hu.one_eq, hu.essTgt_eq, hu.total_eq, hf_p1, hf_src, hsrc,
    hf_dst, hf_tot1, hf_j1]
  refine ⟨⟨by wram_simp [hu.psLen_eq], by wram_simp [hu.ptrArr_eq],
    by wram_simp [hu.essOff_eq], by wram_simp [hu.essTgt_eq], by wram_simp [hu.one_eq],
    by wram_simp [hu.iReg_eq], by wram_simp [hu.pReg_eq], by wram_simp [hu.lenReg_eq],
    by wram_simp [hu.total_eq]; omega, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · intro i hi; simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]; exact hu.off_eq i hi
  · intro i hi k hk
    have hlt_off : essOffset ps ess i + k < essOffset ps ess i₀ := by
      have h1 := essOffset_succ_get (ps := ps) (ess := ess) (i := i) (by omega)
      have h2 := essOffset_mono ps ess (i := i + 1) (j := i₀) (by omega)
      omega
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]; exact hu.tgt_prev i hi k hk
  · intro k hk hkl; simp only [Data.set_mem, Data.write_mem]
    by_cases hkj : k = u.regs jReg
    · subst hkj; simp only [Nat.add_assoc, Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hu.tgt_cur k (by omega) hkl
  · simp only [Data.set_mem, Data.write_mem]; exact hu.frame.update (by omega) (by omega)

/-- One iteration of `PackEssCSR.outerBody` takes at most `9 * (ess ps[i₀]).length + 9` steps. -/
private theorem exec_outerBody {w pArr f₀ i₀ : ℕ} {ps : List ℕ} {ess : ℕ → List ℕ} {m₀ : ℕ → ℕ}
    (hptr_le : pArr + ps.length ≤ f₀)
    (hlists : ∀ (i : ℕ) (hi : i < ps.length),
      outputList m₀ (m₀ (pArr + i)) = ess ps[i] ∧
      m₀ (pArr + i) + 1 + (ess ps[i]).length ≤ f₀)
    (hfit : Fits w (f₀ + ps.length + 1 + essTotal ps ess))
    (hi₀ : i₀ < ps.length) {s : Data 14}
    (hinv : OuterInv pArr f₀ ps ess m₀ i₀ s) :
    ∃ s', ExecWithin w outerBody s s' (9 * (ess ps[i₀]).length + 9) ∧
      OuterInv pArr f₀ ps ess m₀ (i₀ + 1) s' := by
  have hlt_tot : essOffset ps ess i₀ + (ess ps[i₀]).length ≤ essTotal ps ess := by
    rw [← essOffset_succ_get hi₀]; exact essOffset_le_essTotal ps ess (i₀ + 1)
  obtain ⟨hlist, hp_le⟩ := hlists i₀ hi₀
  have hpair := outputList_eq_iff.mp hlist
  set p₀ := m₀ (pArr + i₀)
  have hp_mem : s.mem (pArr + i₀) = p₀ := hinv.frame.eq_of_lt (by omega)
  have hlen_mem : s.mem p₀ = (ess ps[i₀]).length := by
    rw [hinv.frame.eq_of_lt (by omega)]; exact hpair.left
  have hf_off : Fits w (f₀ + i₀) := hfit.of_le (by omega)
  have hf_ptr : Fits w (pArr + i₀) := hfit.of_le (by omega)
  have hf_i1 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold outerBody
  wram_exec [hinv.essOff_eq, hinv.iReg_eq, hinv.total_eq, hinv.ptrArr_eq, hf_off, hf_ptr,
    Function.update_of_ne (by omega : pArr + i₀ ≠ f₀ + i₀), hp_mem,
    Function.update_of_ne (by omega : p₀ ≠ f₀ + i₀), hlen_mem]
  refine WP.name fun t ht => ?_
  have hinner := ExecWithin.loop_count (w := w) (N := (ess ps[i₀]).length) (T := 7)
    (x := t) (index := jReg) (limit := lenReg) (body := innerBody)
    (InnerInv pArr f₀ i₀ p₀ ps ess m₀ hi₀) (fun _ h => h.lenReg_eq)
    (fun _ hu hlt => exec_innerBody hp_le hpair.right hlt_tot hfit hu hlt)
    (by rw [ht]; wram_simp; exact Nat.zero_le _)
    (by
      rw [ht]
      refine ⟨by wram_simp [hinv.psLen_eq], by wram_simp [hinv.ptrArr_eq],
        by wram_simp [hinv.essOff_eq], by wram_simp [hinv.essTgt_eq], by wram_simp [hinv.one_eq],
        by wram_simp [hinv.iReg_eq], by wram_simp, by wram_simp, by wram_simp [hinv.total_eq],
        ?_, ?_, fun _ hk => by wram_simp at hk, ?_⟩
      · intro i hi; simp only [Data.set_mem, Data.write_mem]
        by_cases hii : i = i₀
        · subst hii; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hinv.off_eq i (by omega)
      · intro i hi k hk; simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]; exact hinv.tgt_eq i hi (by omega) k hk
      · simp only [Data.set_mem, Data.write_mem]; exact hinv.frame.update (by omega) (by omega))
  refine WP.of_spec hinner fun u ⟨hu, _⟩ => ?_
  wram_exec [hu.iReg_eq, hu.one_eq, hf_i1]
  have ht0 : t.regs jReg = 0 := by rw [ht]; wram_simp
  refine ⟨by wram_simp [hu.psLen_eq], by wram_simp [hu.ptrArr_eq], by wram_simp [hu.essOff_eq],
    by wram_simp [hu.essTgt_eq], by wram_simp [hu.one_eq], by wram_simp [hu.iReg_eq],
    by wram_simp [hu.total_eq, essOffset_succ_get hi₀],
    fun i' hi' => by simpa only [Data.set_mem] using hu.off_eq i' (by omega),
    fun i' hi' _ k hk => by
      simp only [Data.set_mem]
      by_cases hii : i' = i₀
      · subst hii; exact hu.tgt_cur k hk hk
      · exact hu.tgt_prev i' (by omega) k hk,
    by simpa only [Data.set_mem] using hu.frame⟩

/-- Inductive execution of the outer `while iReg < psLen` loop of `PackEssCSR`. -/
private theorem exec_outerLoop {w pArr f₀ : ℕ} {ps : List ℕ} {ess : ℕ → List ℕ} {m₀ : ℕ → ℕ}
    (hptr_le : pArr + ps.length ≤ f₀)
    (hlists : ∀ (i : ℕ) (hi : i < ps.length),
      outputList m₀ (m₀ (pArr + i)) = ess ps[i] ∧
      m₀ (pArr + i) + 1 + (ess ps[i]).length ≤ f₀)
    (hfit : Fits w (f₀ + ps.length + 1 + essTotal ps ess)) :
    ∀ rem i (hi : i + rem = ps.length) (s : Data 14),
      OuterInv pArr f₀ ps ess m₀ i s →
      ∃ s', ExecWithin w (.loop (.lt iReg psLen) outerBody) s s'
          (11 * rem + 9 * (essTotal ps ess - essOffset ps ess i) + 2) ∧
        OuterInv pArr f₀ ps ess m₀ ps.length s' := by
  intro rem
  induction rem with
  | zero =>
    intro i hi s hinv
    have hcond : ¬ (Cond.lt iReg psLen).Holds s := by
      simp only [Cond.Holds, hinv.iReg_eq, hinv.psLen_eq]; omega
    have hi_eq : i = ps.length := by omega
    subst hi_eq
    exact ⟨s, (ExecWithin.loop_exit hcond).mono (by omega), hinv⟩
  | succ rem ih =>
    intro i hi s hinv
    have hilt : i < ps.length := by omega
    have hcond : (Cond.lt iReg psLen).Holds s := by
      simp only [Cond.Holds, hinv.iReg_eq, hinv.psLen_eq]; exact hilt
    obtain ⟨s₁, hstep, hinv₁⟩ := exec_outerBody hptr_le hlists hfit hilt hinv
    obtain ⟨s₂, hrest, hinv₂⟩ := ih (i + 1) (by omega) s₁ hinv₁
    have htot := essOffset_le_essTotal ps ess (i + 1)
    have hsucc := essOffset_succ_get (ps := ps) (ess := ess) hilt
    exact ⟨s₂, (ExecWithin.loop_iter hcond hstep hrest).mono (by omega), hinv₂⟩

/-- `PackEssCSR.program` packs `ptrArr[0 .. |ps| - 1]` into CSR arrays at `fr` in
`11 * |ps| + 9 * essTotal ps ess + 11` instructions. -/
theorem exec {w : ℕ} {ps : List ℕ} {ess : ℕ → List ℕ} (x : Data 14)
    (hpsLen : x.regs psLen = ps.length)
    (hptr_le : x.regs ptrArr + ps.length ≤ x.regs fr)
    (hlists : ∀ (i : ℕ) (hi : i < ps.length),
      outputList x.mem (x.mem (x.regs ptrArr + i)) = ess ps[i] ∧
      x.mem (x.regs ptrArr + i) + 1 + (ess ps[i]).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + ps.length + 1 + essTotal ps ess)) :
    ∃ y, ExecWithin w program x y (11 * ps.length + 9 * essTotal ps ess + 11) ∧
      Spec x y ps ess := by
  set pArr := x.regs ptrArr
  set f₀ := x.regs fr
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_fp : Fits w (f₀ + ps.length) := hfit.of_le (by omega)
  have hf_fp1 : Fits w (f₀ + ps.length + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hpsLen, hf1, hf_fp, hf_fp1]
  refine WP.name fun s hs => ?_
  have hinv0 : OuterInv pArr f₀ ps ess x.mem 0 s := by
    rw [hs]
    refine ⟨by wram_simp [hpsLen], by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp; rfl, by wram_simp, by wram_simp, by wram_simp [essOffset_zero],
      fun _ h => by omega, fun _ h => by omega,
      MemUnchangedOutside.refl x.mem f₀ (f₀ + ps.length + 1 + essTotal ps ess)⟩
  have hloop := exec_outerLoop hptr_le hlists hfit ps.length 0 (by omega) s hinv0
  refine WP.of_spec hloop fun t ht => ?_
  have htot_eq : essOffset ps ess ps.length = essTotal ps ess := essOffset_length ps ess
  wram_exec [ht.essOff_eq, ht.psLen_eq, ht.total_eq, ht.essTgt_eq, htot_eq, hf_fp, hfit]
  refine ⟨by wram_simp [ht.psLen_eq, hpsLen], by wram_simp [ht.ptrArr_eq]; rfl,
    by wram_simp [ht.essOff_eq]; rfl, by wram_simp [ht.essTgt_eq]; rfl,
    by wram_simp [ht.essTgt_eq, ht.total_eq, htot_eq]; rfl, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Data.set_mem, Data.write_mem]
    by_cases hil : i = ps.length
    · subst hil; rw [Function.update_self, htot_eq]
    · rw [Function.update_of_ne (by omega)]; exact ht.off_eq i (by omega)
  · intro i hi j hj
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]; exact ht.tgt_eq i hi hi j hj
  · simp only [Data.set_mem, Data.write_mem]
    exact ht.frame.update (by omega) (by omega)

end PackEssCSR

/-! ## `ComputeEssCSR`: call `essentialRoutineCode F` on all `v ∈ ps` and pack CSR -/

namespace ComputeEssCSR

/-- Total register count of `ComputeEssCSR F`: 11 caller registers plus shared callee bank. -/
@[expose] def numRegs (F : FlowOracle) : ℕ :=
  11 + max 14 (essRoutineRegs F)

/-- Input: `HoldsGraph` base address `g` (preserved). -/
abbrev gAddr (F : FlowOracle) : Fin (numRegs F) := ⟨0, by unfold numRegs; omega⟩
/-- Input: non-terminal count `|ps|` (preserved). -/
abbrev psLen (F : FlowOracle) : Fin (numRegs F) := ⟨1, by unfold numRegs; omega⟩
/-- Input: non-terminal list base address `psAddr` (preserved). -/
abbrev psAddr (F : FlowOracle) : Fin (numRegs F) := ⟨2, by unfold numRegs; omega⟩
/-- Input/output: memory frontier `fr`. -/
abbrev fr (F : FlowOracle) : Fin (numRegs F) := ⟨3, by unfold numRegs; omega⟩
/-- Output: CSR offset array base `essOff`. -/
abbrev essOff (F : FlowOracle) : Fin (numRegs F) := ⟨4, by unfold numRegs; omega⟩
/-- Output: CSR target array base `essTgt`. -/
abbrev essTgt (F : FlowOracle) : Fin (numRegs F) := ⟨5, by unfold numRegs; omega⟩
/-- Internal: pointer array `ptrArr[0 .. |ps| - 1]`. -/
abbrev ptrArr (F : FlowOracle) : Fin (numRegs F) := ⟨6, by unfold numRegs; omega⟩
/-- Internal: loop index `i`. -/
abbrev iReg (F : FlowOracle) : Fin (numRegs F) := ⟨7, by unfold numRegs; omega⟩
/-- Internal: constant `1`. -/
abbrev one (F : FlowOracle) : Fin (numRegs F) := ⟨8, by unfold numRegs; omega⟩
/-- Scratch: current non-terminal vertex `v`. -/
abbrev vReg (F : FlowOracle) : Fin (numRegs F) := ⟨9, by unfold numRegs; omega⟩
/-- Scratch: computed address. -/
abbrev addr (F : FlowOracle) : Fin (numRegs F) := ⟨10, by unfold numRegs; omega⟩

/-- Shared callee bank embedding into registers `11 .. numRegs F - 1`. -/
@[expose] def bank (F : FlowOracle) {m : ℕ} (hm : m ≤ max 14 (essRoutineRegs F)) :
    Fin m → Fin (numRegs F) := fun r => ⟨11 + r.1, by unfold numRegs; omega⟩

private theorem bank_injective (F : FlowOracle) {m : ℕ} (hm : m ≤ max 14 (essRoutineRegs F)) :
    Function.Injective (bank F hm) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [bank] at this; omega)

private theorem bank_ne_caller (F : FlowOracle) {m : ℕ} (hm : m ≤ max 14 (essRoutineRegs F))
    {r : Fin (numRegs F)} (hr : r.1 < 11) (q : Fin m) : bank F hm q ≠ r := fun h => by
  have := congrArg Fin.val h; simp only [bank] at this; omega

/-- Pre-call setup for one iteration of the essential-terminals loop. -/
@[expose] def callStepPre (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := essRoutineRegs F) (le_max_right 14 _)
  let rA := addr F; let rPa := psAddr F; let rI := iReg F; let rV := vReg F
  let rG := gAddr F; let rFr := fr F
  let bG := b (EssReg.rG F); let bV := b (EssReg.rV F); let bFr := b (EssReg.rFr F)
  ram[ rA ← rPa + rI; rV ← *rA; bG ← rG; bV ← rV; bFr ← rFr ]

/-- Post-call store and index increment for one iteration of the essential-terminals loop. -/
@[expose] def callStepPost (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := essRoutineRegs F) (le_max_right 14 _)
  let rFr := fr F; let rA := addr F; let rPtr := ptrArr F; let rI := iReg F; let r1 := one F
  let bFr := b (EssReg.rFr F); let bOut := b (EssReg.rOut F)
  ram[ rFr ← bFr; rA ← rPtr + rI; *rA ← bOut; rI ← rI + r1 ]

/-- Loop body calling `essentialRoutineCode F` on `v = ps[i]`. -/
@[expose] def callBody (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪callStepPre F⟫;
  ⟪(essentialRoutineCode F).rename (bank F (m := essRoutineRegs F) (le_max_right 14 _))⟫;
  ⟪callStepPost F⟫ ]

/-- Setup before the essential-terminals loop: allocate `ptrArr` at `fr` and initialize `i = 0`. -/
@[expose] def callSetup (F : FlowOracle) : Code .standard (numRegs F) :=
  let r1 := one F; let rPtr := ptrArr F; let rFr := fr F
  let rPl := psLen F; let rI := iReg F
  ram[ r1 ← #1; rPtr ← rFr; rFr ← rFr + rPl; rI ← #0 ]

/-- Phase 1: allocate `ptrArr` and compute essential-terminal lists for all `v ∈ ps`. -/
@[expose] def callPhase (F : FlowOracle) : Code .standard (numRegs F) :=
  let rPl := psLen F; let rI := iReg F
  ram[ ⟪callSetup F⟫; while rI < rPl do [ ⟪callBody F⟫ ] ]

/-- Copy inputs into `PackEssCSR`'s callee bank. -/
@[expose] def packIn (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 14) (le_max_left 14 _)
  let rPl := psLen F; let rPtr := ptrArr F; let rFr := fr F
  let bPl := b PackEssCSR.psLen; let bPtr := b PackEssCSR.ptrArr; let bFr := b PackEssCSR.fr
  ram[ bPl ← rPl; bPtr ← rPtr; bFr ← rFr ]

/-- Copy outputs out of `PackEssCSR`'s callee bank. -/
@[expose] def packOut (F : FlowOracle) : Code .standard (numRegs F) :=
  let b := bank F (m := 14) (le_max_left 14 _)
  let rEo := essOff F; let rEt := essTgt F; let rFr := fr F
  let bEo := b PackEssCSR.essOff; let bEt := b PackEssCSR.essTgt; let bFr := b PackEssCSR.fr
  ram[ rEo ← bEo; rEt ← bEt; rFr ← bFr ]

/-- Phase 2: pack `ptrArr` lists into contiguous CSR arrays via `PackEssCSR`. -/
@[expose] def packPhase (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪packIn F⟫;
  ⟪PackEssCSR.program.rename (bank F (m := 14) (le_max_left 14 _))⟫;
  ⟪packOut F⟫ ]

/-- Complete `ComputeEssCSR` program. -/
@[expose] def program (F : FlowOracle) : Code .standard (numRegs F) := ram[
  ⟪callPhase F⟫;
  ⟪packPhase F⟫ ]

/-- `ComputeEssCSR.program F` contains no `rand` instruction. -/
theorem isRandFree (F : FlowOracle) : (program F).IsRandFree := by
  unfold program callPhase callSetup callBody callStepPre callStepPost packPhase packIn packOut
  simp only [Code.IsRandFree, true_and, and_true]
  exact ⟨RAM.isRandFree_rename _ (isRandFree_essentialRoutineCode F),
    RAM.isRandFree_rename _ PackEssCSR.isRandFree⟩

/-- Frontier growth bound for `ComputeEssCSR F`. -/
@[expose] def memBound (F : FlowOracle) (adj : List (List ℕ)) (ts ps : List ℕ) : ℕ :=
  2 * ps.length + 1 + (ps.map (essRoutineFootprint F adj ts)).sum + ps.length * ts.length

/-- Per-call real time bound for `essentialRoutineCode F` on vertex `v`. -/
noncomputable def callTimeBound (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : ℝ :=
  let I := essentialFlowInstance adj ts v
  (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε I + I.encode.length + 1)

/-- Defining equation for `ComputeEssCSR.callTimeBound`. -/
theorem callTimeBound_def (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    callTimeBound F adj ts v =
      (flowCallConst F : ℝ) *
        (MinCostFlow.timeBound F.K F.ε (essentialFlowInstance adj ts v) +
          (essentialFlowInstance adj ts v).encode.length + 1) := by
  rfl

/-- Postcondition of `ComputeEssCSR.program F`. -/
structure Spec (F : FlowOracle) (x y : Data (numRegs F)) (adj : List (List ℕ)) (ts ps : List ℕ)
    (ess : ℕ → List ℕ) : Prop where
  /-- Every non-terminal's essential list has no duplicates. -/
  ess_nodup : ∀ v ∈ ps, (ess v).Nodup
  /-- Every listed essential terminal belongs to `ts`. -/
  ess_subset : ∀ v ∈ ps, ∀ t ∈ ess v, t ∈ ts
  /-- Membership characterizes `IsEssential` on `graphOf adj`. -/
  ess_mem_iff : ∀ (v : Fin adj.length), (v : ℕ) ∈ ps → ∀ (t : Fin adj.length),
    (t : ℕ) ∈ ess v.1 ↔ IsEssential (graphOf adj) (terminalSetOf adj.length ts) t v
  /-- CSR arrays at `(essOff, essTgt)` hold `ess` for `ps`. -/
  holds : HoldsEssCSR y.mem (x.regs (psAddr F)) (y.regs (essOff F)) (y.regs (essTgt F)) ps ess
  /-- `essOff` lies below the output frontier. -/
  essOff_le : y.regs (essOff F) + (ps.length + 1) ≤ y.regs (fr F)
  /-- `essTgt` lies below the output frontier. -/
  essTgt_le : y.regs (essTgt F) + essTotal ps ess ≤ y.regs (fr F)
  /-- Frontier does not decrease. -/
  fr_ge : x.regs (fr F) ≤ y.regs (fr F)
  /-- Frontier stays within `memBound`. -/
  fr_le : y.regs (fr F) ≤ x.regs (fr F) + memBound F adj ts ps
  /-- Memory outside `[fr₀, fr')` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs (fr F)) (y.regs (fr F))
  /-- Zero-above invariant holds at the output frontier. -/
  zero_above : ZeroAbove y.mem (y.regs (fr F))
  /-- Input register `gAddr` is preserved. -/
  gAddr_eq : y.regs (gAddr F) = x.regs (gAddr F)
  /-- Input register `psLen` is preserved. -/
  psLen_eq : y.regs (psLen F) = x.regs (psLen F)
  /-- Input register `psAddr` is preserved. -/
  psAddr_eq : y.regs (psAddr F) = x.regs (psAddr F)

/-- Loop invariant after `j` calls to `essentialRoutineCode F`. -/
private structure CallInv (F : FlowOracle) (g pAddr f₀ : ℕ) (adj : List (List ℕ))
    (ts ps : List ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (ess : ℕ → List ℕ) (s : Data (numRegs F)) : Prop where
  gAddr_eq : s.regs (gAddr F) = g
  psLen_eq : s.regs (psLen F) = ps.length
  psAddr_eq : s.regs (psAddr F) = pAddr
  ptrArr_eq : s.regs (ptrArr F) = f₀
  iReg_eq : s.regs (iReg F) = j
  one_eq : s.regs (one F) = 1
  fr_ge : f₀ + ps.length ≤ s.regs (fr F)
  fr_le : s.regs (fr F) ≤ f₀ + ps.length + ((ps.take j).map (essRoutineFootprint F adj ts)).sum
  frame : MemUnchangedOutside m₀ s.mem f₀ (s.regs (fr F))
  zero_above : ZeroAbove s.mem (s.regs (fr F))
  ess_nodup : ∀ (i : ℕ), i < j → ∀ (hilen : i < ps.length), (ess ps[i]).Nodup
  ess_subset : ∀ (i : ℕ), i < j → ∀ (hilen : i < ps.length), ∀ t ∈ ess ps[i], t ∈ ts
  ess_mem_iff : ∀ (i : ℕ), i < j → ∀ (hilen : i < ps.length) (hv : ps[i] < adj.length)
      (t : Fin adj.length),
    (t : ℕ) ∈ ess ps[i] ↔ IsEssential (graphOf adj) (terminalSetOf adj.length ts) t ⟨ps[i], hv⟩
  ptr_list : ∀ (i : ℕ), i < j → ∀ (hilen : i < ps.length),
    outputList s.mem (s.mem (f₀ + i)) = ess ps[i] ∧
    f₀ + ps.length ≤ s.mem (f₀ + i) ∧
    s.mem (f₀ + i) + 1 + (ess ps[i]).length ≤ s.regs (fr F)

/-- Helper: sum of `essRoutineFootprint` over `ps.take (j + 1)`. -/
private theorem take_footprint_succ (F : FlowOracle) (adj : List (List ℕ)) (ts ps : List ℕ)
    {j : ℕ} (hj : j < ps.length) :
    ((ps.take (j + 1)).map (essRoutineFootprint F adj ts)).sum =
      ((ps.take j).map (essRoutineFootprint F adj ts)).sum +
        essRoutineFootprint F adj ts ps[j] := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- Helper: sum of `essRoutineFootprint` over a prefix is at most the full sum. -/
private theorem take_footprint_le (F : FlowOracle) (adj : List (List ℕ)) (ts ps : List ℕ) (j : ℕ) :
    ((ps.take j).map (essRoutineFootprint F adj ts)).sum ≤
      (ps.map (essRoutineFootprint F adj ts)).sum := by
  have hsplit : ps = ps.take j ++ ps.drop j := (List.take_append_drop j ps).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]
  omega

/-- Helper: pre-call step of `callBody F`, loading `g`, `ps[j]`, and `fr` into the callee bank. -/
private theorem exec_callStepPre (F : FlowOracle) {w g pAddr f₀ j : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ} {s : Data (numRegs F)}
    (hps : Block.HoldsList pAddr ps m₀) (hps_le : pAddr + ps.length ≤ f₀)
    (hfit : Fits w (f₀ + memBound F adj ts ps))
    (hj : j < ps.length) (hinv : CallInv F g pAddr f₀ adj ts ps m₀ j ess s) :
    let b := bank F (m := essRoutineRegs F) (le_max_right 14 _)
    ∃ t₁, ExecWithin w (callStepPre F) s t₁ 5 ∧ t₁.mem = s.mem ∧
      t₁.regs (b (EssReg.rG F)) = g ∧ t₁.regs (b (EssReg.rV F)) = ps[j] ∧
      t₁.regs (b (EssReg.rFr F)) = s.regs (fr F) ∧
      (∀ r : Fin (numRegs F), r.1 < 9 → t₁.regs r = s.regs r) := by
  let b := bank F (m := essRoutineRegs F) (le_max_right 14 _)
  have hps_read : s.mem (pAddr + j) = ps[j] := by
    rw [hinv.frame.eq_of_lt (by omega)]; exact hps.get j hj
  have hf_pa : Fits w (pAddr + j) := hfit.of_le (by unfold memBound; omega)
  have hne_gv : b (EssReg.rG F) ≠ b (EssReg.rV F) := fun h => by
    have := EssReg.reach_injective F (bank_injective F _ h); exact absurd this (by decide)
  have hne_gf : b (EssReg.rG F) ≠ b (EssReg.rFr F) := fun h => by
    have := EssReg.reach_injective F (bank_injective F _ h); exact absurd this (by decide)
  have hne_vf : b (EssReg.rV F) ≠ b (EssReg.rFr F) := fun h => by
    have := EssReg.reach_injective F (bank_injective F _ h); exact absurd this (by decide)
  refine WP.exists_execWithin ?_
  unfold callStepPre
  wram_exec [hinv.psAddr_eq, hinv.iReg_eq, hinv.gAddr_eq, hf_pa, hps_read]
  refine ⟨rfl, by dsimp only [b] at hne_gv hne_gf ⊢; wram_simp [hne_gv, hne_gf],
    by dsimp only [b] at hne_vf ⊢; wram_simp [hne_vf], by wram_simp, fun r hr => ?_⟩
  have h1 : r ≠ addr F := fin_ne_mk_of_lt (by omega)
  have h2 : r ≠ vReg F := fin_ne_mk_of_lt (by omega)
  wram_simp [h1, h2, bank_ne_caller F _ (by omega : r.1 < 11)]

/-- Helper: `ptr_list` invariant after writing `ptrArr[j] := out` in `callStepPost F`. -/
private theorem callStepPost_ptr_list (F : FlowOracle) {g pAddr f₀ j out fr2 : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ}
    {s t₂ : Data (numRegs F)} (hps_nd : ps.Nodup) (hj : j < ps.length)
    (hinv : CallInv F g pAddr f₀ adj ts ps m₀ j ess s)
    (hout_ge : s.regs (fr F) ≤ out) (hfr2_eq : fr2 = out + 1 + (outputList t₂.mem out).length)
    (hfrm12 : MemUnchangedOutside s.mem t₂.mem (s.regs (fr F)) fr2) :
    let m' := Function.update t₂.mem (f₀ + j) out
    let ess' := Function.update ess ps[j] (outputList t₂.mem out)
    ∀ i < j + 1, ∀ (hilen : i < ps.length),
      outputList m' (m' (f₀ + i)) = ess' ps[i] ∧ f₀ + ps.length ≤ m' (f₀ + i) ∧
        m' (f₀ + i) + 1 + (ess' ps[i]).length ≤ fr2 := by
  intro m' ess' i hi hilen
  have hfr2_ge : s.regs (fr F) ≤ fr2 := by omega
  by_cases hij : i = j
  · subst hij
    rw [show m' (f₀ + i) = out from Function.update_self _ _ _]
    simp only [ess', Function.update_self]
    have hge_out : f₀ + ps.length ≤ out := le_trans hinv.fr_ge hout_ge
    refine ⟨?_, hge_out, by omega⟩
    rw [outputList_eq_iff]
    have hp := outputList_eq_iff.mp (rfl : outputList t₂.mem out = outputList t₂.mem out)
    exact ⟨by rw [show m' out = t₂.mem out from Function.update_of_ne (by omega) _ _]
              exact hp.left,
      fun k => by
        simp only [Block.read, m']; rw [Function.update_of_ne (by omega)]
        exact hp.right.get k.1 k.isLt⟩
  · have hne : ps[i] ≠ ps[j] := fun h => hij ((List.Nodup.getElem_inj_iff hps_nd).mp h)
    have hm_i : m' (f₀ + i) = s.mem (f₀ + i) := by
      rw [show m' (f₀ + i) = t₂.mem (f₀ + i) from Function.update_of_ne (by omega) _ _,
        hfrm12.eq_of_lt (by have := hinv.fr_ge; omega)]
    rw [hm_i]; simp only [ess', Function.update_of_ne hne]
    obtain ⟨hli, hgei, hlei⟩ := hinv.ptr_list i (by omega) hilen
    refine ⟨?_, hgei, le_trans hlei hfr2_ge⟩
    rw [outputList_eq_iff]; have hp := outputList_eq_iff.mp hli
    exact ⟨by simp only [m']; rw [Function.update_of_ne (by omega), hfrm12.eq_of_lt (by omega)]
              exact hp.left,
      fun k => by
        simp only [Block.read, m']
        rw [Function.update_of_ne (by omega), hfrm12.eq_of_lt (by omega)]
        exact hp.right.get k.1 k.isLt⟩

/-- Helper: nodup, terminal-subset, and `IsEssential` invariants for the updated `ess'` map. -/
private theorem callStepPost_ess_props (F : FlowOracle) {g pAddr f₀ j : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ}
    {s t₂ : Data (numRegs F)} (hps_nd : ps.Nodup) (hj : j < ps.length)
    (hv_lt : ps[j] < adj.length) (hinv : CallInv F g pAddr f₀ adj ts ps m₀ j ess s)
    (hpost : EssRoutinePost F adj ts g ps[j] (s.regs (fr F)) hv_lt s.mem
      (t₂.comap (bank F (m := essRoutineRegs F) (le_max_right 14 _)))) :
    let out := t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rOut F))
    let ess' : ℕ → List ℕ := Function.update ess ps[j] (outputList t₂.mem out)
    (∀ i < j + 1, (hi : i < ps.length) → (ess' ps[i]).Nodup) ∧
    (∀ i < j + 1, (hi : i < ps.length) → ∀ t ∈ ess' ps[i], t ∈ ts) ∧
    (∀ i < j + 1, (hi : i < ps.length) → (hv : ps[i] < adj.length) → ∀ t : Fin adj.length,
      (t : ℕ) ∈ ess' ps[i] ↔
        IsEssential (graphOf adj) (terminalSetOf adj.length ts) t ⟨ps[i], hv⟩) := by
  refine ⟨fun i hi hilen => ?_, fun i hi hilen t ht => ?_, fun i hi hilen hv t => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact hpost.out_nodup
    · have hne : ps[i] ≠ ps[j] := fun h => hij ((List.Nodup.getElem_inj_iff hps_nd).mp h)
      simp only [Function.update_of_ne hne]; exact hinv.ess_nodup i (by omega) hilen
  · by_cases hij : i = j
    · subst hij; simp only [Function.update_self] at ht; exact hpost.out_subset_ts t ht
    · have hne : ps[i] ≠ ps[j] := fun h => hij ((List.Nodup.getElem_inj_iff hps_nd).mp h)
      simp only [Function.update_of_ne hne] at ht; exact hinv.ess_subset i (by omega) hilen t ht
  · by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact hpost.out_mem_iff t
    · have hne : ps[i] ≠ ps[j] := fun h => hij ((List.Nodup.getElem_inj_iff hps_nd).mp h)
      simp only [Function.update_of_ne hne]; exact hinv.ess_mem_iff i (by omega) hilen hv t

/-- Helper: post-call step of `callBody F`, recording `out` into `ptrArr[j]` and advancing `i`. -/
private theorem exec_callStepPost (F : FlowOracle) {w g pAddr f₀ j : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ}
    {s t₂ : Data (numRegs F)} (hps_nd : ps.Nodup) (hj : j < ps.length)
    (hv_lt : ps[j] < adj.length) (hfit : Fits w (f₀ + memBound F adj ts ps))
    (hinv : CallInv F g pAddr f₀ adj ts ps m₀ j ess s)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 9 → t₂.regs r = s.regs r)
    (hpost : EssRoutinePost F adj ts g ps[j] (s.regs (fr F)) hv_lt s.mem
      (t₂.comap (bank F (m := essRoutineRegs F) (le_max_right 14 _)))) :
    let b := bank F (m := essRoutineRegs F) (le_max_right 14 _)
    let ess' : ℕ → List ℕ :=
      Function.update ess ps[j] (outputList t₂.mem (t₂.regs (b (EssReg.rOut F))))
    ∃ s', ExecWithin w (callStepPost F) t₂ s' 4 ∧
      CallInv F g pAddr f₀ adj ts ps m₀ (j + 1) ess' s' := by
  dsimp only
  have hfr2_eq : t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rFr F)) =
      t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rOut F)) + 1 +
        (outputList t₂.mem
          (t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rOut F)))).length :=
    hpost.fr_eq
  have hfr2_ge : s.regs (fr F) ≤
      t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rFr F)) := by
    have := hpost.out_ge; dsimp only [Data.comap, Function.comp_apply] at this; omega
  have hfr2_le : t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rFr F)) ≤
      s.regs (fr F) + essRoutineFootprint F adj ts ps[j] := hpost.fr_le
  have hzero2 : ∀ a,
      t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rFr F)) ≤ a →
      t₂.mem a = 0 := hpost.zero_tail
  have hfrm12 : MemUnchangedOutside s.mem t₂.mem (s.regs (fr F))
      (t₂.regs (bank F (m := essRoutineRegs F) (le_max_right 14 _) (EssReg.rFr F))) := by
    intro a ha
    by_cases hlt : a < s.regs (fr F)
    · exact hpost.mem_frame a hlt
    · rw [hzero2 a (by omega), hinv.zero_above a (by omega)]
  have hfrm02 := hinv.frame.trans_adj hfrm12 (by have := hinv.fr_ge; omega) hfr2_ge
  have hptr_inv := callStepPost_ptr_list F hps_nd hj hinv hpost.out_ge hfr2_eq hfrm12
  obtain ⟨hess_nd, hess_sub, hess_iff⟩ := callStepPost_ess_props F hps_nd hj hv_lt hinv hpost
  have hf_ptr : Fits w (f₀ + j) := hfit.of_le (by unfold memBound; omega)
  have hf_j1 : Fits w (j + 1) := hfit.of_le (by unfold memBound; omega)
  have ht2_ptr : t₂.regs (ptrArr F) = f₀ :=
    (hlow2 (ptrArr F) (fin_lt_of_val (by decide))).trans hinv.ptrArr_eq
  have ht2_i : t₂.regs (iReg F) = j :=
    (hlow2 (iReg F) (fin_lt_of_val (by decide))).trans hinv.iReg_eq
  have ht2_one : t₂.regs (one F) = 1 :=
    (hlow2 (one F) (fin_lt_of_val (by decide))).trans hinv.one_eq
  refine WP.exists_execWithin ?_
  unfold callStepPost
  wram_exec [ht2_ptr, ht2_i, ht2_one, hf_ptr, hf_j1]
  refine ⟨by wram_simp [hlow2 (gAddr F) (fin_lt_of_val (by decide)), hinv.gAddr_eq],
    by wram_simp [hlow2 (psLen F) (fin_lt_of_val (by decide)), hinv.psLen_eq],
    by wram_simp [hlow2 (psAddr F) (fin_lt_of_val (by decide)), hinv.psAddr_eq],
    by wram_simp [ht2_ptr], by wram_simp, by wram_simp [ht2_one],
    by wram_simp; have := hinv.fr_ge; omega,
    by wram_simp; rw [take_footprint_succ F adj ts ps hj]; have := hinv.fr_le; omega,
    by simp only [Data.set_mem, Data.write_mem]; wram_simp
       exact hfrm02.update (by omega) (by have := hinv.fr_ge; omega),
    fun a ha => by
      simp only [Data.set_mem, Data.write_mem]; wram_simp at ha
      rw [Function.update_of_ne (by have := hinv.fr_ge; omega)]; exact hzero2 a ha,
    hess_nd, hess_sub, hess_iff,
    fun i hi hilen => by
      simp only [Data.set_mem, Data.write_mem]; wram_simp; exact hptr_inv i hi hilen⟩

/-- Helper: one iteration of `callBody F` computes `ess ps[j]` via `essentialRoutineCode F`. -/
private theorem exec_callBody (F : FlowOracle) {w g pAddr f₀ j : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ} {s : Data (numRegs F)}
    (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ f₀)
    (hps : Block.HoldsList pAddr ps m₀) (hps_le : pAddr + ps.length ≤ f₀)
    (hps_nd : ps.Nodup) (hps_lt : ∀ v ∈ ps, v < adj.length) (hps_nt : ∀ v ∈ ps, v ∉ ts)
    (hfit : Fits w (f₀ + memBound F adj ts ps))
    (hfit_bits : ∀ v ∈ ps, Fits w (essentialFlowInstance adj ts v).bitLength)
    (hj : j < ps.length) (hinv : CallInv F g pAddr f₀ adj ts ps m₀ j ess s) :
    ∃ s' T ess', ExecWithin w (callBody F) s s' T ∧
      CallInv F g pAddr f₀ adj ts ps m₀ (j + 1) ess' s' ∧
      (T : ℝ) ≤ callTimeBound F adj ts ps[j] +
        (essRoutineOverhead adj.length (edgeCount adj) ts.length + 9 : ℕ) := by
  let b := bank F (m := essRoutineRegs F) (le_max_right 14 _)
  have hv_lt : ps[j] < adj.length := hps_lt _ (List.getElem_mem hj)
  have hv_nt : ps[j] ∉ ts := hps_nt _ (List.getElem_mem hj)
  obtain ⟨t₁, ht1, ht1_mem, ht1_g, ht1_v, ht1_fr, ht1_low⟩ :=
    exec_callStepPre F hps hps_le hfit hj hinv
  have hfr_fp : s.regs (fr F) + essRoutineFootprint F adj ts ps[j] ≤
      f₀ + memBound F adj ts ps := by
    have h1 := take_footprint_succ F adj ts ps hj
    have h2 := take_footprint_le F adj ts ps (j + 1)
    have h3 := hinv.fr_le; unfold memBound; omega
  have hg_t1 : HoldsGraph t₁.mem g adj ts := by
    rw [ht1_mem]; exact hg.frame_below hg_le fun a ha => hinv.frame.eq_of_lt (by omega)
  obtain ⟨t₂, T₀, ht2, ⟨hpost, ht2_frame⟩, hT₀⟩ := essentialRoutineCode_spec_rename F b
    (bank_injective F _) hg_t1 hval hv_lt hv_nt ht1_g ht1_v ht1_fr
    (by have := hinv.fr_ge; omega) (by rw [ht1_mem]; exact hinv.zero_above)
    (hfit.of_le hfr_fp) (hfit_bits _ (List.getElem_mem hj))
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 9 → t₂.regs r = s.regs r := fun r hr =>
    (ht2_frame r (bank_ne_caller F _ (by omega))).trans (ht1_low r hr)
  obtain ⟨s', ht3, hinv'⟩ := exec_callStepPost F hps_nd hj hv_lt hfit hinv hlow2 (ht1_mem ▸ hpost)
  refine ⟨s', 5 + (T₀ + 4), _, ht1.seq (ht2.seq ht3), hinv', ?_⟩
  dsimp only [callTimeBound]; push_cast; linarith

/-- Inductive execution of the `while iReg < psLen` loop calling `essentialRoutineCode F`. -/
private theorem exec_callLoop (F : FlowOracle) {w g pAddr f₀ : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ}
    (hg : HoldsGraph m₀ g adj ts) (hval : GraphValid adj ts)
    (hg_le : g + graphSize adj.length ts.length (edgeCount adj) ≤ f₀)
    (hps : Block.HoldsList pAddr ps m₀) (hps_le : pAddr + ps.length ≤ f₀)
    (hps_nd : ps.Nodup) (hps_lt : ∀ v ∈ ps, v < adj.length) (hps_nt : ∀ v ∈ ps, v ∉ ts)
    (hfit : Fits w (f₀ + memBound F adj ts ps))
    (hfit_bits : ∀ v ∈ ps, Fits w (essentialFlowInstance adj ts v).bitLength) :
    ∀ rem j (_ : j + rem = ps.length) (ess : ℕ → List ℕ) (s : Data (numRegs F)),
      CallInv F g pAddr f₀ adj ts ps m₀ j ess s →
      ∃ s' T ess', ExecWithin w (.loop (.lt (iReg F) (psLen F)) (callBody F)) s s' T ∧
        CallInv F g pAddr f₀ adj ts ps m₀ ps.length ess' s' ∧
        (T : ℝ) ≤ ((ps.drop j).map (callTimeBound F adj ts)).sum +
          ((essRoutineOverhead adj.length (edgeCount adj) ts.length + 11) * rem + 2 : ℕ) := by
  intro rem
  induction rem with
  | zero =>
    intro j _ ess s hinv
    have hcond : ¬ (Cond.lt (iReg F) (psLen F)).Holds s := by
      simp only [Cond.Holds, hinv.iReg_eq, hinv.psLen_eq]; omega
    have hj_eq : j = ps.length := by omega
    subst hj_eq
    refine ⟨s, 2, ess, ExecWithin.loop_exit hcond, hinv, ?_⟩
    simp only [List.drop_length, List.map_nil, List.sum_nil, mul_zero, zero_add, zero_add]
    exact le_rfl
  | succ rem ih =>
    intro j hj ess s hinv
    have hjlt : j < ps.length := by omega
    have hcond : (Cond.lt (iReg F) (psLen F)).Holds s := by
      simp only [Cond.Holds, hinv.iReg_eq, hinv.psLen_eq]; exact hjlt
    obtain ⟨s₁, T₁, ess₁, hstep, hinv₁, hT₁⟩ := exec_callBody F hg hval hg_le hps hps_le hps_nd
      hps_lt hps_nt hfit hfit_bits hjlt hinv
    obtain ⟨s₂, T₂, ess₂, hrest, hinv₂, hT₂⟩ := ih (j + 1) (by omega) ess₁ s₁ hinv₁
    refine ⟨s₂, T₁ + T₂ + 2, ess₂, ExecWithin.loop_iter hcond hstep hrest, hinv₂, ?_⟩
    have hdrop : ps.drop j = ps[j] :: ps.drop (j + 1) := List.drop_eq_getElem_cons hjlt
    rw [hdrop, List.map_cons, List.sum_cons]
    have hmul : (essRoutineOverhead adj.length (edgeCount adj) ts.length + 11) * (rem + 1) =
        (essRoutineOverhead adj.length (edgeCount adj) ts.length + 11) * rem +
          (essRoutineOverhead adj.length (edgeCount adj) ts.length + 11) := Nat.mul_succ _ _
    push_cast [hmul] at hT₁ hT₂ ⊢
    linarith

/-- Helper: lift `PackEssCSR.Spec` to `HoldsEssCSR` on `t₂.mem`. -/
private theorem packPhase_holdsCSR {pAddr f₀ f₁ : ℕ} {ps : List ℕ} {ess : ℕ → List ℕ}
    {m₀ m₁ m₂ : ℕ → ℕ} (hps : Block.HoldsList pAddr ps m₀) (hps_le : pAddr + ps.length ≤ f₀)
    (hfr_ge : f₀ + ps.length ≤ f₁)
    (hfrm01 : MemUnchangedOutside m₀ m₁ f₀ f₁)
    (hfrm12 : MemUnchangedOutside m₁ m₂ f₁ (f₁ + ps.length + 1 + essTotal ps ess))
    (hoffs : ∀ i ≤ ps.length, m₂ (f₁ + i) = essOffset ps ess i)
    (htgts : ∀ i (hi : i < ps.length) j (hj : j < (ess ps[i]).length),
      m₂ (f₁ + ps.length + 1 + essOffset ps ess i + j) = (ess ps[i])[j]) :
    HoldsEssCSR m₂ pAddr f₁ (f₁ + ps.length + 1) ps ess where
  ps_holds i := by
    simp only [Block.read]
    rw [hfrm12.eq_of_lt (by omega), hfrm01.eq_of_lt (by omega)]
    exact hps.get i.1 i.isLt
  offs := hoffs
  tgts e he := by
    have he' : e < essTotal ps ess := length_flatMap_ess ps ess ▸ he
    obtain ⟨i, j, hi, hj, rfl⟩ := decomp_essTotal he'
    rw [getElem_flatMap_ess (ps := ps) (ess := ess) hi hj]
    have haddr : f₁ + ps.length + 1 + (essOffset ps ess i + j) =
        f₁ + ps.length + 1 + essOffset ps ess i + j := by omega
    rw [haddr, htgts i hi j hj]

/-- Helper: copy `PackEssCSR` output registers back to caller registers. -/
private theorem exec_packOut (F : FlowOracle) {w g pAddr f₁ : ℕ}
    {ps : List ℕ} {ess : ℕ → List ℕ} {m₁ : ℕ → ℕ} {s₁ t₂ : Data (numRegs F)}
    (hg : s₁.regs (gAddr F) = g) (hpl : s₁.regs (psLen F) = ps.length)
    (hpa : s₁.regs (psAddr F) = pAddr)
    (hlow2 : ∀ r : Fin (numRegs F), r.1 < 11 → t₂.regs r = s₁.regs r)
    (ht2_eo : t₂.regs (bank F (m := 14) (le_max_left 14 _) PackEssCSR.essOff) = f₁)
    (ht2_et : t₂.regs (bank F (m := 14) (le_max_left 14 _) PackEssCSR.essTgt) = f₁ + ps.length + 1)
    (ht2_fr : t₂.regs (bank F (m := 14) (le_max_left 14 _) PackEssCSR.fr) =
      f₁ + ps.length + 1 + essTotal ps ess)
    (hcsr : HoldsEssCSR t₂.mem pAddr f₁ (f₁ + ps.length + 1) ps ess)
    (hfrm : MemUnchangedOutside m₁ t₂.mem f₁ (f₁ + ps.length + 1 + essTotal ps ess))
    (hza : ZeroAbove t₂.mem (f₁ + ps.length + 1 + essTotal ps ess)) :
    ∃ y, ExecWithin w (packOut F) t₂ y 3 ∧
      y.regs (gAddr F) = g ∧ y.regs (psLen F) = ps.length ∧ y.regs (psAddr F) = pAddr ∧
      y.regs (essOff F) = f₁ ∧ y.regs (essTgt F) = f₁ + ps.length + 1 ∧
      y.regs (fr F) = f₁ + ps.length + 1 + essTotal ps ess ∧
      HoldsEssCSR y.mem pAddr (y.regs (essOff F)) (y.regs (essTgt F)) ps ess ∧
      MemUnchangedOutside m₁ y.mem f₁ (y.regs (fr F)) ∧ ZeroAbove y.mem (y.regs (fr F)) := by
  refine WP.exists_execWithin ?_; unfold packOut
  wram_exec [ht2_eo, ht2_et, ht2_fr]
  exact ⟨by wram_simp [hlow2 (gAddr F) (fin_lt_of_val (by decide)), hg],
    by wram_simp [hlow2 (psLen F) (fin_lt_of_val (by decide)), hpl],
    by wram_simp [hlow2 (psAddr F) (fin_lt_of_val (by decide)), hpa],
    by wram_simp, by wram_simp, by wram_simp,
    by wram_simp; exact hcsr, by wram_simp; exact hfrm, by wram_simp; exact hza⟩

/-- Phase 2 spec: runs `PackEssCSR` on `ptrArr` to construct `HoldsEssCSR`. -/
private theorem exec_packPhase (F : FlowOracle) {w g pAddr f₀ f₁ : ℕ}
    {adj : List (List ℕ)} {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ} {s₁ : Data (numRegs F)}
    (hps : Block.HoldsList pAddr ps m₀) (hps_le : pAddr + ps.length ≤ f₀)
    (hinv : CallInv F g pAddr f₀ adj ts ps m₀ ps.length ess s₁)
    (hfr1 : s₁.regs (fr F) = f₁)
    (hfit : Fits w (f₁ + ps.length + 1 + essTotal ps ess)) :
    ∃ y, ExecWithin w (packPhase F) s₁ y (11 * ps.length + 9 * essTotal ps ess + 17) ∧
      y.regs (gAddr F) = g ∧ y.regs (psLen F) = ps.length ∧ y.regs (psAddr F) = pAddr ∧
      y.regs (essOff F) = f₁ ∧ y.regs (essTgt F) = f₁ + ps.length + 1 ∧
      y.regs (fr F) = f₁ + ps.length + 1 + essTotal ps ess ∧
      HoldsEssCSR y.mem pAddr (y.regs (essOff F)) (y.regs (essTgt F)) ps ess ∧
      MemUnchangedOutside s₁.mem y.mem f₁ (y.regs (fr F)) ∧
      ZeroAbove y.mem (y.regs (fr F)) := by
  let b := bank F (m := 14) (le_max_left 14 _)
  have hp1 : ∃ t₁, ExecWithin w (packIn F) s₁ t₁ 3 ∧ t₁.mem = s₁.mem ∧
      t₁.regs (b PackEssCSR.psLen) = ps.length ∧ t₁.regs (b PackEssCSR.ptrArr) = f₀ ∧
      t₁.regs (b PackEssCSR.fr) = f₁ ∧
      (∀ r : Fin (numRegs F), r.1 < 11 → t₁.regs r = s₁.regs r) := by
    refine WP.exists_execWithin ?_; unfold packIn
    wram_exec [hinv.psLen_eq, hinv.ptrArr_eq, hfr1]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun r hr => by
      wram_simp [bank_ne_caller F _ hr]⟩
  obtain ⟨t₁, ht1, ht1_mem, ht1_pl, ht1_ptr, ht1_fr, ht1_low⟩ := hp1
  have hpk := PackEssCSR.exec (w := w) (ps := ps) (ess := ess) (t₁.comap b)
    (by rw [Data.comap_regs, ht1_pl])
    (by rw [Data.comap_regs, Data.comap_regs, ht1_ptr, ht1_fr]; have := hinv.fr_ge; omega)
    (fun i hi => by
      rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, ht1_mem, ht1_ptr, ht1_fr]
      obtain ⟨h1, _, h3⟩ := hinv.ptr_list i hi hi; exact ⟨h1, hfr1 ▸ h3⟩)
    (by rw [Data.comap_regs, ht1_fr]; exact hfit)
  obtain ⟨t₂, ht2, ht2_spec, ht2_frame⟩ := ExecWithin.rename_post (bank_injective F _) hpk
  have hlow2 : ∀ r : Fin (numRegs F), r.1 < 11 → t₂.regs r = s₁.regs r := fun r hr =>
    (ht2_frame r (bank_ne_caller F _ hr)).trans (ht1_low r hr)
  have ht2_eo : t₂.regs (bank F (m := 14) (le_max_left 14 _) PackEssCSR.essOff) = f₁ := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.essOff_eq
  have ht2_et :
      t₂.regs (bank F (m := 14) (le_max_left 14 _) PackEssCSR.essTgt) = f₁ + ps.length + 1 := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.essTgt_eq
  have ht2_fr : t₂.regs (bank F (m := 14) (le_max_left 14 _) PackEssCSR.fr) =
      f₁ + ps.length + 1 + essTotal ps ess := by
    simpa only [Data.comap_regs, ht1_fr] using ht2_spec.fr_eq
  have hfrm12 : MemUnchangedOutside s₁.mem t₂.mem f₁ (f₁ + ps.length + 1 + essTotal ps ess) := by
    simpa only [Data.comap_mem, Data.comap_regs, ht1_mem, ht1_fr] using ht2_spec.frame
  have hcsr_t2 := packPhase_holdsCSR hps hps_le (hfr1 ▸ hinv.fr_ge) (hfr1 ▸ hinv.frame) hfrm12
    (fun i hi => by simpa only [Data.comap_mem, Data.comap_regs, ht1_fr] using ht2_spec.off_eq i hi)
    (fun i hi j hj => by
      simpa only [Data.comap_mem, Data.comap_regs, ht1_fr] using ht2_spec.tgt_eq i hi j hj)
  have hza_t2 : ZeroAbove t₂.mem (f₁ + ps.length + 1 + essTotal ps ess) :=
    (hfr1 ▸ hinv.zero_above).of_frontier_step hfrm12 (by omega)
  obtain ⟨y, ht3, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exec_packOut F hinv.gAddr_eq hinv.psLen_eq hinv.psAddr_eq hlow2 ht2_eo ht2_et ht2_fr
      hcsr_t2 hfrm12 hza_t2
  exact ⟨y, (ht1.seq (ht2.seq ht3)).mono (by omega), h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Helper: execute `callSetup F` in `4` instructions, establishing `CallInv 0`. -/
private theorem exec_callSetup (F : FlowOracle) {w : ℕ} {adj : List (List ℕ)} {ts ps : List ℕ}
    {x : Data (numRegs F)} (hpsLen : x.regs (psLen F) = ps.length)
    (hzero : ZeroAbove x.mem (x.regs (fr F)))
    (hfit : Fits w (x.regs (fr F) + memBound F adj ts ps)) :
    ∃ s₀, ExecWithin w (callSetup F) x s₀ 4 ∧
      CallInv F (x.regs (gAddr F)) (x.regs (psAddr F)) (x.regs (fr F)) adj ts ps x.mem 0
        (fun _ => []) s₀ := by
  have hf1 : Fits w 1 := hfit.of_le (by unfold memBound; omega)
  have hf_fp : Fits w (x.regs (fr F) + ps.length) := hfit.of_le (by unfold memBound; omega)
  refine WP.exists_execWithin ?_; unfold callSetup
  wram_exec [hpsLen, hf1, hf_fp]
  exact ⟨by wram_simp, by wram_simp [hpsLen], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp; exact le_rfl, by wram_simp; omega,
    by simpa only [Data.set_mem] using MemUnchangedOutside.refl x.mem _ _,
    by wram_simp; exact fun a ha => hzero a (by omega),
    fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩

/-- Helper: bound `essTotal ps ess ≤ ps.length * ts.length` from `CallInv`. -/
private theorem callInv_essTotal_le (F : FlowOracle) {g pAddr f₀ : ℕ} {adj : List (List ℕ)}
    {ts ps : List ℕ} {m₀ : ℕ → ℕ} {ess : ℕ → List ℕ} {s₁ : Data (numRegs F)}
    (hinv1 : CallInv F g pAddr f₀ adj ts ps m₀ ps.length ess s₁) :
    essTotal ps ess ≤ ps.length * ts.length :=
  essTotal_le_mul fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hcard : (ess ps[i]).toFinset.card = (ess ps[i]).length :=
      List.toFinset_card_of_nodup (hinv1.ess_nodup i hi hi)
    have hsub : (ess ps[i]).toFinset ⊆ ts.toFinset := fun t ht =>
      List.mem_toFinset.mpr (hinv1.ess_subset i hi hi t (List.mem_toFinset.mp ht))
    exact hcard ▸ (Finset.card_le_card hsub).trans (List.toFinset_card_le ts)

/-- End-to-end execution of `ComputeEssCSR.program F`: computes essential terminals for every
non-terminal `v ∈ ps` via `essentialRoutineCode F` and packs them into `HoldsEssCSR`. -/
theorem exec (F : FlowOracle) {w : ℕ} {adj : List (List ℕ)} {ts ps : List ℕ}
    (x : Data (numRegs F))
    (hval : GraphValid adj ts)
    (hg : HoldsGraph x.mem (x.regs (gAddr F)) adj ts)
    (hg_le : x.regs (gAddr F) + graphSize adj.length ts.length (edgeCount adj) ≤ x.regs (fr F))
    (hpsLen : x.regs (psLen F) = ps.length)
    (hps : Block.HoldsList (x.regs (psAddr F)) ps x.mem)
    (hps_le : x.regs (psAddr F) + ps.length ≤ x.regs (fr F))
    (hps_nd : ps.Nodup) (hps_lt : ∀ v ∈ ps, v < adj.length) (hps_nt : ∀ v ∈ ps, v ∉ ts)
    (hzero : ZeroAbove x.mem (x.regs (fr F)))
    (hfit : Fits w (x.regs (fr F) + memBound F adj ts ps))
    (hfit_bits : ∀ v ∈ ps, Fits w (essentialFlowInstance adj ts v).bitLength) :
    ∃ y T, ∃ ess : ℕ → List ℕ, ExecWithin w (program F) x y T ∧
      Spec F x y adj ts ps ess ∧
      (T : ℝ) ≤ (ps.map (callTimeBound F adj ts)).sum +
        ((essRoutineOverhead adj.length (edgeCount adj) ts.length + 22) * ps.length +
          9 * (ps.length * ts.length) + 23 : ℕ) := by
  obtain ⟨s₀, hs0, hinv0⟩ := exec_callSetup F hpsLen hzero hfit
  obtain ⟨s₁, T₁, ess, hs1, hinv1, hT₁⟩ := exec_callLoop F hg hval hg_le hps hps_le hps_nd hps_lt
    hps_nt hfit hfit_bits ps.length 0 (by omega) (fun _ => []) s₀ hinv0
  have htot_le : essTotal ps ess ≤ ps.length * ts.length := callInv_essTotal_le F hinv1
  have hfr1_le : s₁.regs (fr F) ≤
      x.regs (fr F) + ps.length + (ps.map (essRoutineFootprint F adj ts)).sum := by
    simpa only [List.take_length] using hinv1.fr_le
  obtain ⟨y, hs2, hg_eq, hpl_eq, hpa_eq, heo_eq, het_eq, hfr_eq, hcsr, hfrm12, hza⟩ :=
    exec_packPhase F hps hps_le hinv1 rfl (hfit.of_le (by unfold memBound; omega))
  refine ⟨y, (4 + T₁) + (11 * ps.length + 9 * essTotal ps ess + 17), ess,
    (hs0.seq hs1).seq hs2,
    { ess_nodup := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact hinv1.ess_nodup i hi hi
      ess_subset := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact hinv1.ess_subset i hi hi
      ess_mem_iff := fun v hv t => by
        obtain ⟨i, hi, hveq⟩ := List.mem_iff_getElem.mp hv
        have h := hinv1.ess_mem_iff i hi hi (hveq ▸ v.isLt) t
        have hfin : (⟨ps[i], hveq ▸ v.isLt⟩ : Fin adj.length) = v := Fin.ext hveq
        simpa only [hveq, hfin] using h
      holds := hcsr, essOff_le := by omega, essTgt_le := by omega
      fr_ge := by have := hinv1.fr_ge; omega, fr_le := by unfold memBound; omega
      frame := hinv1.frame.trans_adj hfrm12 (by have := hinv1.fr_ge; omega) (by omega)
      zero_above := hza, gAddr_eq := hg_eq, psLen_eq := hpl_eq.trans hpsLen.symm
      psAddr_eq := hpa_eq }, ?_⟩
  rw [List.drop_zero] at hT₁
  have hmul : (essRoutineOverhead adj.length (edgeCount adj) ts.length + 22) * ps.length =
      (essRoutineOverhead adj.length (edgeCount adj) ts.length + 11) * ps.length +
        11 * ps.length := by rw [← Nat.add_mul]
  have h9 : 9 * essTotal ps ess ≤ 9 * (ps.length * ts.length) := Nat.mul_le_mul_left 9 htot_le
  have hnat_r : (((4 + (essRoutineOverhead adj.length (edgeCount adj) ts.length + 11) * ps.length +
      2) + (11 * ps.length + 9 * essTotal ps ess + 17) : ℕ) : ℝ) ≤
      ((essRoutineOverhead adj.length (edgeCount adj) ts.length + 22) * ps.length +
        9 * (ps.length * ts.length) + 23 : ℕ) := Nat.cast_le.mpr (by omega)
  push_cast at hT₁ hnat_r ⊢; linarith

end ComputeEssCSR

end Papers.arxiv_2608_30945.RAM.SplitCost
