/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.HeapSpec
public import Papers.arxiv_2608_30945.DAGProgram.Layout

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# 1-indexed binary min-heap operations on the word RAM

This file defines and verifies the deduplicated 1-indexed binary min-heap routines
(`siftUpCode`, `siftDownCode`, `heapPushCode`, `heapPopCode`) used by `GLDAGPartition`.

Each heap `H_i` (`0 ≤ i < k`) occupies cells `hBase + 1 .. hBase + sz` where
`hBase = heapDataBase + i * (n + 1)` and `sz = mem (heapSizeBase + i) ≤ n`. Elements are vertex
indices `v < n` ordered by `rank v = mem (rankBase + v)`. A separate `0/1` table
`inHeap[i * n + u]` ensures every vertex is pushed into `H_i` at most once, keeping `sz ≤ n`
even when the input adjacency lists contain duplicate edges, so every push and pop takes
`O(log n + 1)` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### `siftUpCode`: sift up from `rPos` in `O(log n)` instructions -/

/-- Structured word-RAM loop for `siftUp`: sifts element at `rPos` up in heap `rHBase`.
Modifies only registers `34..39` and memory in `[rHBase + 1, rHBase + sz]`. -/
@[expose] def siftUpCode : Code .standard 40 :=
  ram[
    while cOne < rPos do [
      rBest ← rPos >>> cOne;
      rVal1 ← rHBase + rBest;
      rVal1 ← *rVal1;
      rVal2 ← rHBase + rPos;
      rVal2 ← *rVal2;
      rKey1 ← rRankB + rVal1;
      rKey1 ← *rKey1;
      rKey2 ← rRankB + rVal2;
      rKey2 ← *rKey2;
      if rKey2 < rKey1 then [
        rKey1 ← rHBase + rBest;
        *rKey1 ← rVal2;
        rKey2 ← rHBase + rPos;
        *rKey2 ← rVal1;
        rPos ← rBest
      ] else [
        rPos ← cOne
      ]
    ]
  ]

/-- `siftUpCode` is `rand`-free. -/
theorem isRandFree_siftUpCode : siftUpCode.IsRandFree := by decide +kernel

/-- One upward swap in `siftUpCode` preserves `AlmostHeapUp`, the rank table, and `heapList`
up to permutation. -/
private theorem siftUp_swap_inv {n rankB hBase sz pos : ℕ} {rank : ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hrank_disj : rankB + n ≤ hBase ∨ hBase + sz < rankB)
    (hinv : AlmostHeapUp n rank hBase sz pos mem)
    (hrank : ∀ v, v < n → mem (rankB + v) = rank v) (h2 : 2 ≤ pos)
    (hc : rank (mem (hBase + pos)) < rank (mem (hBase + pos / 2)))
    (hmem : mem' = Function.update (Function.update mem (hBase + pos / 2) (mem (hBase + pos)))
      (hBase + pos) (mem (hBase + pos / 2))) :
    AlmostHeapUp n rank hBase sz (pos / 2) mem' ∧
      (∀ v, v < n → mem' (rankB + v) = rank v) ∧
      (heapList hBase sz mem').Perm (heapList hBase sz mem) := by
  have hpar_le : pos / 2 ≤ sz := by have := hinv.pos_hi; omega
  refine ⟨by rw [hmem]; exact almostHeapUp_swap hinv h2 hc, fun v hv => ?_, by
    rw [hmem]; exact heapList_swap_perm (by omega) hpar_le hinv.pos_lo hinv.pos_hi (by omega)⟩
  rw [hmem, Function.update_of_ne (by have := hinv.pos_hi; omega),
    Function.update_of_ne (by omega)]
  exact hrank v hv

/-- Specification of `siftUpCode`: restores `HeapAt` while permuting `heapList`, in at most
`20 * Nat.log 2 pos + 2` instructions, leaving registers `< 34` and memory outside
`[hBase + 1, hBase + sz]` unchanged. -/
private theorem siftUpCode_spec {n w rankB hBase sz : ℕ} {rank : ℕ → ℕ}
    (hrank_disj : rankB + n ≤ hBase ∨ hBase + sz < rankB)
    (hfit_rank : Fits w (rankB + n)) (hfit_heap : Fits w (hBase + sz)) :
    ∀ (k pos : ℕ) (x : Data 40),
      Nat.log 2 pos ≤ k → AlmostHeapUp n rank hBase sz pos x.mem →
      (∀ v, v < n → x.mem (rankB + v) = rank v) →
      x.regs cOne = 1 → x.regs rRankB = rankB → x.regs rHBase = hBase → x.regs rPos = pos →
      ∃ y, ExecWithin w siftUpCode x y (20 * k + 2) ∧
        HeapAt n rank hBase sz y.mem ∧
        (heapList hBase sz y.mem).Perm (heapList hBase sz x.mem) ∧
        (∀ a, ¬(hBase + 1 ≤ a ∧ a ≤ hBase + sz) → y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r) := by
  intro k; induction k with
  | zero =>
    intro pos x hlog hinv _ hc1 _ _ hpos
    have hpos1 : pos = 1 := by
      have hlo := hinv.pos_lo; by_contra hne
      have : 1 ≤ Nat.log 2 pos := Nat.le_log_of_pow_le Nat.one_lt_two (by omega); omega
    have hexit : ¬ (Cond.lt cOne rPos).Holds x := by simp only [Cond.Holds]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega),
      almostHeapUp_to_heapAt hinv (.inl hpos1), List.Perm.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro pos x hlog hinv hrank hc1 hrb hhb hpos
    by_cases hpos1 : pos = 1
    · have hexit : ¬ (Cond.lt cOne rPos).Holds x := by simp only [Cond.Holds]; omega
      exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega),
        almostHeapUp_to_heapAt hinv (.inl hpos1), List.Perm.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
    · have h2 : 2 ≤ pos := by have := hinv.pos_lo; omega
      have hvp : x.mem (hBase + pos / 2) < n := hinv.lt_n (pos / 2) (by omega)
        (by have := hinv.pos_hi; omega)
      have hvc : x.mem (hBase + pos) < n := hinv.lt_n pos hinv.pos_lo hinv.pos_hi
      have hshift : pos >>> 1 = pos / 2 := by rw [Nat.shiftRight_eq_div_pow]
      have hlog_par : Nat.log 2 (pos / 2) ≤ k := by have := Nat.log_div_base 2 pos; omega
      have hf1 : Fits w (pos / 2) := hfit_heap.of_le (by have := hinv.pos_hi; omega)
      have hf2 : Fits w (hBase + pos / 2) := hfit_heap.of_le (by have := hinv.pos_hi; omega)
      have hf3 : Fits w (hBase + pos) := hfit_heap.of_le (by have := hinv.pos_hi; omega)
      have hf4 : Fits w (rankB + x.mem (hBase + pos / 2)) := hfit_rank.of_le (by omega)
      have hf5 : Fits w (rankB + x.mem (hBase + pos)) := hfit_rank.of_le (by omega)
      apply WP.exists_execWithin; unfold siftUpCode
      apply WP.loop_iter (by simp only [Cond.Holds]; omega)
      wram_exec [hc1, hrb, hhb, hpos, hshift, hrank _ hvp, hrank _ hvc]
      · apply WP.name; intro s₁ hs₁
        have hmem_s₁ : s₁.mem = Function.update
            (Function.update x.mem (hBase + pos / 2) (x.mem (hBase + pos)))
            (hBase + pos) (x.mem (hBase + pos / 2)) := by subst hs₁; rfl
        obtain ⟨hinv1, hrank1, hperm1⟩ := siftUp_swap_inv hrank_disj hinv hrank h2 hc hmem_s₁
        obtain ⟨y, hy_ex, hy_heap, hy_perm, hy_out, hy_reg⟩ :=
          ih (pos / 2) s₁ hlog_par hinv1 hrank1
            (by subst hs₁; wram_simp [hc1]) (by subst hs₁; wram_simp [hrb])
            (by subst hs₁; wram_simp [hhb]) (by subst hs₁; wram_simp)
        apply WP.of_execWithin hy_ex
        refine ⟨by omega, hy_heap, hy_perm.trans hperm1, fun a ha => ?_, fun r hr => ?_⟩
        · have hlo := hinv.pos_lo; have hhi := hinv.pos_hi
          rw [hy_out a ha, hmem_s₁, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · rw [hy_reg r hr]; subst hs₁; wram_simp
      · have hle : rank (x.mem (hBase + pos / 2)) ≤ rank (x.mem (hBase + pos)) := by omega
        apply WP.loop_exit (by simp only [Cond.Holds]; wram_simp [hc1])
        refine ⟨by omega, almostHeapUp_to_heapAt hinv (.inr ⟨h2, hle⟩), List.Perm.refl _,
          fun _ _ => rfl, fun r hr => by wram_simp⟩

/-! ### `siftDownCode`: sift down from `rPos = 1` in `O(log n + 1)` instructions -/

/-- Auxiliary subroutine for `siftDownCode`: picks the child `rBest ∈ {2*pos, 2*pos+1}` of `pos`
with smaller `rank`. Modifies only registers `35..39` and leaves memory unchanged. -/
@[expose] def siftDownPickChild : Code .standard 40 :=
  ram[
    if rBest < rSz then [
      rVal1 ← rHBase + rBest;
      rVal1 ← *rVal1;
      rKey1 ← rRankB + rVal1;
      rKey1 ← *rKey1;
      rVal2 ← rBest + cOne;
      rVal2 ← rHBase + rVal2;
      rVal2 ← *rVal2;
      rKey2 ← rRankB + rVal2;
      rKey2 ← *rKey2;
      if rKey2 < rKey1 then [
        rBest ← rBest + cOne
      ] else [
        rBest ← rBest
      ]
    ] else [
      rBest ← rBest
    ]
  ]

/-- Structured word-RAM loop for `siftDown`: sifts element at `rPos` down in heap `rHBase` of
size `rSz`. Modifies only registers `34..39` and memory in `[rHBase + 1, rHBase + sz]`. -/
@[expose] def siftDownCode : Code .standard 40 :=
  ram[
    while rPos < rSz do [
      rBest ← rPos + rPos;
      if rSz < rBest then [
        rPos ← rSz
      ] else [
        ⟪siftDownPickChild⟫;
        rVal1 ← rHBase + rPos;
        rVal1 ← *rVal1;
        rVal2 ← rHBase + rBest;
        rVal2 ← *rVal2;
        rKey1 ← rRankB + rVal1;
        rKey1 ← *rKey1;
        rKey2 ← rRankB + rVal2;
        rKey2 ← *rKey2;
        if rKey2 < rKey1 then [
          rKey1 ← rHBase + rPos;
          *rKey1 ← rVal2;
          rKey2 ← rHBase + rBest;
          *rKey2 ← rVal1;
          rPos ← rBest
        ] else [
          rPos ← rSz
        ]
      ]
    ]
  ]

/-- `siftDownCode` is `rand`-free. -/
theorem isRandFree_siftDownCode : siftDownCode.IsRandFree := by decide +kernel

/-- Specification of `siftDownPickChild`: selects the child `best` of `pos` with smallest `rank`. -/
private theorem siftDownPickChild_spec {n w rankB hBase sz pos : ℕ} {rank : ℕ → ℕ}
    (hfit_rank : Fits w (rankB + n)) (hfit_heap : Fits w (hBase + sz))
    {x : Data 40} (hinv : AlmostHeapDown n rank hBase sz pos x.mem)
    (hleft_le : pos + pos ≤ sz)
    (hrank : ∀ v, v < n → x.mem (rankB + v) = rank v)
    (hc1 : x.regs cOne = 1) (hrb : x.regs rRankB = rankB) (hhb : x.regs rHBase = hBase)
    (hsz : x.regs rSz = sz) (hbest : x.regs rBest = pos + pos) :
    ∃ y, ExecWithin w siftDownPickChild x y 15 ∧
      y.mem = x.mem ∧
      (y.regs rBest) / 2 = pos ∧ y.regs rBest ≤ sz ∧
      (∀ c, c ≤ sz → c / 2 = pos →
        rank (x.mem (hBase + y.regs rBest)) ≤ rank (x.mem (hBase + c))) ∧
      (∀ r : Fin 40, r.val < 35 → y.regs r = x.regs r) := by
  by_cases hlt_sz : pos + pos < sz
  · have hvl : x.mem (hBase + (pos + pos)) < n :=
      hinv.lt_n (pos + pos) (by have := hinv.pos_lo; omega) hleft_le
    have hvr : x.mem (hBase + (pos + pos + 1)) < n :=
      hinv.lt_n (pos + pos + 1) (by omega) (by omega)
    have hf1 : Fits w (hBase + (pos + pos)) := hfit_heap.of_le (by omega)
    have hf2 : Fits w (rankB + x.mem (hBase + (pos + pos))) := hfit_rank.of_le (by omega)
    have hf3 : Fits w (pos + pos + 1) := hfit_heap.of_le (by omega)
    have hf4 : Fits w (hBase + (pos + pos + 1)) := hfit_heap.of_le (by omega)
    have hf5 : Fits w (rankB + x.mem (hBase + (pos + pos + 1))) := hfit_rank.of_le (by omega)
    apply WP.exists_execWithin
    unfold siftDownPickChild
    wram_exec [hc1, hrb, hhb, hsz, hbest, hlt_sz, hrank _ hvl, hrank _ hvr]
    · refine ⟨rfl, by wram_simp; omega, by wram_simp; omega, fun c hcsz hcp => ?_,
        fun r hr => by wram_simp⟩
      wram_simp
      have hcases : c = pos + pos ∨ c = pos + pos + 1 := by omega
      rcases hcases with rfl | rfl <;> omega
    · refine ⟨rfl, by wram_simp; omega, by wram_simp; exact hleft_le, fun c hcsz hcp => ?_,
        fun r hr => by wram_simp⟩
      wram_simp
      have hcases : c = pos + pos ∨ c = pos + pos + 1 := by omega
      rcases hcases with rfl | rfl <;> omega
  · apply WP.exists_execWithin
    unfold siftDownPickChild
    wram_exec [hc1, hrb, hhb, hsz, hbest, hlt_sz]
    refine ⟨rfl, by wram_simp; omega, by wram_simp; exact hleft_le, fun c hcsz hcp => ?_,
      fun r hr => by wram_simp⟩
    wram_simp
    have hc_eq : c = pos + pos := by omega
    rw [hc_eq]

/-- One downward swap in `siftDownCode` preserves `AlmostHeapDown`, the rank table, and
`heapList` up to permutation. -/
private theorem siftDown_swap_inv {n rankB hBase sz pos best : ℕ} {rank : ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hrank_disj : rankB + n ≤ hBase ∨ hBase + sz < rankB)
    (hinv : AlmostHeapDown n rank hBase sz pos mem)
    (hrank : ∀ v, v < n → mem (rankB + v) = rank v)
    (hbest_par : best / 2 = pos) (hbest_hi : best ≤ sz)
    (hbest_min : ∀ c, c ≤ sz → c / 2 = pos → rank (mem (hBase + best)) ≤ rank (mem (hBase + c)))
    (hc : rank (mem (hBase + best)) < rank (mem (hBase + pos)))
    (hmem : mem' = Function.update (Function.update mem (hBase + pos) (mem (hBase + best)))
      (hBase + best) (mem (hBase + pos))) :
    AlmostHeapDown n rank hBase sz best mem' ∧
      (∀ v, v < n → mem' (rankB + v) = rank v) ∧
      (heapList hBase sz mem').Perm (heapList hBase sz mem) := by
  have hlo := hinv.pos_lo; have hhi := hinv.pos_hi
  refine ⟨by rw [hmem]; exact almostHeapDown_swap hinv hbest_par hbest_hi hbest_min hc,
    fun v hv => ?_, by rw [hmem]; exact heapList_swap_perm hlo hhi (by omega) hbest_hi (by omega)⟩
  rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  exact hrank v hv

/-- Postcondition of `siftDownCode` for `k` remaining iterations. -/
private def SiftDownPost (n w hBase sz k : ℕ) (rank : ℕ → ℕ) (x : Data 40) : Prop :=
  ∃ y, ExecWithin w siftDownCode x y (36 * k + 2) ∧
    HeapAt n rank hBase sz y.mem ∧
    (heapList hBase sz y.mem).Perm (heapList hBase sz x.mem) ∧
    (∀ a, ¬(hBase + 1 ≤ a ∧ a ≤ hBase + sz) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 34 → y.regs r = x.regs r)

/-- Address-fit bounds for comparing `pos` and its smallest child `best` during `siftDownCode`. -/
private theorem siftDown_cmp_fits {n w rankB hBase sz pos best : ℕ} {rank : ℕ → ℕ}
    {mem : ℕ → ℕ} (hfit_rank : Fits w (rankB + n)) (hfit_heap : Fits w (hBase + sz))
    (hinv : AlmostHeapDown n rank hBase sz pos mem) (hbest_hi : best ≤ sz)
    (hbest_par : best / 2 = pos) :
    mem (hBase + pos) < n ∧ mem (hBase + best) < n ∧
      Fits w (hBase + pos) ∧ Fits w (hBase + best) ∧
      Fits w (rankB + mem (hBase + pos)) ∧ Fits w (rankB + mem (hBase + best)) := by
  have hvp : mem (hBase + pos) < n := hinv.lt_n pos hinv.pos_lo hinv.pos_hi
  have hvb : mem (hBase + best) < n := hinv.lt_n best (by have := hinv.pos_lo; omega) hbest_hi
  exact ⟨hvp, hvb, hfit_heap.of_le (by have := hinv.pos_hi; omega), hfit_heap.of_le (by omega),
    hfit_rank.of_le (by omega), hfit_rank.of_le (by omega)⟩

/-- Active step of `siftDownCode` when `pos < sz`. -/
private theorem siftDownCode_step {n w rankB hBase sz k pos : ℕ} {rank : ℕ → ℕ}
    (hrank_disj : rankB + n ≤ hBase ∨ hBase + sz < rankB)
    (hfit_rank : Fits w (rankB + n)) (hfit_heap : Fits w (hBase + sz)) (hfit_two : Fits w (2 * sz))
    {x : Data 40} (hlt : pos < sz) (hk : Nat.log 2 sz - Nat.log 2 pos + 1 ≤ k + 1)
    (hinv : AlmostHeapDown n rank hBase sz pos x.mem)
    (hrank : ∀ v, v < n → x.mem (rankB + v) = rank v)
    (hc1 : x.regs cOne = 1) (hrb : x.regs rRankB = rankB) (hhb : x.regs rHBase = hBase)
    (hsz : x.regs rSz = sz) (hpos : x.regs rPos = pos)
    (ih : ∀ pos' x', Nat.log 2 sz - Nat.log 2 pos' + 1 ≤ k →
      AlmostHeapDown n rank hBase sz pos' x'.mem →
      (∀ v, v < n → x'.mem (rankB + v) = rank v) →
      x'.regs cOne = 1 → x'.regs rRankB = rankB → x'.regs rHBase = hBase →
      x'.regs rSz = sz → x'.regs rPos = pos' → SiftDownPost n w hBase sz k rank x') :
    SiftDownPost n w hBase sz (k + 1) rank x := by
  have hf_2p : Fits w (pos + pos) := hfit_two.of_le (by omega)
  apply WP.exists_execWithin; unfold siftDownCode
  apply WP.loop_iter (by simp only [Cond.Holds]; omega)
  wram_exec [hpos, hsz]
  · apply WP.loop_exit (by simp only [Cond.Holds]; wram_simp [hsz])
    refine ⟨by omega, almostHeapDown_to_heapAt hinv (fun c hcsz hcp => by omega),
      List.Perm.refl _, fun _ _ => rfl, fun r hr => by wram_simp⟩
  · apply WP.name; intro s₁ hs₁
    obtain ⟨s₂, hs₂_ex, hs₂_mem, hbest_par, hbest_hi, hbest_min, hs₂_reg⟩ :=
      siftDownPickChild_spec hfit_rank hfit_heap (x := s₁) (by subst hs₁; exact hinv) (by omega)
        (by subst hs₁; exact hrank) (by subst hs₁; wram_simp [hc1]) (by subst hs₁; wram_simp [hrb])
        (by subst hs₁; wram_simp [hhb]) (by subst hs₁; wram_simp [hsz])
        (by rw [hs₁]; exact Data.set_regs_self _ _ _)
    set best := s₂.regs rBest with hbest_def
    have hs₁_mem : s₁.mem = x.mem := by rw [hs₁]; rfl
    rw [hs₁_mem] at hbest_min
    have hs₂_mem_eq : s₂.mem = x.mem := hs₂_mem.trans hs₁_mem
    have hs₂_r : ∀ r : Fin 40, r.val < 35 → s₂.regs r = x.regs r := fun r hr =>
      (hs₂_reg r hr).trans (by subst hs₁; wram_simp)
    obtain ⟨hvp, hvb, hf1, hf2, hf3, hf4⟩ :=
      siftDown_cmp_fits hfit_rank hfit_heap hinv hbest_hi hbest_par
    apply WP.of_execWithin hs₂_ex
    wram_exec [hs₂_r, hs₂_mem_eq, ← hbest_def, hpos, hrb, hhb, hsz, hrank _ hvp, hrank _ hvb]
    · apply WP.name; intro s₃ hs₃
      have hmem_s₃ : s₃.mem = Function.update
          (Function.update x.mem (hBase + pos) (x.mem (hBase + best)))
          (hBase + best) (x.mem (hBase + pos)) := by
        subst hs₃; simp only [Data.set_mem, Data.write_mem, hs₂_mem_eq]
      obtain ⟨hinv3, hrank3, hperm3⟩ :=
        siftDown_swap_inv hrank_disj hinv hrank hbest_par hbest_hi hbest_min hc hmem_s₃
      have hlog_best := log_of_div_two_eq hinv.pos_lo hbest_par
      have hlog_le := Nat.log_mono_right (b := 2) hbest_hi
      obtain ⟨y, hy_ex, hy_heap, hy_perm, hy_out, hy_reg⟩ := ih best s₃ (by omega) hinv3 hrank3
        (by subst hs₃; wram_simp [hs₂_r, hc1]) (by subst hs₃; wram_simp [hs₂_r, hrb])
        (by subst hs₃; wram_simp [hs₂_r, hhb]) (by subst hs₃; wram_simp [hs₂_r, hsz])
        (by rw [hs₃, Data.set_regs_self])
      apply WP.of_execWithin hy_ex
      refine ⟨by omega, hy_heap, hy_perm.trans hperm3, fun a ha => by
          have hlo := hinv.pos_lo; have hhi := hinv.pos_hi
          rw [hy_out a ha, hmem_s₃, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)],
        fun r hr => by rw [hy_reg r hr]; subst hs₃; wram_simp [hs₂_r]⟩
    · apply WP.loop_exit (by simp only [Cond.Holds]; wram_simp [hs₂_r, hsz])
      refine ⟨by omega, by
          simp only [Data.set_mem, hs₂_mem_eq]
          exact almostHeapDown_to_heapAt hinv fun c hcsz hcp =>
            (by omega : rank (x.mem (hBase + pos)) ≤ rank (x.mem (hBase + best))).trans
              (hbest_min c hcsz hcp),
        by simp only [Data.set_mem, hs₂_mem_eq]; exact List.Perm.refl _,
        fun _ _ => by simp only [Data.set_mem, hs₂_mem_eq], fun r hr => by wram_simp [hs₂_r]⟩

/-- Specification of `siftDownCode`: restores `HeapAt` while permuting `heapList`, in at most
`36 * (Nat.log 2 sz + 1) + 2` instructions, leaving registers `< 34` and memory outside
`[hBase + 1, hBase + sz]` unchanged. -/
private theorem siftDownCode_spec {n w rankB hBase sz : ℕ} {rank : ℕ → ℕ}
    (hrank_disj : rankB + n ≤ hBase ∨ hBase + sz < rankB)
    (hfit_rank : Fits w (rankB + n)) (hfit_heap : Fits w (hBase + sz))
    (hfit_two : Fits w (2 * sz)) :
    ∀ (k pos : ℕ) (x : Data 40),
      Nat.log 2 sz - Nat.log 2 pos + 1 ≤ k →
      AlmostHeapDown n rank hBase sz pos x.mem →
      (∀ v, v < n → x.mem (rankB + v) = rank v) →
      x.regs cOne = 1 → x.regs rRankB = rankB → x.regs rHBase = hBase →
      x.regs rSz = sz → x.regs rPos = pos →
      SiftDownPost n w hBase sz k rank x := by
  intro k; induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro pos x hk hinv hrank hc1 hrb hhb hsz hpos
    by_cases hlt : pos < sz
    · exact siftDownCode_step hrank_disj hfit_rank hfit_heap hfit_two hlt hk hinv hrank hc1 hrb
        hhb hsz hpos ih
    · have hexit : ¬ (Cond.lt rPos rSz).Holds x := by simp only [Cond.Holds]; omega
      exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega),
        almostHeapDown_to_heapAt hinv (fun c hcsz hcp => by have := hinv.pos_lo; omega),
        List.Perm.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### `heapPushCode` and `heapPopCode` -/

/-- Deduplicated heap push: given `rCurTerm = i`, `rP = u`, `rHBase = heapDataBase + i * (n + 1)`,
if `inHeap[i * n + u] = 0`, marks it `1` and inserts `u` into binary min-heap `H_i`.
Modifies only registers `33..39` and memory at `inHeap[i, u]`, `heapSize[i]`, and `H_i`. -/
@[expose] def heapPushCode : Code .standard 40 :=
  ram[
    rPos ← rCurTerm * rN;
    rPos ← rInHeapB + rPos;
    rPos ← rPos + rP;
    rVal1 ← *rPos;
    if rVal1 = cZero then [
      *rPos ← cOne;
      rVal1 ← rHeapSzB + rCurTerm;
      rSz ← *rVal1;
      rSz ← rSz + cOne;
      *rVal1 ← rSz;
      rVal2 ← rHBase + rSz;
      *rVal2 ← rP;
      rPos ← rSz;
      ⟪siftUpCode⟫
    ] else [
      rPos ← rPos
    ]
  ]

/-- `heapPushCode` is `rand`-free. -/
theorem isRandFree_heapPushCode : heapPushCode.IsRandFree := by decide +kernel

/-- Address ordering bounds for heap `i` and element `u` in `heapPushCode` / `heapPopCode`. -/
private theorem heap_addr_bounds {n k m i u : ℕ} (hi : i < k) (hu : u < n) :
    inHeapBase n k m + i * n + u < heapDataBase n k m ∧
      heapSizeBase n k m + i < inHeapBase n k m ∧
      rankBase n k m + n ≤ heapSizeBase n k m ∧
      heapDataBase n k m + i * (n + 1) + n < topAddr n k m := by
  have hmul1 : i * n + n ≤ k * n := by
    calc i * n + n = (i + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
  have hmul2 : i * (n + 1) + (n + 1) ≤ k * (n + 1) := by
    calc i * (n + 1) + (n + 1) = (i + 1) * (n + 1) := by ring
      _ ≤ k * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
  refine ⟨by unfold heapDataBase; omega, by unfold inHeapBase; omega,
    by unfold heapSizeBase remCapBase usedBase revEdgeBase revCurBase revOffBase; omega,
    by unfold topAddr; omega⟩

/-- Inserting `u` at the end of heap `i` establishes `AlmostHeapUp`, preserves the rank table,
and permutes `heapList` to `u :: heapList hBase sz mem`. -/
private theorem heapPush_insert_inv {n k m i u sz : ℕ} {rank : ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hi : i < k) (hu : u < n) (hsz_lt : sz < n)
    (hheap : HeapAt n rank (heapDataBase n k m + i * (n + 1)) sz mem)
    (hrank : ∀ v, v < n → mem (rankBase n k m + v) = rank v)
    (hmem : mem' = Function.update
      (Function.update (Function.update mem (inHeapBase n k m + i * n + u) 1)
        (heapSizeBase n k m + i) (sz + 1))
      (heapDataBase n k m + i * (n + 1) + (sz + 1)) u) :
    let hBase := heapDataBase n k m + i * (n + 1)
    AlmostHeapUp n rank hBase (sz + 1) (sz + 1) mem' ∧
      (∀ v, v < n → mem' (rankBase n k m + v) = rank v) ∧
      (heapList hBase (sz + 1) mem').Perm (u :: heapList hBase sz mem) := by
  intro hBase
  obtain ⟨hin_le, hsz_lt_inH, hrank_lt_sz, _⟩ := heap_addr_bounds (m := m) hi hu
  have hread_old : ∀ j, 1 ≤ j → j ≤ sz → mem' (hBase + j) = mem (hBase + j) := fun j h1 h2 => by
    rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hread_new : mem' (hBase + (sz + 1)) = u := by rw [hmem, Function.update_self]
  refine ⟨⟨by omega, by omega, le_rfl, fun j h1 h2 => ?_, fun j h2 hj hjne => ?_,
    fun _ c hcsz hcp => by omega⟩, fun v hv => ?_, ?_⟩
  · by_cases hj : j = sz + 1
    · rw [hj, hread_new]; exact hu
    · rw [hread_old j h1 (by omega)]; exact hheap.lt_n j h1 (by omega)
  · rw [hread_old (j / 2) (by omega) (by omega), hread_old j (by omega) (by omega)]
    exact hheap.order j h2 (by omega)
  · rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hrank v hv
  · rw [heapList_succ, hread_new, heapList_congr hread_old]
    exact List.perm_append_singleton u (heapList hBase sz mem)

/-- Specification of `heapPushCode` in `20 * Nat.log 2 n + 16` instructions. -/
theorem heapPushCode_spec {n k m w i u sz : ℕ} {rank : ℕ → ℕ}
    (hfit : Fits w (topAddr n k m + 10))
    (hi : i < k) (hu : u < n)
    {x : Data 40} (hL : LayoutRegs n k m x)
    (hcur : x.regs rCurTerm = i) (hp : x.regs rP = u)
    (hhb : x.regs rHBase = heapDataBase n k m + i * (n + 1))
    (hsz_mem : x.mem (heapSizeBase n k m + i) = sz)
    (hheap : HeapAt n rank (heapDataBase n k m + i * (n + 1)) sz x.mem)
    (hsz_room : x.mem (inHeapBase n k m + i * n + u) = 0 → sz < n)
    (hrank : ∀ v, v < n → x.mem (rankBase n k m + v) = rank v) :
    let hBase := heapDataBase n k m + i * (n + 1)
    let inHAddr := inHeapBase n k m + i * n + u
    let szAddr := heapSizeBase n k m + i
    ∃ y, ExecWithin w heapPushCode x y (20 * Nat.log 2 n + 16) ∧
      (x.mem inHAddr = 0 →
        y.mem inHAddr = 1 ∧ y.mem szAddr = sz + 1 ∧
        HeapAt n rank hBase (sz + 1) y.mem ∧
        (heapList hBase (sz + 1) y.mem).Perm (u :: heapList hBase sz x.mem)) ∧
      (x.mem inHAddr ≠ 0 → y.mem = x.mem) ∧
      (∀ a, a ≠ inHAddr → a ≠ szAddr → ¬(hBase + 1 ≤ a ∧ a ≤ hBase + n) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 33 → y.regs r = x.regs r) := by
  intro hBase inHAddr szAddr
  obtain ⟨hin_le, hsz_lt_inH, hrank_lt_sz, hhb_end⟩ := heap_addr_bounds (m := m) hi hu
  have hf_in : Fits w (i * n) := hfit.of_le (by omega)
  have hf_in1 : Fits w (inHeapBase n k m + i * n) := hfit.of_le (by omega)
  have hf_in2 : Fits w inHAddr := hfit.of_le (by omega)
  have hf_szaddr : Fits w szAddr := hfit.of_le (by omega)
  by_cases hzero : x.mem inHAddr = 0
  · have hsz_lt : sz < n := hsz_room hzero
    have hf_sz1 : Fits w (sz + 1) := hfit.of_le (by omega)
    have hf_slot : Fits w (hBase + (sz + 1)) := hfit.of_le (by omega)
    apply WP.exists_execWithin; unfold heapPushCode
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rN_eq, hL.regs_rInHeapB_eq,
      hL.regs_rHeapSzB_eq, hcur, hp, hhb, hzero,
      hsz_mem]
    apply WP.name; intro s₁ hs₁
    have hmem_s₁ : s₁.mem = Function.update
        (Function.update (Function.update x.mem inHAddr 1) szAddr (sz + 1))
        (hBase + (sz + 1)) u := by subst hs₁; rfl
    obtain ⟨hinv1, hrank1, hlist1⟩ := heapPush_insert_inv hi hu hsz_lt hheap hrank hmem_s₁
    have hrank_disj : rankBase n k m + n ≤ hBase ∨ hBase + (sz + 1) < rankBase n k m :=
      .inl (by unfold hBase; omega)
    obtain ⟨y, hy_ex, hy_heap, hy_perm, hy_out, hy_reg⟩ :=
      siftUpCode_spec hrank_disj (hfit.of_le (by omega))
        (hfit.of_le (by omega)) (Nat.log 2 n) (sz + 1) s₁ (Nat.log_mono_right (by omega))
        hinv1 hrank1 (by subst hs₁; wram_simp [hL.regs_cOne_eq]) (by subst hs₁; wram_simp
          [hL.regs_rRankB_eq])
        (by subst hs₁; wram_simp [hhb]; rfl) (by rw [hs₁, Data.set_regs_self])
    apply WP.of_execWithin hy_ex
    refine ⟨by omega, fun _ => ⟨?_, ?_, hy_heap, hy_perm.trans hlist1⟩, fun hne => absurd hzero hne,
      fun a ha1 ha2 ha3 => ?_, fun r hr => (hy_reg r (by omega)).trans (by subst hs₁; wram_simp)⟩
    · rw [hy_out inHAddr (by omega), hmem_s₁, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [hy_out szAddr (by omega), hmem_s₁, Function.update_of_ne (by omega), Function.update_self]
    · rw [hy_out a (by omega), hmem_s₁, Function.update_of_ne (by omega),
        Function.update_of_ne ha2, Function.update_of_ne ha1]
  · apply WP.exists_execWithin; unfold heapPushCode
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rN_eq, hL.regs_rInHeapB_eq, hcur, hp,
      hzero]
    exact ⟨fun hz => absurd hz hzero, fun _ => rfl, fun _ _ _ _ => rfl, fun r hr => by wram_simp⟩

/-- Extract minimum from non-empty heap `H_i`: given `rCurTerm = i`,
`rHBase = heapDataBase + i * (n + 1)`, with `heapSize[i] ≥ 1`, pops the min element into `rP`.
Modifies only `rP` (`31`) and registers `33..39`, and memory at `heapSize[i]` and `H_i`. -/
@[expose] def heapPopCode : Code .standard 40 :=
  ram[
    rVal1 ← rHeapSzB + rCurTerm;
    rSz ← *rVal1;
    rVal2 ← rHBase + cOne;
    rP ← *rVal2;
    rBest ← rHBase + rSz;
    rVal2 ← *rBest;
    rSz ← rSz - cOne;
    *rVal1 ← rSz;
    if cZero < rSz then [
      rBest ← rHBase + cOne;
      *rBest ← rVal2;
      rPos ← cOne;
      ⟪siftDownCode⟫
    ] else [
      rPos ← rPos
    ]
  ]

/-- `heapPopCode` is `rand`-free. -/
theorem isRandFree_heapPopCode : heapPopCode.IsRandFree := by decide +kernel

/-- Permutation lemma for replacing the root of `heapList` with its last element when `sz ≥ 2`. -/
private theorem heapList_pop_perm {hBase sz : ℕ} {mem₁ mem₂ : ℕ → ℕ} (hsz2 : 2 ≤ sz)
    (hroot : mem₂ (hBase + 1) = mem₁ (hBase + sz))
    (htail : ∀ j, 2 ≤ j → j ≤ sz - 1 → mem₂ (hBase + j) = mem₁ (hBase + j)) :
    (mem₁ (hBase + 1) :: heapList hBase (sz - 1) mem₂).Perm (heapList hBase sz mem₁) := by
  have hdecomp : heapList hBase sz mem₁ =
      mem₁ (hBase + 1) :: (((List.range (sz - 2)).map (fun j => mem₁ (hBase + (j + 2)))) ++
        [mem₁ (hBase + sz)]) := by
    refine List.ext_getElem (by simp only [length_heapList, List.length_cons,
      List.length_append, List.length_map, List.length_range, List.length_nil]; omega)
      fun j hj _ => ?_
    rw [length_heapList] at hj
    rw [getElem_heapList _ _ _ _ hj]
    rcases j with _ | j
    · rfl
    · rw [List.getElem_cons_succ]
      by_cases hj2 : j < sz - 2
      · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hj2),
          List.getElem_map, List.getElem_range]
      · rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
        simp only [List.length_map, List.length_range, show j - (sz - 2) = 0 by omega,
          List.getElem_singleton]
        congr 1; omega
  have hdecomp2 : heapList hBase (sz - 1) mem₂ =
      mem₁ (hBase + sz) :: (List.range (sz - 2)).map (fun j => mem₁ (hBase + (j + 2))) := by
    refine List.ext_getElem (by simp only [length_heapList, List.length_cons,
      List.length_map, List.length_range]; omega) fun j hj _ => ?_
    rw [length_heapList] at hj
    rw [getElem_heapList _ _ _ _ hj]
    rcases j with _ | j
    · exact hroot
    · rw [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      exact htail (j + 2) (by omega) (by omega)
  rw [hdecomp, hdecomp2]
  exact (List.Perm.cons (mem₁ (hBase + 1)) (List.perm_append_singleton (mem₁ (hBase + sz)) _)).symm

/-- Replacing the root of heap `i` with its last element when `sz ≥ 2` establishes
`AlmostHeapDown`, preserves the rank table, and yields the permutation lemma for `heapPopCode`. -/
private theorem heapPop_replace_inv {n k m i sz : ℕ} {rank : ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hi : i < k) (hsz2 : 2 ≤ sz)
    (hheap : HeapAt n rank (heapDataBase n k m + i * (n + 1)) sz mem)
    (hrank : ∀ v, v < n → mem (rankBase n k m + v) = rank v)
    (hmem : mem' = Function.update (Function.update mem (heapSizeBase n k m + i) (sz - 1))
      (heapDataBase n k m + i * (n + 1) + 1) (mem (heapDataBase n k m + i * (n + 1) + sz))) :
    let hBase := heapDataBase n k m + i * (n + 1)
    AlmostHeapDown n rank hBase (sz - 1) 1 mem' ∧
      (∀ v, v < n → mem' (rankBase n k m + v) = rank v) ∧
      (mem (hBase + 1) :: heapList hBase (sz - 1) mem').Perm (heapList hBase sz mem) := by
  intro hBase
  have hsz_le := hheap.size_le
  have hsz_lt_hb : heapSizeBase n k m + i < hBase := by
    unfold hBase heapDataBase inHeapBase; omega
  have hrank_lt_sz : rankBase n k m + n ≤ heapSizeBase n k m := by
    unfold heapSizeBase remCapBase usedBase revEdgeBase revCurBase revOffBase; omega
  have hread_tail : ∀ j, 2 ≤ j → j ≤ sz - 1 → mem' (hBase + j) = mem (hBase + j) := fun j h2 hj =>
    by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hread_root : mem' (hBase + 1) = mem (hBase + sz) := by rw [hmem, Function.update_self]
  refine ⟨⟨by omega, le_rfl, by omega, fun j h1 hj => ?_, fun j h2 hj hjne => ?_,
    fun h => by omega⟩, fun v hv => ?_, heapList_pop_perm hsz2 hread_root hread_tail⟩
  · by_cases hj1 : j = 1
    · rw [hj1, hread_root]; exact hheap.lt_n sz (by omega) le_rfl
    · rw [hread_tail j (by omega) hj]; exact hheap.lt_n j h1 (by omega)
  · rw [hread_tail (j / 2) (by omega) (by omega), hread_tail j h2 hj]
    exact hheap.order j h2 (by omega)
  · rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hrank v hv

/-- Specification of `heapPopCode` in `36 * (Nat.log 2 n + 1) + 16` instructions. -/
theorem heapPopCode_spec {n k m w i sz : ℕ} {rank : ℕ → ℕ}
    (hfit : Fits w (topAddr n k m + 10))
    (hi : i < k) (hsz_pos : 0 < sz)
    {x : Data 40} (hL : LayoutRegs n k m x)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase n k m + i * (n + 1))
    (hsz_mem : x.mem (heapSizeBase n k m + i) = sz)
    (hheap : HeapAt n rank (heapDataBase n k m + i * (n + 1)) sz x.mem)
    (hrank : ∀ v, v < n → x.mem (rankBase n k m + v) = rank v) :
    let hBase := heapDataBase n k m + i * (n + 1)
    let szAddr := heapSizeBase n k m + i
    let p := x.mem (hBase + 1)
    ∃ y, ExecWithin w heapPopCode x y (36 * (Nat.log 2 n + 1) + 16) ∧
      y.regs rP = p ∧ p < n ∧
      (∀ v ∈ heapList hBase sz x.mem, rank p ≤ rank v) ∧
      y.mem szAddr = sz - 1 ∧
      HeapAt n rank hBase (sz - 1) y.mem ∧
      (p :: heapList hBase (sz - 1) y.mem).Perm (heapList hBase sz x.mem) ∧
      (∀ a, a ≠ szAddr → ¬(hBase + 1 ≤ a ∧ a ≤ hBase + n) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rP → y.regs r = x.regs r) := by
  intro hBase szAddr p
  have hsz_le : sz ≤ n := hheap.size_le
  have hp_lt : p < n := hheap.lt_n 1 (by omega) hsz_pos
  have hp_min : ∀ v ∈ heapList hBase sz x.mem, rank p ≤ rank v :=
    fun _ hv => heap_root_min_mem hheap.order hv
  obtain ⟨_, hsz_lt_inH, hrank_lt_sz, hhb_end⟩ :=
    heap_addr_bounds (n := n) (m := m) (u := 0) hi (by omega)
  have hsz_lt_hb : szAddr < hBase := by unfold szAddr hBase heapDataBase inHeapBase; omega
  have hf_szaddr : Fits w szAddr := hfit.of_le (by omega)
  have hf_hb1 : Fits w (hBase + 1) := hfit.of_le (by omega)
  have hf_hbsz : Fits w (hBase + sz) := hfit.of_le (by omega)
  have hf_sz1 : Fits w (sz - 1) := hfit.of_le (by omega)
  have htop_two : 2 * (sz - 1) ≤ topAddr n k m + 10 := by rw [topAddr_eq]; omega
  by_cases hsz2 : 2 ≤ sz
  · apply WP.exists_execWithin; unfold heapPopCode
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rHeapSzB_eq, hcur, hhb, hsz_mem]
    apply WP.name; intro s₁ hs₁
    have hmem_s₁ : s₁.mem = Function.update (Function.update x.mem szAddr (sz - 1))
        (hBase + 1) (x.mem (hBase + sz)) := by subst hs₁; rfl
    obtain ⟨hinv1, hrank1, hperm1⟩ := heapPop_replace_inv hi hsz2 hheap hrank hmem_s₁
    have hrank_disj : rankBase n k m + n ≤ hBase ∨ hBase + (sz - 1) < rankBase n k m :=
      .inl (by unfold hBase; omega)
    obtain ⟨y, hy_ex, hy_heap, hy_perm, hy_out, hy_reg⟩ :=
      siftDownCode_spec hrank_disj (hfit.of_le (by omega))
        (hfit.of_le (by omega)) (hfit.of_le htop_two) (Nat.log 2 n + 1) 1 s₁
        (by have := Nat.log_mono_right (b := 2) (by omega : sz - 1 ≤ n)
            simp only [Nat.log_one_right]; omega)
        hinv1 hrank1 (by subst hs₁; wram_simp [hL.regs_cOne_eq]) (by subst hs₁; wram_simp
          [hL.regs_rRankB_eq])
        (by subst hs₁; wram_simp [hhb]; rfl) (by subst hs₁; wram_simp)
        (by rw [hs₁, Data.set_regs_self])
    apply WP.of_execWithin hy_ex
    refine ⟨by omega, (hy_reg rP (by decide)).trans (by subst hs₁; wram_simp; rfl), hp_lt, hp_min,
      ?_, hy_heap, (List.Perm.cons p hy_perm).trans hperm1, fun a ha1 ha2 => ?_,
      fun r hr hne => (hy_reg r (by omega)).trans (by subst hs₁; wram_simp [hne])⟩
    · rw [hy_out szAddr (by omega), hmem_s₁, Function.update_of_ne (by omega), Function.update_self]
    · rw [hy_out a (by omega), hmem_s₁, Function.update_of_ne (by omega),
        Function.update_of_ne ha1]
  · have hsz1 : sz = 1 := by omega
    apply WP.exists_execWithin; unfold heapPopCode
    wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rHeapSzB_eq, hcur, hhb, hsz_mem, hsz1]
    refine ⟨by wram_simp; rfl, hp_lt, hp_min, by rw [hsz1]; wram_simp,
      by rw [show sz - 1 = 0 by omega]; exact heapAt_zero n rank hBase _, ?_,
      fun a ha1 _ => by wram_simp [ha1], fun r hr hne => by wram_simp [hne]⟩
    rw [show sz - 1 = 0 by omega, heapList_zero, hsz1, heapList_succ, heapList_zero,
      List.nil_append]

end Papers.arxiv_2608_30945.DAGProgram

end
