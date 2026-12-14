/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.BinaryHeap
public import Papers.arxiv_2608_30945.DAGProgram.Kahn
public import Papers.arxiv_2608_30945.DAGProgram.MainSpec

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Reverse-neighbor push loop and initial heap population (`initHeapsCode`)

This file implements and verifies two word-RAM subroutines:
1. `pushRevNeighborsCode`: scans the reverse CSR range `revEdge[revOff[v] .. revOff[v+1] - 1]`
   and pushes every non-terminal in-neighbour of `v` into heap `i` via `heapPushCode`, preserving
   `HeapInv` and costing at most `(20 * Nat.log 2 n + 24) * revDegOf v + 2` instructions.
2. `initHeapsCode`: populates the `k` initial terminal heaps `H_0, …, H_{k-1}` from
   `PostKahnState`, establishing `HeapInv` for `initDAGState` and the joint edge potential bound
   `totalHeapSize + unscannedEdges ≤ m` in `14 * n + (20 * Nat.log 2 n + 24) * m + 4` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Disjointness helper for heap memory regions -/

/-- Memory addresses belonging to heap `i`: its size slot, deduplication row, and binary heap. -/
@[expose] def InHeapRegion (n k m i a : ℕ) : Prop :=
  a = heapSizeBase n k m + i ∨
  (inHeapBase n k m + i * n ≤ a ∧ a < inHeapBase n k m + i * n + n) ∨
  (heapDataBase n k m + i * (n + 1) + 1 ≤ a ∧ a ≤ heapDataBase n k m + i * (n + 1) + n)

/-- Every address strictly below `heapSizeBase` lies outside `InHeapRegion`. -/
theorem not_inHeapRegion_of_lt {n k m i a : ℕ} (ha : a < heapSizeBase n k m) :
    ¬ InHeapRegion n k m i a := by
  rintro (h1 | ⟨h2, _⟩ | ⟨h3, _⟩)
  · omega
  · unfold inHeapBase at h2; omega
  · unfold heapDataBase inHeapBase at h3; omega

/-- Helper: for `j ≠ i`, the size slot of heap `j` is outside `InHeapRegion i`. -/
theorem not_inHeapRegion_size_of_ne {n k m i j : ℕ} (hj : j < k) (hne : j ≠ i) :
    ¬ InHeapRegion n k m i (heapSizeBase n k m + j) := by
  rintro (h1 | ⟨h2, _⟩ | ⟨h3, _⟩)
  · omega
  · unfold inHeapBase at h2; omega
  · unfold heapDataBase inHeapBase at h3; omega

/-- Helper: for `j ≠ i`, any deduplication cell `inHeap[j, u]` (`u < n`) is outside
`InHeapRegion i`. -/
theorem not_inHeapRegion_inHeap_of_ne {n k m i j u : ℕ} (hi : i < k) (hj : j < k) (hu : u < n)
    (hne : j ≠ i) :
    ¬ InHeapRegion n k m i (inHeapBase n k m + j * n + u) := by
  have hj_lt : j * n + n ≤ k * n := by
    calc j * n + n = (j + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
  rintro (h1 | ⟨h2, h3⟩ | ⟨h4, _⟩)
  · unfold inHeapBase at h1; omega
  · by_cases hlt : j < i
    · have : j * n + n ≤ i * n := by
        calc j * n + n = (j + 1) * n := by ring
          _ ≤ i * n := Nat.mul_le_mul_right n (by omega)
      omega
    · have : i * n + n ≤ j * n := by
        calc i * n + n = (i + 1) * n := by ring
          _ ≤ j * n := Nat.mul_le_mul_right n (by omega)
      omega
  · unfold heapDataBase at h4; omega

/-- Helper: for `j ≠ i`, any heap data slot `heapData[j, pos]` (`1 ≤ pos ≤ n`) is outside
`InHeapRegion i`. -/
theorem not_inHeapRegion_data_of_ne {n k m i j pos : ℕ} (hi : i < k) (h1 : 1 ≤ pos) (h2 : pos ≤ n)
    (hne : j ≠ i) :
    ¬ InHeapRegion n k m i (heapDataBase n k m + j * (n + 1) + pos) := by
  have hi_lt : i * n + n ≤ k * n := by
    calc i * n + n = (i + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
  rintro (ha | ⟨_, hb⟩ | ⟨hc, hd⟩)
  · unfold heapDataBase inHeapBase at ha; omega
  · unfold heapDataBase at hb; omega
  · by_cases hlt : j < i
    · have : j * (n + 1) + (n + 1) ≤ i * (n + 1) := by
        calc j * (n + 1) + (n + 1) = (j + 1) * (n + 1) := by ring
          _ ≤ i * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
      omega
    · have : i * (n + 1) + (n + 1) ≤ j * (n + 1) := by
        calc i * (n + 1) + (n + 1) = (i + 1) * (n + 1) := by ring
          _ ≤ j * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
      omega

/-- Any `HeapInv` for `j ≠ i` is preserved when memory only changes inside `InHeapRegion i`. -/
theorem HeapInv.of_eq_outside_other {n k m i j : ℕ} {rank : ℕ → ℕ} {used : List Bool}
    {hSpec : List ℕ} {mem₁ mem₂ : ℕ → ℕ} (h : HeapInv n k m rank used j hSpec mem₁)
    (hi : i < k) (hj : j < k) (hne : j ≠ i)
    (hout : ∀ a, ¬ InHeapRegion n k m i a → mem₂ a = mem₁ a) :
    HeapInv n k m rank used j hSpec mem₂ :=
  h.congr
    (hout _ (not_inHeapRegion_size_of_ne hj hne))
    (fun _ hu => hout _ (not_inHeapRegion_inHeap_of_ne hi hj hu hne))
    (fun _ h1 h2 => hout _ (not_inHeapRegion_data_of_ne hi h1 h2 hne))
    (fun _ => Iff.rfl) (fun _ _ hun => hun)

/-! ### Subroutine `pushRevNeighborsCode` -/

/-- Scan `revEdge[rJ .. rJEnd - 1]` and push each non-terminal in-neighbour into heap `rCurTerm`. -/
@[expose] def pushRevNeighborsCode : Code .standard 40 :=
  ram[
    while rJ < rJEnd do [
      rVal1 ← rRevEdgeB + rJ;
      rP ← *rVal1;
      ⟪heapPushCode⟫;
      rJ ← rJ + cOne
    ]
  ]

/-- `pushRevNeighborsCode` is `rand`-free. -/
theorem isRandFree_pushRevNeighborsCode : pushRevNeighborsCode.IsRandFree := by decide +kernel

/-- Postcondition of `pushRevNeighborsCode` starting at reverse-edge offset `off`. -/
private def PushRevNeighborsPost (I : WeightedInstance) (w i v : ℕ)
    (rank : ℕ → ℕ) (used : List Bool) (off : ℕ) (hSpec : List ℕ) (x : Data 40) : Prop :=
  let rem := (((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse).drop off
  ∃ y, ExecWithin w pushRevNeighborsCode x y
      ((20 * Nat.log 2 I.n + 24) * (revDegOf I.adj I.terminals v - off) + 2) ∧
    HeapInv I.n I.terminals.length I.m rank used i (rem.reverse ++ hSpec) y.mem ∧
    totalHeapSize I.n I.terminals.length I.m y.mem ≤
      totalHeapSize I.n I.terminals.length I.m x.mem + (revDegOf I.adj I.terminals v - off) ∧
    (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rP → y.regs r = x.regs r)

/-- Exit case of `pushRevNeighborsCode` when `off = revDegOf I.adj I.terminals v`. -/
private theorem pushRevNeighbors_exit {I : WeightedInstance} {w i v : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ} {x : Data 40}
    (hheap : HeapInv I.n I.terminals.length I.m rank used i hSpec x.mem)
    (hj : x.regs rJ = revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v)
    (hje : x.regs rJEnd = revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v) :
    PushRevNeighborsPost I w i v rank used (revDegOf I.adj I.terminals v) hSpec x := by
  have hrem_nil :
      (((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse).drop
        (revDegOf I.adj I.terminals v) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_reverse]; rfl)
  have hcond : ¬ (Cond.lt rJ rJEnd).Holds x := by
    simp only [Cond.Holds]; rw [hj, hje]; omega
  unfold PushRevNeighborsPost
  apply WP.exists_execWithin
  unfold pushRevNeighborsCode
  apply WP.loop_exit hcond
  refine ⟨by omega, ?_, by simp only [Nat.sub_self, Nat.add_zero]; exact le_rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  simpa only [hrem_nil, List.reverse_nil, List.nil_append] using hheap

/-- Memory and heap-size preservation across one `heapPushCode` step inside
`pushRevNeighborsCode`. -/
private theorem pushRevNeighbors_push_mem {I : WeightedInstance} {i v u : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ} {x s₁ s₂ : Data 40}
    (hi : i < I.terminals.length) (hv : v < I.n) (hu_lt : u < I.n)
    (hs₁_mem : s₁.mem = x.mem)
    (hrank : ∀ w, w < I.n → x.mem (rankBase I.n I.terminals.length I.m + w) = rank w)
    (hrevEdge : ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hs₁_heap : HeapInv I.n I.terminals.length I.m rank used i hSpec s₁.mem)
    (hs₂_push0 : s₁.mem (inHeapBase I.n I.terminals.length I.m + i * I.n + u) = 0 →
      s₂.mem (inHeapBase I.n I.terminals.length I.m + i * I.n + u) = 1 ∧
      s₂.mem (heapSizeBase I.n I.terminals.length I.m + i) =
        s₁.mem (heapSizeBase I.n I.terminals.length I.m + i) + 1 ∧
      HeapAt I.n rank (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
        (s₁.mem (heapSizeBase I.n I.terminals.length I.m + i) + 1) s₂.mem ∧
      (heapList (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
          (s₁.mem (heapSizeBase I.n I.terminals.length I.m + i) + 1) s₂.mem).Perm
        (u :: heapList (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
          (s₁.mem (heapSizeBase I.n I.terminals.length I.m + i)) s₁.mem))
    (hs₂_push1 : s₁.mem (inHeapBase I.n I.terminals.length I.m + i * I.n + u) ≠ 0 →
      s₂.mem = s₁.mem)
    (hs₂_out : ∀ a, a ≠ inHeapBase I.n I.terminals.length I.m + i * I.n + u →
      a ≠ heapSizeBase I.n I.terminals.length I.m + i →
      ¬ (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) + 1 ≤ a ∧
         a ≤ heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) + I.n) →
      s₂.mem a = s₁.mem a) :
    (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → s₂.mem a = x.mem a) ∧
    HeapInv I.n I.terminals.length I.m rank used i (u :: hSpec) s₂.mem ∧
    totalHeapSize I.n I.terminals.length I.m s₂.mem ≤
      totalHeapSize I.n I.terminals.length I.m x.mem + 1 ∧
    (∀ w, w < I.n → s₂.mem (rankBase I.n I.terminals.length I.m + w) = rank w) ∧
    (∀ t (ht : t < revDegOf I.adj I.terminals v),
      s₂.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht)) := by
  have hs₂_out_reg : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a →
      s₂.mem a = x.mem a := by
    intro a ha; rw [← hs₁_mem]
    apply hs₂_out a
    · intro heq; exact ha (.inr (.inl ⟨by omega, by omega⟩))
    · intro heq; exact ha (.inl heq)
    · intro hrange; exact ha (.inr (.inr hrange))
  have hs₂_tot : totalHeapSize I.n I.terminals.length I.m s₂.mem ≤
      totalHeapSize I.n I.terminals.length I.m x.mem + 1 := by
    rw [← hs₁_mem]
    by_cases hz : s₁.mem (inHeapBase I.n I.terminals.length I.m + i * I.n + u) = 0
    · obtain ⟨_, hsz1, _, _⟩ := hs₂_push0 hz
      have heq := totalHeapSize_inc hi hsz1 fun j hj hne =>
        (hs₂_out_reg _ (not_inHeapRegion_size_of_ne hj hne)).trans (congrFun hs₁_mem.symm _)
      omega
    · rw [hs₂_push1 hz]; omega
  have hrev_le_m : revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v ≤ I.m := by
    rw [← revOffset_succ]
    exact (revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)).trans
      (revOffset_n_le_m I.adj I.terminals)
  refine ⟨hs₂_out_reg, hs₁_heap.push hi hu_lt hs₂_push0 hs₂_push1 hs₂_out, hs₂_tot,
    fun w hw => (hs₂_out_reg _ (not_inHeapRegion_of_lt (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
      omega))).trans (hrank w hw),
    fun t ht => (hs₂_out_reg _ (not_inHeapRegion_of_lt (by
      have : revOffset I.adj I.terminals v + t < I.m := by omega
      simp only [heapSizeBase, remCapBase, usedBase]; omega))).trans (hrevEdge t ht)⟩

/-- Word-size bounds for one edge push of `pushRevNeighborsCode`. -/
private theorem pushRevNeighbors_fits {I : WeightedInstance} {w v off : ℕ}
    (hfit : FitsEnvelope I w) (hv : v < I.n) (hoff_lt : off < revDegOf I.adj I.terminals v) :
    Fits w (revEdgeBase I.n I.terminals.length I.m + (revOffset I.adj I.terminals v + off)) ∧
    Fits w (revOffset I.adj I.terminals v + off + 1) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hrev_le_m : revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v ≤ I.m := by
    rw [← revOffset_succ]
    exact (revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)).trans
      (revOffset_n_le_m I.adj I.terminals)
  have hre_top : revEdgeBase I.n I.terminals.length I.m + I.m ≤
      topAddr I.n I.terminals.length I.m := by
    simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase]; omega
  exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- Drops one head element from `revL.drop off` and splits the step-count product. -/
private theorem pushRevNeighbors_drop_and_time {I : WeightedInstance} {v off : ℕ}
    {hSpec : List ℕ} (hoff_lt : off < revDegOf I.adj I.terminals v) :
    let revL := ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse
    let u := revL[off]'(by rw [List.length_reverse]; exact hoff_lt)
    (revL.drop (off + 1)).reverse ++ (u :: hSpec) = (revL.drop off).reverse ++ hSpec ∧
      (20 * Nat.log 2 I.n + 24) * (revDegOf I.adj I.terminals v - off) =
        (20 * Nat.log 2 I.n + 24) * (revDegOf I.adj I.terminals v - (off + 1)) +
        (20 * Nat.log 2 I.n + 24) := by
  intro revL u
  refine ⟨?_, ?_⟩
  · have hdrop_cons : revL.drop off = u :: revL.drop (off + 1) :=
      List.drop_eq_getElem_cons (by rw [List.length_reverse]; exact hoff_lt)
    rw [hdrop_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
  · rw [show revDegOf I.adj I.terminals v - off =
      (revDegOf I.adj I.terminals v - (off + 1)) + 1 by omega, Nat.mul_succ]

/-- One active iteration of `pushRevNeighborsCode` when `off < revDegOf I.adj I.terminals v`. -/
private theorem pushRevNeighbors_step {I : WeightedInstance} {w i v off : ℕ}
    {rank : ℕ → ℕ} {used : List Bool} {hSpec : List ℕ} {x : Data 40}
    (hfit : FitsEnvelope I w) (hi : i < I.terminals.length) (hv : v < I.n)
    (hoff_lt : off < revDegOf I.adj I.terminals v)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrank : ∀ w, w < I.n → x.mem (rankBase I.n I.terminals.length I.m + w) = rank w)
    (hrevEdge : ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hheap : HeapInv I.n I.terminals.length I.m rank used i hSpec x.mem)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hj : x.regs rJ = revOffset I.adj I.terminals v + off)
    (hje : x.regs rJEnd = revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v)
    (hih : ∀ (u : ℕ) (s₃ : Data 40),
      LayoutRegs I.n I.terminals.length I.m s₃ →
      (∀ w, w < I.n → s₃.mem (rankBase I.n I.terminals.length I.m + w) = rank w) →
      (∀ t (ht : t < revDegOf I.adj I.terminals v),
        s₃.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
          ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
            rw [List.length_reverse]; exact ht)) →
      HeapInv I.n I.terminals.length I.m rank used i (u :: hSpec) s₃.mem →
      s₃.regs rCurTerm = i →
      s₃.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) →
      s₃.regs rJ = revOffset I.adj I.terminals v + (off + 1) →
      s₃.regs rJEnd = revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v →
      PushRevNeighborsPost I w i v rank used (off + 1) (u :: hSpec) s₃) :
    PushRevNeighborsPost I w i v rank used off hSpec x := by
  obtain ⟨hf1, hf2⟩ := pushRevNeighbors_fits hfit hv hoff_lt
  set revL := ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse
  set u := revL[off]'(by rw [List.length_reverse]; exact hoff_lt)
  have hu_lt : u < I.n := mem_nonTerminalInNeighbors_lt I.adj I.terminals v u
    (List.mem_reverse.mp (List.getElem_mem _))
  have hedge : x.mem (revEdgeBase I.n I.terminals.length I.m +
      (revOffset I.adj I.terminals v + off)) = u := by
    rw [← Nat.add_assoc]; exact hrevEdge off hoff_lt
  unfold PushRevNeighborsPost
  apply WP.exists_execWithin; unfold pushRevNeighborsCode
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hj, hje]; omega)
  wram_exec [hL.regs_rRevEdgeB_eq, hj, hedge]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; rfl
  have hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁ :=
    hL.of_eq fun r hr => by subst hs₁; wram_simp
  have hs₁_heap : HeapInv I.n I.terminals.length I.m rank used i hSpec s₁.mem :=
    hs₁_mem.symm ▸ hheap
  obtain ⟨s₂, hs₂_ex, hs₂_push0, hs₂_push1, hs₂_out, hs₂_reg⟩ :=
    heapPushCode_spec (n := I.n) (k := I.terminals.length) (m := I.m)
      (sz := s₁.mem (heapSizeBase I.n I.terminals.length I.m + i))
      hfit hi hu_lt hs₁_L (by subst hs₁; wram_simp [hcur]) (by rw [hs₁, Data.set_regs_self])
      (by subst hs₁; wram_simp [hhb]) rfl hs₁_heap.heap (fun hz => hs₁_heap.room hu_lt hz)
      (by rw [hs₁_mem]; exact hrank)
  obtain ⟨hs₂_out_reg, hs₂_heap, hs₂_tot, hs₂_rk, hs₂_re⟩ :=
    pushRevNeighbors_push_mem hi hv hu_lt hs₁_mem hrank hrevEdge hs₁_heap
      hs₂_push0 hs₂_push1 hs₂_out
  apply WP.of_execWithin hs₂_ex
  wram_exec [hs₁_L.regs_cOne_eq, hs₂_reg cOne (by decide), hs₂_reg rJ (by decide),
    show s₁.regs rJ = revOffset I.adj I.terminals v + off by subst hs₁; wram_simp [hj]]
  apply WP.name; intro s₃ hs₃
  have hs₃_mem : s₃.mem = s₂.mem := by subst hs₃; rfl
  obtain ⟨y, hy_ex, hy_heap, hy_tot, hy_out, hy_reg⟩ :=
    hih u s₃ (hs₁_L.of_eq fun r hr => by subst hs₃; wram_simp [hs₂_reg r (by omega)])
      (hs₃_mem ▸ hs₂_rk) (hs₃_mem ▸ hs₂_re) (hs₃_mem ▸ hs₂_heap)
      (by subst hs₃; wram_simp [hs₂_reg rCurTerm (by decide)]; subst hs₁; wram_simp [hcur])
      (by subst hs₃; wram_simp [hs₂_reg rHBase (by decide)]; subst hs₁; wram_simp [hhb])
      (by rw [hs₃, Data.set_regs_self, Nat.add_assoc])
      (by subst hs₃; wram_simp [hs₂_reg rJEnd (by decide)]; subst hs₁; wram_simp [hje])
  obtain ⟨hdrop_eq, hmul_sub⟩ := pushRevNeighbors_drop_and_time (hSpec := hSpec) hoff_lt
  apply WP.of_execWithin hy_ex
  refine ⟨by omega, hdrop_eq ▸ hy_heap, by rw [hs₃_mem] at hy_tot; omega,
    fun a ha => (hy_out a ha).trans (hs₃_mem.symm ▸ hs₂_out_reg a ha),
    fun r hr hneJ hneP => (hy_reg r hr hneJ hneP).trans (by
      have hneV1 : r ≠ rVal1 := fun h => by rw [h] at hr; exact absurd hr (by decide)
      subst hs₃; simp only [Data.set_regs, Function.update_of_ne hneJ, hs₂_reg r hr]
      subst hs₁; simp only [Data.set_regs, Function.update_of_ne hneP,
        Function.update_of_ne hneV1])⟩

/-- Specification of `pushRevNeighborsCode`: pushes the remaining suffix of `revEdge` for vertex
`v` into heap `i`, updating `HeapInv` from `hSpec` to `rem.reverse ++ hSpec` in
`(20 * Nat.log 2 I.n + 24) * (revDegOf v - off) + 2` instructions. -/
theorem pushRevNeighborsCode_spec {I : WeightedInstance} {w i v : ℕ}
    {rank : ℕ → ℕ} {used : List Bool}
    (hfit : FitsEnvelope I w)
    (hi : i < I.terminals.length) (hv : v < I.n)
    (cnt off : ℕ) (hSpec : List ℕ) (x : Data 40)
    (hcnt : revDegOf I.adj I.terminals v - off ≤ cnt)
    (hoff : off ≤ revDegOf I.adj I.terminals v)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hrank : ∀ u, u < I.n → x.mem (rankBase I.n I.terminals.length I.m + u) = rank u)
    (hrevEdge : ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hheap : HeapInv I.n I.terminals.length I.m rank used i hSpec x.mem)
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hj : x.regs rJ = revOffset I.adj I.terminals v + off)
    (hje : x.regs rJEnd = revOffset I.adj I.terminals v + revDegOf I.adj I.terminals v) :
    let rem := (((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse).drop off
    ∃ y, ExecWithin w pushRevNeighborsCode x y
        ((20 * Nat.log 2 I.n + 24) * (revDegOf I.adj I.terminals v - off) + 2) ∧
      HeapInv I.n I.terminals.length I.m rank used i (rem.reverse ++ hSpec) y.mem ∧
      totalHeapSize I.n I.terminals.length I.m y.mem ≤
        totalHeapSize I.n I.terminals.length I.m x.mem + (revDegOf I.adj I.terminals v - off) ∧
      (∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rP → y.regs r = x.regs r) := by
  induction cnt generalizing off hSpec x with
  | zero =>
    have heq : off = revDegOf I.adj I.terminals v := by omega
    subst heq; exact pushRevNeighbors_exit hheap hj hje
  | succ cnt ih =>
    by_cases hdone : off = revDegOf I.adj I.terminals v
    · subst hdone; exact pushRevNeighbors_exit hheap hj hje
    · exact pushRevNeighbors_step hfit hi hv (by omega) hL hrank hrevEdge hheap hcur hhb hj hje
        fun u s₃ => ih (off + 1) (u :: hSpec) s₃ (by omega) (by omega)

/-! ### Phase 2a: `initHeapsCode` -/

/-- Inner loop of `initHeapsCode`: populates heaps `H_{rCurTerm}, …, H_{k-1}`. -/
@[expose] def initHeapsLoop : Code .standard 40 :=
  ram[
    while rCurTerm < rK do [
      rVal1 ← rTermB + rCurTerm;
      rP ← *rVal1;
      rVal1 ← rRevOffB + rP;
      rJ ← *rVal1;
      rVal1 ← rVal1 + cOne;
      rJEnd ← *rVal1;
      ⟪pushRevNeighborsCode⟫;
      rCurTerm ← rCurTerm + cOne;
      rHBase ← rHBase + rStride
    ]
  ]

/-- Initialize all `k` terminal heaps `H_0, …, H_{k-1}` from their non-terminal in-neighbours. -/
@[expose] def initHeapsCode : Code .standard 40 :=
  ram[
    rCurTerm ← cZero;
    rHBase ← rHeapDatB;
    ⟪initHeapsLoop⟫
  ]

/-- `initHeapsCode` is `rand`-free. -/
theorem isRandFree_initHeapsCode : initHeapsCode.IsRandFree := by decide +kernel

private theorem sum_range_split_term (I : WeightedInstance) {i : ℕ}
    (hi : i < I.terminals.length) :
    (Finset.range (I.terminals.length - i)).sum
        (fun d => revDegOf I.adj I.terminals (I.terminals.getD (i + d) 0)) =
      revDegOf I.adj I.terminals (I.terminals.getD i 0) +
      (Finset.range (I.terminals.length - (i + 1))).sum
        (fun d => revDegOf I.adj I.terminals (I.terminals.getD (i + 1 + d) 0)) := by
  have hsub : I.terminals.length - i = (I.terminals.length - (i + 1)) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2; omega

/-- Postcondition of `initHeapsLoop` starting from terminal index `i`. -/
private def InitHeapsLoopPost (I : WeightedInstance) (w i : ℕ) (x : Data 40) : Prop :=
  let remDeg := (Finset.range (I.terminals.length - i)).sum
    (fun d => revDegOf I.adj I.terminals (I.terminals.getD (i + d) 0))
  ∃ y, ExecWithin w initHeapsLoop x y
      (14 * (I.terminals.length - i) + (20 * Nat.log 2 I.n + 24) * remDeg + 2) ∧
    (∀ j, j < I.terminals.length →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) y.mem) ∧
    totalHeapSize I.n I.terminals.length I.m y.mem ≤
      totalHeapSize I.n I.terminals.length I.m x.mem + remDeg ∧
    (∀ a, a < heapSizeBase I.n I.terminals.length I.m → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r)

/-- Exit case of `initHeapsLoop` when `i = I.terminals.length`. -/
private theorem initHeapsLoop_exit {I : WeightedInstance} {w : ℕ} {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hcur : x.regs rCurTerm = I.terminals.length)
    (hheaps_done : ∀ j, j < I.terminals.length →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) x.mem) :
    InitHeapsLoopPost I w I.terminals.length x := by
  have hcond : ¬ (Cond.lt rCurTerm rK).Holds x := by
    simp only [Cond.Holds]; rw [hcur, hL.regs_rK_eq]; omega
  unfold InitHeapsLoopPost
  apply WP.exists_execWithin; unfold initHeapsLoop; apply WP.loop_exit hcond
  refine ⟨by omega, hheaps_done, by simp only [Nat.sub_self, Finset.range_zero,
    Finset.sum_empty, Nat.add_zero]; exact le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Preserves all non-heap arrays and heap invariants across terminal `i` of `initHeapsLoop`. -/
private theorem initHeapsLoop_step_frame {I : WeightedInstance} {i : ℕ} {x s₃ : Data 40}
    (hi : i < I.terminals.length)
    (hin : InputMem I x.mem)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) =
      (canonicalTopoOrder I.adj I.terminals).idxOf v)
    (hrevOff : ∀ v, v ≤ I.n → x.mem (revOffBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v)
    (hrevEdge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hheaps_done : ∀ j, j < i →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) x.mem)
    (hheaps_zero : ∀ j, i ≤ j → j < I.terminals.length →
      x.mem (heapSizeBase I.n I.terminals.length I.m + j) = 0 ∧
      ∀ u, u < I.n → x.mem (inHeapBase I.n I.terminals.length I.m + j * I.n + u) = 0)
    (hs₃_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → s₃.mem a = x.mem a)
    (hs₃_heap_i : HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used i
      ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD i []) s₃.mem) :
    InputMem I s₃.mem ∧
    (∀ v, v < I.n → s₃.mem (rankBase I.n I.terminals.length I.m + v) =
      (canonicalTopoOrder I.adj I.terminals).idxOf v) ∧
    (∀ v, v ≤ I.n → s₃.mem (revOffBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v) ∧
    (∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
      s₃.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht)) ∧
    (∀ j, j < i + 1 →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) s₃.mem) ∧
    (∀ j, i + 1 ≤ j → j < I.terminals.length →
      s₃.mem (heapSizeBase I.n I.terminals.length I.m + j) = 0 ∧
      ∀ u, u < I.n → s₃.mem (inHeapBase I.n I.terminals.length I.m + j * I.n + u) = 0) := by
  have hs₃_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → s₃.mem a = x.mem a :=
    fun a ha => hs₃_out a (not_inHeapRegion_of_lt ha)
  refine ⟨hin.of_eq_below fun a ha => hs₃_below a (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
        rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega),
    fun v hv => (hs₃_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
      omega)).trans (hrank v hv),
    fun v hv => (hs₃_below _ (by
      simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase]; omega)).trans
      (hrevOff v hv),
    fun v hv pos hpos => by
      have h1 := revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)
      rw [revOffset_succ] at h1
      have h2 : revOffset I.adj I.terminals I.n ≤ I.m := revOffset_n_le_m I.adj I.terminals
      exact (hs₃_below _ (by simp only [heapSizeBase, remCapBase, usedBase]; omega)).trans
        (hrevEdge v hv pos hpos),
    fun j hj => by
      by_cases hji : j = i
      · subst hji; exact hs₃_heap_i
      · exact (hheaps_done j (by omega)).of_eq_outside_other hi (by omega) hji hs₃_out,
    fun j hj1 hj2 => by
      have hji : j ≠ i := by omega
      obtain ⟨hsz, hinH⟩ := hheaps_zero j (by omega) hj2
      exact ⟨(hs₃_out _ (not_inHeapRegion_size_of_ne hj2 hji)).trans hsz,
        fun u hu => (hs₃_out _ (not_inHeapRegion_inHeap_of_ne hi hj2 hu hji)).trans (hinH u hu)⟩⟩

/-- Word-size bounds for one terminal iteration of `initHeapsLoop`. -/
private theorem initHeapsLoop_fits {I : WeightedInstance} {w i t : ℕ}
    (hfit : FitsEnvelope I w) (hi : i < I.terminals.length) (ht_lt : t < I.n) :
    Fits w (termBase I.n I.terminals.length I.m + i) ∧
    Fits w (revOffBase I.n I.terminals.length I.m + t) ∧
    Fits w (revOffBase I.n I.terminals.length I.m + t + 1) ∧
    Fits w (i + 1) ∧
    Fits w (heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) + (I.n + 1)) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hmul_next : (i + 1) * (I.n + 1) ≤ I.terminals.length * (I.n + 1) :=
    Nat.mul_le_mul_right (I.n + 1) (by omega)
  exact ⟨hfit.of_le (by simp only [termBase]; omega),
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase,
      usedBase, revEdgeBase, revCurBase]; omega),
    hfit.of_le (by simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase,
      usedBase, revEdgeBase, revCurBase]; omega),
    hfit.of_le (by omega),
    hfit.of_le (by have : i * (I.n + 1) + (I.n + 1) = (i + 1) * (I.n + 1) := by ring
                   simp only [topAddr]; omega)⟩

/-- Identifies the pushed reverse-neighbor list with `initDAGState`'s `i`-th heap and restores
Band-0 registers, `LayoutRegs`, `rCurTerm`, and `rHBase` after `pushRevNeighborsCode`. -/
private theorem initHeapsLoop_after_push {I : WeightedInstance} {i : ℕ} {x s₁ s₂ : Data 40}
    (hi : i < I.terminals.length)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hs₁_reg : ∀ r : Fin 40, r.val < 26 → s₁.regs r = x.regs r)
    (hs₁_cur : s₁.regs rCurTerm = i)
    (hs₁_hb : s₁.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hs₂_reg : ∀ r : Fin 40, r.val < 33 → r ≠ rJ → r ≠ rP → s₂.regs r = s₁.regs r) :
    let inAdj := nonTerminalInNeighbors I.adj I.terminals
    let initSt := initDAGState I inAdj
    ((inAdj.getD (I.terminals[i]'hi) []).reverse.drop 0).reverse ++ [] =
      initSt.heaps.getD i [] ∧
    (∀ r : Fin 40, r.val < 26 → s₂.regs r = x.regs r) ∧
    LayoutRegs I.n I.terminals.length I.m s₂ ∧
    s₂.regs rCurTerm = i ∧
    s₂.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1) := by
  intro inAdj initSt
  have hs₂_band0 : ∀ r : Fin 40, r.val < 26 → s₂.regs r = x.regs r := fun r hr =>
    (hs₂_reg r (by omega) (fun h => by rw [h] at hr; exact absurd hr (by decide))
      (fun h => by rw [h] at hr; exact absurd hr (by decide))).trans (hs₁_reg r hr)
  refine ⟨?_, hs₂_band0, hL.of_eq hs₂_band0,
    (hs₂_reg rCurTerm (by decide) (by decide) (by decide)).trans hs₁_cur,
    (hs₂_reg rHBase (by decide) (by decide) (by decide)).trans hs₁_hb⟩
  simp only [List.drop_zero, List.reverse_reverse, List.append_nil, initSt, initDAGState]
  rw [List.getD_eq_getElem (I.terminals.map fun x => inAdj.getD x []) []
    (by rw [List.length_map]; exact hi), List.getElem_map]

/-- One active iteration of `initHeapsLoop` for terminal `i < k`. -/
private theorem initHeapsLoop_step {I : WeightedInstance} {w i : ℕ} {x : Data 40}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (hi : i < I.terminals.length)
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) =
      (canonicalTopoOrder I.adj I.terminals).idxOf v)
    (hrevOff : ∀ v, v ≤ I.n → x.mem (revOffBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v)
    (hrevEdge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hheaps_done : ∀ j, j < i →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) x.mem)
    (hheaps_zero : ∀ j, i ≤ j → j < I.terminals.length →
      x.mem (heapSizeBase I.n I.terminals.length I.m + j) = 0 ∧
      ∀ u, u < I.n → x.mem (inHeapBase I.n I.terminals.length I.m + j * I.n + u) = 0)
    (hih : ∀ s₃ : Data 40,
      LayoutRegs I.n I.terminals.length I.m s₃ → InputMem I s₃.mem →
      (∀ v, v < I.n → s₃.mem (rankBase I.n I.terminals.length I.m + v) =
        (canonicalTopoOrder I.adj I.terminals).idxOf v) →
      (∀ v, v ≤ I.n → s₃.mem (revOffBase I.n I.terminals.length I.m + v) =
        revOffset I.adj I.terminals v) →
      (∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
        s₃.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
          ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
            rw [List.length_reverse]; exact ht)) →
      s₃.regs rCurTerm = i + 1 →
      s₃.regs rHBase = heapDataBase I.n I.terminals.length I.m + (i + 1) * (I.n + 1) →
      (∀ j, j < i + 1 → HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) s₃.mem) →
      (∀ j, i + 1 ≤ j → j < I.terminals.length →
        s₃.mem (heapSizeBase I.n I.terminals.length I.m + j) = 0 ∧
        ∀ u, u < I.n → s₃.mem (inHeapBase I.n I.terminals.length I.m + j * I.n + u) = 0) →
      InitHeapsLoopPost I w (i + 1) s₃) :
    InitHeapsLoopPost I w i x := by
  set inAdj := nonTerminalInNeighbors I.adj I.terminals
  set initSt := initDAGState I inAdj; set t := I.terminals[i]'hi
  have ht_lt : t < I.n := hvalid.data.terminals_lt t (List.getElem_mem hi)
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := initHeapsLoop_fits hfit hi ht_lt
  have hro1 : x.mem (revOffBase I.n I.terminals.length I.m + t + 1) =
      revOffset I.adj I.terminals t + revDegOf I.adj I.terminals t := by
    rw [Nat.add_assoc, hrevOff (t + 1) (by omega), revOffset_succ]
  unfold InitHeapsLoopPost; apply WP.exists_execWithin; unfold initHeapsLoop
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hcur, hL.regs_rK_eq]; omega)
  wram_exec [hL.regs_cOne_eq, hL.regs_rTermB_eq, hL.regs_rRevOffB_eq, hcur, hin.term i hi,
    hrevOff t (by omega), hro1]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; rfl
  have hs₁_reg : ∀ r : Fin 40, r.val < 26 → s₁.regs r = x.regs r := fun r hr => by
    subst hs₁; wram_simp
  have hs₁_L : LayoutRegs I.n I.terminals.length I.m s₁ := hL.of_eq hs₁_reg
  obtain ⟨hsz0, hinH0⟩ := hheaps_zero i le_rfl hi
  obtain ⟨s₂, hs₂_ex, hs₂_heap_i, hs₂_tot, hs₂_out, hs₂_reg⟩ :=
    pushRevNeighborsCode_spec hfit hi ht_lt (revDegOf I.adj I.terminals t) 0 [] s₁
      (by omega) (Nat.zero_le _) hs₁_L (by rw [hs₁_mem]; exact hrank)
      (by rw [hs₁_mem]; exact hrevEdge t ht_lt)
      (HeapInv.empty (used := initSt.used) (hs₁_mem.symm ▸ hsz0)
        (fun u hu => hs₁_mem.symm ▸ hinH0 u hu))
      (by subst hs₁; wram_simp [hcur]) (by subst hs₁; wram_simp [hhb])
      (by subst hs₁; wram_simp; exact (hrevOff t (by omega)).trans (Nat.add_zero _).symm)
      (by rw [hs₁, Data.set_regs_self]; exact hro1)
  obtain ⟨hs₂_spec_i, hs₂_band0, hs₂_L, hs₂_cur, hs₂_hb⟩ := initHeapsLoop_after_push hi hL hs₁_reg
    (by subst hs₁; wram_simp [hcur]) (by subst hs₁; wram_simp [hhb]) hs₂_reg
  apply WP.of_execWithin hs₂_ex
  wram_exec [hs₂_L.regs_cOne_eq, hs₂_L.regs_rStride_eq, hs₂_cur, hs₂_hb]
  apply WP.name; intro s₃ hs₃
  have hs₃_mem : s₃.mem = s₂.mem := by subst hs₃; rfl
  have hs₃_out : ∀ a, ¬ InHeapRegion I.n I.terminals.length I.m i a → s₃.mem a = x.mem a :=
    fun a ha => hs₃_mem.symm ▸ (hs₂_out a ha).trans (congrFun hs₁_mem a)
  obtain ⟨hs₃_in, hs₃_rk, hs₃_ro, hs₃_re, hs₃_done, hs₃_zero⟩ :=
    initHeapsLoop_step_frame hi hin hrank hrevOff hrevEdge hheaps_done hheaps_zero hs₃_out
      (by rw [hs₃_mem, ← hs₂_spec_i]; exact hs₂_heap_i)
  have hs₃_reg : ∀ r : Fin 40, r.val < 26 → s₃.regs r = s₂.regs r := fun r hr => by
    subst hs₃; wram_simp
  obtain ⟨y, hy_ex, hy_heaps, hy_tot, hy_below, hy_reg⟩ :=
    hih s₃ (hs₂_L.of_eq hs₃_reg) hs₃_in hs₃_rk hs₃_ro hs₃_re
      (by subst hs₃; wram_simp) (by rw [hs₃, Data.set_regs_self]; ring) hs₃_done hs₃_zero
  have hsplit := sum_range_split_term I hi
  have hget_t : I.terminals.getD i 0 = t := List.getD_eq_getElem _ _ hi
  apply WP.of_execWithin hy_ex
  refine ⟨by rw [hsplit, hget_t, Nat.mul_add]; simp only [Nat.sub_zero]; omega, hy_heaps,
    by rw [hs₃_mem] at hy_tot; rw [hs₁_mem] at hs₂_tot; simp only [Nat.sub_zero] at hs₂_tot
       rw [hsplit, hget_t]; omega,
    fun a ha => (hy_below a ha).trans (hs₃_out a (not_inHeapRegion_of_lt ha)),
    fun r hr => (hy_reg r hr).trans ((hs₃_reg r hr).trans (hs₂_band0 r hr))⟩

private theorem initHeapsLoop_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w)
    (cnt i : ℕ) (x : Data 40)
    (hcnt : I.terminals.length - i ≤ cnt) (hi_le : i ≤ I.terminals.length)
    (hL : LayoutRegs I.n I.terminals.length I.m x)
    (hin : InputMem I x.mem)
    (hrank : ∀ v, v < I.n → x.mem (rankBase I.n I.terminals.length I.m + v) =
      (canonicalTopoOrder I.adj I.terminals).idxOf v)
    (hrevOff : ∀ v, v ≤ I.n → x.mem (revOffBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v)
    (hrevEdge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
      x.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hcur : x.regs rCurTerm = i)
    (hhb : x.regs rHBase = heapDataBase I.n I.terminals.length I.m + i * (I.n + 1))
    (hheaps_done : ∀ j, j < i →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) x.mem)
    (hheaps_zero : ∀ j, i ≤ j → j < I.terminals.length →
      x.mem (heapSizeBase I.n I.terminals.length I.m + j) = 0 ∧
      ∀ u, u < I.n → x.mem (inHeapBase I.n I.terminals.length I.m + j * I.n + u) = 0) :
    let remDeg := (Finset.range (I.terminals.length - i)).sum
      (fun d => revDegOf I.adj I.terminals (I.terminals.getD (i + d) 0))
    ∃ y, ExecWithin w initHeapsLoop x y
        (14 * (I.terminals.length - i) + (20 * Nat.log 2 I.n + 24) * remDeg + 2) ∧
      (∀ j, j < I.terminals.length →
        HeapInv I.n I.terminals.length I.m
          (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
          (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used j
          ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD j []) y.mem) ∧
      totalHeapSize I.n I.terminals.length I.m y.mem ≤
        totalHeapSize I.n I.terminals.length I.m x.mem + remDeg ∧
      (∀ a, a < heapSizeBase I.n I.terminals.length I.m → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) := by
  induction cnt generalizing i x with
  | zero =>
    have heq : i = I.terminals.length := by omega
    subst heq; exact initHeapsLoop_exit hL hcur hheaps_done
  | succ cnt ih =>
    by_cases hdone : i = I.terminals.length
    · subst hdone; exact initHeapsLoop_exit hL hcur hheaps_done
    · exact initHeapsLoop_step hvalid hfit (by omega) hL hin hrank hrevOff hrevEdge hcur hhb
        hheaps_done hheaps_zero fun s₃ => ih (i + 1) s₃ (by omega) (by omega)

/-- Postcondition bundle after `initHeapsCode`, ready for the main contraction loop. -/
structure InitHeapsState (I : WeightedInstance) (y : Data 40) : Prop where
  /-- Band-0 registers match `(n, k, m)`. -/
  layout : LayoutRegs I.n I.terminals.length I.m y
  /-- Read-only input memory is preserved. -/
  input : InputMem I y.mem
  /-- Output header holds `n`. -/
  out_header : y.mem (outBase I.n I.terminals.length I.m) = I.n
  /-- `part[v] = v` for `0 ≤ v < n`. -/
  part : ∀ v, v < I.n → y.mem (partBase I.n I.terminals.length I.m + v) = v
  /-- `rank[v] = (canonicalTopoOrder I.adj I.terminals).idxOf v` for `0 ≤ v < n`. -/
  rank : ∀ v, v < I.n → y.mem (rankBase I.n I.terminals.length I.m + v) =
    (canonicalTopoOrder I.adj I.terminals).idxOf v
  /-- `revOff[v] = revOffset I.adj I.terminals v` for `0 ≤ v ≤ n`. -/
  rev_off : ∀ v, v ≤ I.n → y.mem (revOffBase I.n I.terminals.length I.m + v) =
    revOffset I.adj I.terminals v
  /-- `revEdge` holds the reverse of `nonTerminalInNeighbors I.adj I.terminals`. -/
  rev_edge : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
    y.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
      ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
        rw [List.length_reverse]; exact ht)
  /-- `used[v] = 1` iff `v ∈ I.terminals`. -/
  used : ∀ v, v < I.n → y.mem (usedBase I.n I.terminals.length I.m + v) =
    if I.terminals.contains v then 1 else 0
  /-- `remCap[i] = I.capacities.getD i 0`. -/
  rem_cap : ∀ i, i < I.terminals.length →
    y.mem (remCapBase I.n I.terminals.length I.m + i) = I.capacities.getD i 0
  /-- Every heap `i < k` satisfies `HeapInv` for `initDAGState`. -/
  heaps : ∀ i, i < I.terminals.length →
    HeapInv I.n I.terminals.length I.m
      (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
      (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used i
      ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD i []) y.mem
  /-- Total initial heap entries plus unscanned reverse edges is at most `I.m`. -/
  budget : totalHeapSize I.n I.terminals.length I.m y.mem +
    unscannedEdges I (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used ≤ I.m

/-- Assembles `InitHeapsState I y` from `PostKahnState I x` when memory below `heapSizeBase` and
low registers are unchanged. -/
private theorem initHeaps_assemble {I : WeightedInstance} {x y : Data 40}
    (hx : PostKahnState I x)
    (hy_reg : ∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r)
    (hy_mem_below : ∀ a, a < heapSizeBase I.n I.terminals.length I.m → y.mem a = x.mem a)
    (hy_heaps : ∀ i, i < I.terminals.length →
      HeapInv I.n I.terminals.length I.m
        (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used i
        ((initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps.getD i []) y.mem)
    (hbudget : totalHeapSize I.n I.terminals.length I.m y.mem +
      unscannedEdges I (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used ≤ I.m) :
    InitHeapsState I y :=
  ⟨hx.layout.of_eq hy_reg,
   hx.input.of_eq_below fun a ha => hy_mem_below a (by
     simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
       rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega),
   (hy_mem_below _ (by
     simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
       rankBase, queueBase, inDegBase, fwdOffBase, isTermBase, partBase]; omega)).trans
     hx.out_header,
   fun v hv => (hy_mem_below _ (by
     simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase,
       rankBase, queueBase, inDegBase, fwdOffBase, isTermBase]; omega)).trans (hx.part v hv),
   fun v hv => (hy_mem_below _ (by
     simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase, revOffBase]
     omega)).trans (hx.rank v hv),
   fun v hv => (hy_mem_below _ (by
     simp only [heapSizeBase, remCapBase, usedBase, revEdgeBase, revCurBase]; omega)).trans
     (hx.rev_off v hv),
   fun v hv t ht => (hy_mem_below _ (by
     have h1 := revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)
     rw [revOffset_succ] at h1
     have h2 : revOffset I.adj I.terminals I.n ≤ I.m := revOffset_n_le_m I.adj I.terminals
     simp only [heapSizeBase, remCapBase, usedBase]; omega)).trans (hx.rev_edge v hv t ht),
   fun v hv => (hy_mem_below _ (by simp only [heapSizeBase, remCapBase]; omega)).trans
     (hx.used v hv),
   fun i hi => (hy_mem_below _ (by simp only [heapSizeBase]; omega)).trans (hx.rem_cap i hi),
   hy_heaps, hbudget⟩

/-- Specification of `initHeapsCode` from `PostKahnState I x` under `I.IsValid`, in
`14 * n + (20 * Nat.log 2 n + 24) * m + 4` instructions. -/
theorem initHeapsCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w)
    {x : Data 40} (hx : PostKahnState I x) :
    ∃ y, ExecWithin w initHeapsCode x y
        (14 * I.n + (20 * Nat.log 2 I.n + 24) * I.m + 4) ∧
      InitHeapsState I y := by
  have hk_le : I.terminals.length ≤ I.n := terminals_length_le_n hvalid
  apply WP.exists_execWithin; unfold initHeapsCode
  wram_exec [hx.layout.regs_cZero_eq, hx.layout.regs_rHeapDatB_eq]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; rfl
  obtain ⟨y, hy_ex, hy_heaps, hy_tot, hy_below, hy_reg⟩ :=
    initHeapsLoop_spec hvalid hfit I.terminals.length 0 s₁ le_rfl (Nat.zero_le _)
      (hx.layout.of_eq fun r hr => by subst hs₁; wram_simp)
      (hs₁_mem.symm ▸ hx.input) (hs₁_mem.symm ▸ hx.rank) (hs₁_mem.symm ▸ hx.rev_off)
      (hs₁_mem.symm ▸ hx.rev_edge)
      (by subst hs₁; wram_simp) (by rw [hs₁, Data.set_regs_self]; omega)
      (fun _ hj => by omega)
      (fun j _ hj => ⟨hs₁_mem.symm ▸ hx.zero_high _ (by omega),
        fun u _ => hs₁_mem.symm ▸ hx.zero_high _ (by simp only [inHeapBase]; omega)⟩)
  have htot0 : totalHeapSize I.n I.terminals.length I.m s₁.mem = 0 :=
    totalHeapSize_zero fun j _ => hs₁_mem.symm ▸ hx.zero_high _ (by omega)
  have hsum_le := sum_term_revDeg_add_unscanned_le hvalid
  have hrem_eq : (Finset.range (I.terminals.length - 0)).sum
      (fun d => revDegOf I.adj I.terminals (I.terminals.getD (0 + d) 0)) =
      (Finset.range I.terminals.length).sum
      (fun d => revDegOf I.adj I.terminals (I.terminals.getD d 0)) := by
    simp only [Nat.sub_zero, Nat.zero_add]
  have hbudget : totalHeapSize I.n I.terminals.length I.m y.mem +
      unscannedEdges I (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used ≤ I.m := by
    rw [htot0, Nat.zero_add, hrem_eq] at hy_tot; omega
  have htime : 14 * (I.terminals.length - 0) +
      (20 * Nat.log 2 I.n + 24) *
        (Finset.range (I.terminals.length - 0)).sum
          (fun d => revDegOf I.adj I.terminals (I.terminals.getD (0 + d) 0)) + 2 + 2 ≤
      14 * I.n + (20 * Nat.log 2 I.n + 24) * I.m + 4 := by
    rw [hrem_eq]
    have hmul := Nat.mul_le_mul_left (20 * Nat.log 2 I.n + 24) (by omega :
      (Finset.range I.terminals.length).sum
        (fun d => revDegOf I.adj I.terminals (I.terminals.getD d 0)) ≤ I.m)
    omega
  apply WP.of_execWithin hy_ex
  exact ⟨htime, initHeaps_assemble hx (fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp))
    (fun a ha => (hy_below a ha).trans (congrFun hs₁_mem a)) hy_heaps hbudget⟩

end Papers.arxiv_2608_30945.DAGProgram

end
