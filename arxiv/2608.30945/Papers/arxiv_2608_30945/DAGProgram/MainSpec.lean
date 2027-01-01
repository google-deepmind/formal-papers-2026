/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.HeapSpec
public import Papers.arxiv_2608_30945.DAGProgram.RevSpec
public import Papers.arxiv_2608_30945.DAGProgram.KahnSpec

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Pure invariants for Phase 2 of `GLDAGPartition`

This file provides the pure specifications connecting the deduplicated binary min-heaps in
word-RAM memory to `DAGState`, `extractMinUnused`, `firstActiveTerminal`, and `dagStep`
(`Papers.arxiv_2608_30945.DAG.Algorithm`), together with the `Finset.sum` potential quantities
(`totalHeapSize`, `unscannedEdges`) used for the amortized `O(1 + n + m log n)` proof.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

/-! ### Reverse-neighbor vertex bounds -/

private theorem mem_inNbrEdges_lt {n u : ℕ} (hu : u < n) (es : List ℕ) (acc : List (List ℕ))
    (hacc : ∀ v, ∀ x ∈ acc.getD v [], x < n) :
    ∀ v, ∀ x ∈ (inNbrEdges n u es acc).getD v [], x < n := by
  induction es generalizing acc with
  | nil => exact hacc
  | cons w es ih =>
    rw [inNbrEdges_cons]
    split_ifs with hw
    · apply ih
      intro v x hx
      by_cases hlen : w < acc.length ∧ v < acc.length
      · rw [getD_set_eq acc hlen.left hlen.right] at hx
        split_ifs at hx with hvw
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hu
          · exact hacc w x hx'
        · exact hacc v x hx
      · by_cases hv : v < acc.length
        · have hset : acc.set w (u :: acc.getD w []) = acc :=
            List.set_eq_of_length_le (by omega)
          rw [hset] at hx; exact hacc v x hx
        · have hge : (acc.set w (u :: acc.getD w [])).length ≤ v := by
            rw [List.length_set]; omega
          rw [List.getD_eq_default _ _ hge] at hx
          exact absurd hx (List.not_mem_nil)
    · exact ih acc hacc

/-- Every element in `(nonTerminalInNeighbors adj ts).getD v []` is `< adj.length`. -/
theorem mem_nonTerminalInNeighbors_lt (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    ∀ x ∈ (nonTerminalInNeighbors adj ts).getD v [], x < adj.length := by
  have hpref : ∀ u, u ≤ adj.length →
      ∀ w, ∀ x ∈ (inNbrPrefix adj ts u).getD w [], x < adj.length := by
    intro u hu
    induction u with
    | zero =>
      intro w x hx
      simp only [inNbrPrefix, List.range_zero, List.foldl_nil] at hx
      by_cases hw : w < adj.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hw),
          List.getElem_replicate] at hx
        exact absurd hx List.not_mem_nil
      · rw [List.getD_eq_default _ _ (by rw [List.length_replicate]; omega)] at hx
        exact absurd hx List.not_mem_nil
    | succ u ih =>
      simp only [inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · exact ih (by omega)
      · exact mem_inNbrEdges_lt (by omega) _ _ (ih (by omega))
  exact hpref adj.length le_rfl v

/-! ### Pure `extractMinUnused` and `firstActiveTerminal` lemmas -/

private def minRankStep (rank : ℕ → ℕ) (best : Option ℕ) (v : ℕ) : Option ℕ :=
  match best with
  | none => some v
  | some b => if rank v < rank b then some v else some b

private theorem foldl_minRankStep_stay {rank : ℕ → ℕ} {p : ℕ} {l : List ℕ}
    (hmin : ∀ v ∈ l, ¬(rank v < rank p)) :
    l.foldl (minRankStep rank) (some p) = some p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, minRankStep]
    have ha := hmin a (List.mem_cons_self ..)
    simp only [ha, ↓reduceIte]
    exact ih fun v hv => hmin v (List.mem_cons_of_mem a hv)

private theorem foldl_minRankStep_eq_some {rank : ℕ → ℕ} {p : ℕ} {l : List ℕ} {acc : Option ℕ}
    (hp : p ∈ l) (hmin : ∀ v ∈ l, v ≠ p → rank p < rank v)
    (hacc : ∀ b, acc = some b → b ≠ p → rank p < rank b) :
    l.foldl (minRankStep rank) acc = some p := by
  induction l generalizing acc with
  | nil => exact absurd hp List.not_mem_nil
  | cons a rest ih =>
    simp only [List.foldl_cons]
    by_cases hap : a = p
    · subst hap
      have hstep : minRankStep rank acc a = some a := by
        cases acc with
        | none => rfl
        | some b =>
          simp only [minRankStep]
          by_cases hba : b = a
          · subst hba; simp only [lt_irrefl, ↓reduceIte]
          · simp only [hacc b rfl hba, ↓reduceIte]
      rw [hstep]
      exact foldl_minRankStep_stay fun v hv => by
        by_cases hvp : v = a
        · subst hvp; exact lt_irrefl _
        · exact Nat.not_lt.mpr (Nat.le_of_lt (hmin v (List.mem_cons_of_mem a hv) hvp))
    · have hp_rest : p ∈ rest := (List.mem_cons.mp hp).resolve_left (Ne.symm hap)
      have ha_gt : rank p < rank a := hmin a (List.mem_cons_self ..) hap
      apply ih hp_rest (fun v hv => hmin v (List.mem_cons_of_mem a hv))
      intro b hb hbp
      cases acc with
      | none =>
        simp only [minRankStep, Option.some.injEq] at hb
        rw [← hb]; exact ha_gt
      | some c =>
        simp only [minRankStep] at hb
        split_ifs at hb with hlt
        · simp only [Option.some.injEq] at hb; subst hb; exact ha_gt
        · simp only [Option.some.injEq] at hb; subst hb; exact hacc c rfl hbp

/-- If every entry of `h` is marked used, `extractMinUnused` returns `none`. -/
theorem extractMinUnused_eq_none {rank : ℕ → ℕ} {used : List Bool} {h : List ℕ}
    (hall : ∀ v ∈ h, used.getD v true = true) :
    extractMinUnused rank used h = none := by
  unfold extractMinUnused
  have hnil : (h.filter fun v => !(used.getD v true)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    simp only [hall v hv, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  rw [hnil, List.foldl_nil]

/-- If `p ∈ h` is unused and strictly minimizes `rank` among unused entries of `h`, then
`extractMinUnused rank used h = some p`. -/
theorem extractMinUnused_eq_some {rank : ℕ → ℕ} {used : List Bool} {h : List ℕ} {p : ℕ}
    (hp_mem : p ∈ h) (hp_un : used.getD p true = false)
    (hmin : ∀ v ∈ h, used.getD v true = false → v ≠ p → rank p < rank v) :
    extractMinUnused rank used h = some p := by
  refine foldl_minRankStep_eq_some ?_ ?_ ?_
  · exact List.mem_filter.mpr ⟨hp_mem, by simp only [hp_un, Bool.not_false]⟩
  · intro v hv hvp
    obtain ⟨hv_mem, hv_un⟩ := List.mem_filter.mp hv
    exact hmin v hv_mem (by simpa only [Bool.not_eq_true'] using hv_un) hvp
  · intro _ hb; exact absurd hb (by simp only [reduceCtorEq, not_false_eq_true])

/-- If all entries of `remCap` are `0`, `firstActiveTerminal remCap = none`. -/
theorem firstActiveTerminal_eq_none {remCap : List ℕ}
    (hzero : ∀ i, i < remCap.length → remCap.getD i 0 = 0) :
    firstActiveTerminal remCap = none := by
  unfold firstActiveTerminal
  rw [List.find?_eq_none]
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [hzero i hi', Nat.lt_irrefl, decide_false, Bool.false_eq_true, not_false_eq_true]

/-- If `remCap[i] > 0` and all earlier entries are `0`, `firstActiveTerminal remCap = some i`. -/
theorem firstActiveTerminal_eq_some {remCap : List ℕ} {i : ℕ}
    (hi : i < remCap.length) (hpos : 0 < remCap.getD i 0)
    (hpre : ∀ j, j < i → remCap.getD j 0 = 0) :
    firstActiveTerminal remCap = some i := by
  unfold firstActiveTerminal
  have hsplit : List.range remCap.length =
      List.range i ++ i :: (List.range (remCap.length - i - 1)).map (· + (i + 1)) := by
    refine List.ext_getElem (by
      simp only [List.length_range, List.length_append, List.length_cons, List.length_map]; omega)
      fun j hj _ => ?_
    rw [List.length_range] at hj
    rw [List.getElem_range]
    by_cases hji : j < i
    · rw [List.getElem_append_left (by rw [List.length_range]; exact hji), List.getElem_range]
    · rw [List.getElem_append_right (by rw [List.length_range]; omega)]
      simp only [List.length_range]
      by_cases heq : j = i
      · subst heq; simp only [Nat.sub_self, List.getElem_cons_zero]
      · have hsub : j - i = (j - i - 1) + 1 := by omega
        have hget : (i :: (List.range (remCap.length - i - 1)).map (· + (i + 1)))[j - i]'(by
            simp only [List.length_cons, List.length_map, List.length_range]; omega) =
            (i :: (List.range (remCap.length - i - 1)).map (· + (i + 1)))[(j - i - 1) + 1]'(by
              simp only [List.length_cons, List.length_map, List.length_range]; omega) := by
          congr 1
        rw [hget, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        omega
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp only [hpos, decide_true], List.range i,
    (List.range (remCap.length - i - 1)).map (· + (i + 1)), hsplit, ?_⟩
  intro j hj
  simp only [hpre j (List.mem_range.mp hj), Nat.lt_irrefl, decide_false, Bool.not_false]

/-- Iterating `dagStep` from a fixed point stays at that fixed point. -/
theorem dagStep_iterate_of_fixed {I : WeightedInstance} {rank : ℕ → ℕ} {inAdj : List (List ℕ)}
    {st : DAGState} (hfix : dagStep I rank inAdj st = st) (t : ℕ) :
    (dagStep I rank inAdj)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, hfix, ih]

/-- Under `I.IsValid`, `(initDAGState I inAdj).rem = I.n - I.terminals.length`. -/
theorem initDAGState_rem_eq {I : WeightedInstance} (hvalid : I.IsValid) (inAdj : List (List ℕ)) :
    (initDAGState I inAdj).rem = I.n - I.terminals.length := by
  rw [show (initDAGState I inAdj).rem =
    (List.range I.n).countP (fun v => !(I.terminals.contains v)) from rfl]
  have hcompl : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.countP p + l.countP (fun x => !p x) = l.length := by
    intro l p
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p a <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hsum := hcompl (List.range I.n) (fun v => I.terminals.contains v)
  have hlen : (List.range I.n).length = I.n := List.length_range
  have hcnt : (List.range I.n).countP (fun v => I.terminals.contains v) = I.terminals.length := by
    have hfilt : ((List.range I.n).filter (fun v => I.terminals.contains v)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have heq_set : ((List.range I.n).filter (fun v => I.terminals.contains v)).toFinset =
        I.terminals.toFinset := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.contains_iff_mem,
        and_iff_right_iff_imp]
      exact hvalid.data.terminals_lt v
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfilt, heq_set,
      List.toFinset_card_of_nodup hvalid.data.terminals_nodup]
  omega

/-! ### Deduplicated binary min-heap invariant -/

/-- Every element in `heapList` of a valid `HeapAt` is `< n`. -/
private theorem heapAt_lt_n_mem {n : ℕ} {rank : ℕ → ℕ} {hBase sz : ℕ} {mem : ℕ → ℕ}
    (h : HeapAt n rank hBase sz mem) {v : ℕ} (hv : v ∈ heapList hBase sz mem) : v < n := by
  obtain ⟨j, h1, h2, rfl⟩ := mem_heapList_iff.mp hv
  exact h.lt_n j h1 h2

/-- Invariant for heap `i` in word-RAM memory relative to the specification heap `hSpec` and
used array `used`. -/
structure HeapInv (n k m : ℕ) (rank : ℕ → ℕ) (used : List Bool) (i : ℕ)
    (hSpec : List ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The 1-indexed binary min-heap property holds at `heapDataBase + i * (n + 1)`. -/
  heap : HeapAt n rank (heapDataBase n k m + i * (n + 1))
    (mem (heapSizeBase n k m + i)) mem
  /-- The elements currently stored in the binary heap are duplicate-free. -/
  nodup : (heapList (heapDataBase n k m + i * (n + 1))
    (mem (heapSizeBase n k m + i)) mem).Nodup
  /-- Every entry of the deduplication row `inHeap[i, ·]` is `0` or `1`. -/
  in_heap_bin : ∀ u, u < n →
    mem (inHeapBase n k m + i * n + u) = 0 ∨ mem (inHeapBase n k m + i * n + u) = 1
  /-- Every element currently in the binary heap has `inHeap[i, u] = 1`. -/
  mem_imp_in_heap : ∀ u ∈ heapList (heapDataBase n k m + i * (n + 1))
    (mem (heapSizeBase n k m + i)) mem, mem (inHeapBase n k m + i * n + u) = 1
  /-- `inHeap[i, u] = 1` iff `u ∈ hSpec`. -/
  in_heap_iff_spec : ∀ u, u < n → (mem (inHeapBase n k m + i * n + u) = 1 ↔ u ∈ hSpec)
  /-- Every unused element of `hSpec` is still present in the binary heap. -/
  unused_mem_heap : ∀ u ∈ hSpec, used.getD u true = false →
    u ∈ heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i)) mem

/-- If `u < n` has `inHeap[i, u] = 0`, then heap `i` has strict room (`size < n`). -/
theorem HeapInv.room {n k m : ℕ} {rank : ℕ → ℕ} {used : List Bool} {i u : ℕ}
    {hSpec : List ℕ} {mem : ℕ → ℕ} (h : HeapInv n k m rank used i hSpec mem)
    (hu : u < n) (hzero : mem (inHeapBase n k m + i * n + u) = 0) :
    mem (heapSizeBase n k m + i) < n := by
  set hBase := heapDataBase n k m + i * (n + 1)
  set sz := mem (heapSizeBase n k m + i)
  have hu_not : u ∉ heapList hBase sz mem := fun hmem => by
    have := h.mem_imp_in_heap u hmem; omega
  have hnd : (u :: heapList hBase sz mem).Nodup := List.nodup_cons.mpr ⟨hu_not, h.nodup⟩
  have hlt : ∀ v ∈ u :: heapList hBase sz mem, v < n := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hu
    · exact heapAt_lt_n_mem h.heap hv'
  have hlen := length_le_of_nodup_lt hnd hlt
  rw [List.length_cons, length_heapList] at hlen
  omega

/-- An empty zeroed heap satisfies `HeapInv` for `hSpec = []`. -/
theorem HeapInv.empty {n k m : ℕ} {rank : ℕ → ℕ} {used : List Bool} {i : ℕ} {mem : ℕ → ℕ}
    (hsz : mem (heapSizeBase n k m + i) = 0)
    (hinH : ∀ u, u < n → mem (inHeapBase n k m + i * n + u) = 0) :
    HeapInv n k m rank used i [] mem := by
  refine ⟨hsz ▸ heapAt_zero n rank _ mem, by rw [hsz, heapList_zero]; exact List.nodup_nil,
    fun u hu => .inl (hinH u hu),
    fun u hu => by rw [hsz, heapList_zero] at hu; exact absurd hu List.not_mem_nil,
    fun u hu => by rw [hinH u hu]; simp only [zero_ne_one, List.not_mem_nil],
    fun _ hu => absurd hu List.not_mem_nil⟩

/-- Congruence and `used`-monotonicity for `HeapInv`. -/
theorem HeapInv.congr {n k m : ℕ} {rank : ℕ → ℕ} {used used' : List Bool} {i : ℕ}
    {hSpec hSpec' : List ℕ} {mem mem' : ℕ → ℕ} (h : HeapInv n k m rank used i hSpec mem)
    (hsz : mem' (heapSizeBase n k m + i) = mem (heapSizeBase n k m + i))
    (hinH : ∀ u, u < n → mem' (inHeapBase n k m + i * n + u) = mem (inHeapBase n k m + i * n + u))
    (hdata : ∀ j, 1 ≤ j → j ≤ n →
      mem' (heapDataBase n k m + i * (n + 1) + j) = mem (heapDataBase n k m + i * (n + 1) + j))
    (hspec_iff : ∀ u, u ∈ hSpec' ↔ u ∈ hSpec)
    (hused_mono : ∀ u, u ∈ hSpec' → used'.getD u true = false → used.getD u true = false) :
    HeapInv n k m rank used' i hSpec' mem' := by
  set hBase := heapDataBase n k m + i * (n + 1)
  set sz := mem (heapSizeBase n k m + i)
  have hlist_eq : heapList hBase (mem' (heapSizeBase n k m + i)) mem' = heapList hBase sz mem := by
    rw [hsz]
    exact heapList_congr fun j h1 hj => hdata j h1 (le_trans hj h.heap.size_le)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsz]
    exact h.heap.congr fun j h1 hj => hdata j h1 (le_trans hj h.heap.size_le)
  · rw [hlist_eq]; exact h.nodup
  · intro u hu; rw [hinH u hu]; exact h.in_heap_bin u hu
  · intro u hu
    rw [hlist_eq] at hu
    rw [hinH u (heapAt_lt_n_mem h.heap hu)]
    exact h.mem_imp_in_heap u hu
  · intro u hu; rw [hinH u hu, hspec_iff u]; exact h.in_heap_iff_spec u hu
  · intro u hu hun
    rw [hlist_eq]
    exact h.unused_mem_heap u ((hspec_iff u).mp hu) (hused_mono u hu hun)

/-- Pushing `u < n` via `heapPushCode` updates `HeapInv` from `hSpec` to `u :: hSpec`. -/
theorem HeapInv.push {n k m : ℕ} {rank : ℕ → ℕ} {used : List Bool} {i u : ℕ}
    {hSpec : List ℕ} {mem mem' : ℕ → ℕ} (h : HeapInv n k m rank used i hSpec mem)
    (hi : i < k) (hu : u < n)
    (hpush0 : mem (inHeapBase n k m + i * n + u) = 0 →
      mem' (inHeapBase n k m + i * n + u) = 1 ∧
      mem' (heapSizeBase n k m + i) = mem (heapSizeBase n k m + i) + 1 ∧
      HeapAt n rank (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i) + 1) mem' ∧
      (heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i) + 1) mem').Perm
        (u :: heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i)) mem))
    (hpush1 : mem (inHeapBase n k m + i * n + u) ≠ 0 → mem' = mem)
    (hout : ∀ a, a ≠ inHeapBase n k m + i * n + u → a ≠ heapSizeBase n k m + i →
      ¬(heapDataBase n k m + i * (n + 1) + 1 ≤ a ∧ a ≤ heapDataBase n k m + i * (n + 1) + n) →
      mem' a = mem a) :
    HeapInv n k m rank used i (u :: hSpec) mem' := by
  set hBase := heapDataBase n k m + i * (n + 1)
  set sz := mem (heapSizeBase n k m + i)
  by_cases hz : mem (inHeapBase n k m + i * n + u) = 0
  · obtain ⟨hin1, hsz1, hheap1, hperm1⟩ := hpush0 hz
    have hmul : i * n + n ≤ k * n := by
      calc i * n + n = (i + 1) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
    have hin_other : ∀ v, v < n → v ≠ u →
        mem' (inHeapBase n k m + i * n + v) = mem (inHeapBase n k m + i * n + v) := by
      intro v hv hvu
      apply hout _ (by omega) (by unfold inHeapBase; omega)
      intro hbad; unfold hBase heapDataBase at hbad; omega
    have hu_not : u ∉ heapList hBase sz mem := fun hmem => by
      have := h.mem_imp_in_heap u hmem; omega
    refine ⟨hsz1 ▸ hheap1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsz1]
      exact hperm1.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_not, h.nodup⟩)
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; exact .inr hin1
      · rw [hin_other v hv hvu]; exact h.in_heap_bin v hv
    · intro v hv
      rw [hsz1] at hv
      rcases List.mem_cons.mp (hperm1.mem_iff.mp hv) with rfl | hv'
      · exact hin1
      · by_cases hvu : v = u
        · subst hvu; exact hin1
        · rw [hin_other v (heapAt_lt_n_mem h.heap hv') hvu]; exact h.mem_imp_in_heap v hv'
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; simp only [hin1, List.mem_cons_self]
      · rw [hin_other v hv hvu, h.in_heap_iff_spec v hv, List.mem_cons]
        exact ⟨fun hm => .inr hm, fun hm => hm.resolve_left hvu⟩
    · intro v hv hun
      rw [hsz1]
      apply hperm1.mem_iff.mpr
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem u (h.unused_mem_heap v hv' hun)
  · have hmem_eq := hpush1 hz
    have hin1 : mem (inHeapBase n k m + i * n + u) = 1 :=
      (h.in_heap_bin u hu).resolve_left hz
    have hu_spec : u ∈ hSpec := (h.in_heap_iff_spec u hu).mp hin1
    rw [hmem_eq]
    exact h.congr rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun v => ⟨fun hv => (List.mem_cons.mp hv).elim (fun h => h ▸ hu_spec) id,
        fun hv => List.mem_cons_of_mem u hv⟩)
      (fun _ _ hun => hun)

/-- Popping a stale (already-used) root preserves `HeapInv` with the same `hSpec`. -/
theorem HeapInv.pop_stale {n k m : ℕ} {rank : ℕ → ℕ} {used : List Bool} {i : ℕ}
    {hSpec : List ℕ} {mem mem' : ℕ → ℕ} (h : HeapInv n k m rank used i hSpec mem)
    (hi : i < k)
    (hp_used : used.getD (mem (heapDataBase n k m + i * (n + 1) + 1)) true = true)
    (hsz' : mem' (heapSizeBase n k m + i) = mem (heapSizeBase n k m + i) - 1)
    (hheap' : HeapAt n rank (heapDataBase n k m + i * (n + 1))
      (mem (heapSizeBase n k m + i) - 1) mem')
    (hperm' : (mem (heapDataBase n k m + i * (n + 1) + 1) ::
      heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i) - 1) mem').Perm
      (heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i)) mem))
    (hout : ∀ a, a ≠ heapSizeBase n k m + i →
      ¬(heapDataBase n k m + i * (n + 1) + 1 ≤ a ∧ a ≤ heapDataBase n k m + i * (n + 1) + n) →
      mem' a = mem a) :
    HeapInv n k m rank used i hSpec mem' := by
  set hBase := heapDataBase n k m + i * (n + 1)
  set sz := mem (heapSizeBase n k m + i)
  set p := mem (hBase + 1)
  have hmul : i * n + n ≤ k * n := by
    calc i * n + n = (i + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
  have hin_eq : ∀ u, u < n →
      mem' (inHeapBase n k m + i * n + u) = mem (inHeapBase n k m + i * n + u) := by
    intro u hu
    apply hout _ (by unfold inHeapBase; omega)
    intro hbad; unfold hBase heapDataBase at hbad; omega
  have hnd_cons : (p :: heapList hBase (sz - 1) mem').Nodup := hperm'.nodup_iff.mpr h.nodup
  refine ⟨hsz' ▸ hheap', hsz' ▸ (List.nodup_cons.mp hnd_cons).2,
    fun u hu => by rw [hin_eq u hu]; exact h.in_heap_bin u hu, ?_,
    fun u hu => by rw [hin_eq u hu]; exact h.in_heap_iff_spec u hu, ?_⟩
  · intro u hu
    rw [hsz'] at hu
    have hu_old : u ∈ heapList hBase sz mem := hperm'.mem_iff.mp (List.mem_cons_of_mem p hu)
    rw [hin_eq u (heapAt_lt_n_mem h.heap hu_old)]
    exact h.mem_imp_in_heap u hu_old
  · intro u hu hun
    rw [hsz']
    have hu_old : u ∈ heapList hBase sz mem := h.unused_mem_heap u hu hun
    have hup : u ≠ p := fun heq => by rw [heq, hp_used] at hun; exact Bool.noConfusion hun
    exact (List.mem_cons.mp (hperm'.mem_iff.mpr hu_old)).resolve_left hup

/-- Popping an unused root `p` identifies `extractMinUnused rank used hSpec = some p` and updates
`HeapInv` to `used.set p true`. -/
theorem HeapInv.pop_unused {n k m : ℕ} {rank : ℕ → ℕ} {used : List Bool} {i : ℕ}
    {hSpec : List ℕ} {mem mem' : ℕ → ℕ} (h : HeapInv n k m rank used i hSpec mem)
    (hi : i < k) (hused_len : used.length = n) (hsz_pos : 0 < mem (heapSizeBase n k m + i))
    (hp_un : used.getD (mem (heapDataBase n k m + i * (n + 1) + 1)) true = false)
    (hspec_lt : ∀ v ∈ hSpec, v < n)
    (hrank_inj : ∀ a b, a < n → b < n → rank a = rank b → a = b)
    (hp_min : ∀ v ∈ heapList (heapDataBase n k m + i * (n + 1))
      (mem (heapSizeBase n k m + i)) mem,
      rank (mem (heapDataBase n k m + i * (n + 1) + 1)) ≤ rank v)
    (hsz' : mem' (heapSizeBase n k m + i) = mem (heapSizeBase n k m + i) - 1)
    (hheap' : HeapAt n rank (heapDataBase n k m + i * (n + 1))
      (mem (heapSizeBase n k m + i) - 1) mem')
    (hperm' : (mem (heapDataBase n k m + i * (n + 1) + 1) ::
      heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i) - 1) mem').Perm
      (heapList (heapDataBase n k m + i * (n + 1)) (mem (heapSizeBase n k m + i)) mem))
    (hout : ∀ a, a ≠ heapSizeBase n k m + i →
      ¬(heapDataBase n k m + i * (n + 1) + 1 ≤ a ∧ a ≤ heapDataBase n k m + i * (n + 1) + n) →
      mem' a = mem a) :
    extractMinUnused rank used hSpec = some (mem (heapDataBase n k m + i * (n + 1) + 1)) ∧
    HeapInv n k m rank (used.set (mem (heapDataBase n k m + i * (n + 1) + 1)) true) i hSpec
      mem' := by
  set hBase := heapDataBase n k m + i * (n + 1)
  set sz := mem (heapSizeBase n k m + i)
  set p := mem (hBase + 1)
  have hp_lt : p < n := h.heap.lt_n 1 le_rfl hsz_pos
  have hp_mem_heap : p ∈ heapList hBase sz mem :=
    hperm'.mem_iff.mp (List.mem_cons_self ..)
  have hp_spec : p ∈ hSpec :=
    (h.in_heap_iff_spec p hp_lt).mp (h.mem_imp_in_heap p hp_mem_heap)
  have hextr : extractMinUnused rank used hSpec = some p := by
    apply extractMinUnused_eq_some hp_spec hp_un
    intro v hv hv_un hvp
    have hle := hp_min v (h.unused_mem_heap v hv hv_un)
    have hne : rank p ≠ rank v := fun heq => hvp (hrank_inj p v hp_lt (hspec_lt v hv) heq).symm
    omega
  refine ⟨hextr, ?_⟩
  have hmul : i * n + n ≤ k * n := by
    calc i * n + n = (i + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
  have hin_eq : ∀ u, u < n →
      mem' (inHeapBase n k m + i * n + u) = mem (inHeapBase n k m + i * n + u) := by
    intro u hu
    apply hout _ (by unfold inHeapBase; omega)
    intro hbad; unfold hBase heapDataBase at hbad; omega
  have hnd_cons : (p :: heapList hBase (sz - 1) mem').Nodup := hperm'.nodup_iff.mpr h.nodup
  refine ⟨hsz' ▸ hheap', hsz' ▸ (List.nodup_cons.mp hnd_cons).2,
    fun u hu => by rw [hin_eq u hu]; exact h.in_heap_bin u hu, ?_,
    fun u hu => by rw [hin_eq u hu]; exact h.in_heap_iff_spec u hu, ?_⟩
  · intro u hu
    rw [hsz'] at hu
    have hu_old : u ∈ heapList hBase sz mem := hperm'.mem_iff.mp (List.mem_cons_of_mem p hu)
    rw [hin_eq u (heapAt_lt_n_mem h.heap hu_old)]
    exact h.mem_imp_in_heap u hu_old
  · intro u hu hun
    rw [hsz']
    have hu_lt : u < n := hspec_lt u hu
    rw [getD_set_eq used (by rw [hused_len]; exact hp_lt) (by rw [hused_len]; exact hu_lt)] at hun
    by_cases hup : u = p
    · subst hup; simp only [↓reduceIte, Bool.true_eq_false] at hun
    · simp only [hup, ↓reduceIte] at hun
      have hu_old : u ∈ heapList hBase sz mem := h.unused_mem_heap u hu hun
      exact (List.mem_cons.mp (hperm'.mem_iff.mpr hu_old)).resolve_left hup

/-- When heap `i` has size `0`, `extractMinUnused rank used hSpec = none`. -/
theorem HeapInv.empty_extractMinUnused {n k m : ℕ} {rank : ℕ → ℕ} {used : List Bool} {i : ℕ}
    {hSpec : List ℕ} {mem : ℕ → ℕ} (h : HeapInv n k m rank used i hSpec mem)
    (hsz0 : mem (heapSizeBase n k m + i) = 0) :
    extractMinUnused rank used hSpec = none := by
  apply extractMinUnused_eq_none
  intro v hv
  cases hbv : used.getD v true with
  | true => rfl
  | false =>
    have hmem := h.unused_mem_heap v hv hbv
    rw [hsz0, heapList_zero] at hmem
    exact absurd hmem List.not_mem_nil

/-! ### Structural `DAGState` invariant -/

/-- Structural length and range invariant on `DAGState`. -/
structure DAGValid (I : WeightedInstance) (st : DAGState) : Prop where
  /-- `part` has length `I.n`. -/
  part_len : st.part.length = I.n
  /-- `used` has length `I.n`. -/
  used_len : st.used.length = I.n
  /-- `remCap` has length `I.terminals.length`. -/
  remCap_len : st.remCap.length = I.terminals.length
  /-- `heaps` has length `I.terminals.length`. -/
  heaps_len : st.heaps.length = I.terminals.length
  /-- Every entry in every specification heap is `< I.n`. -/
  heaps_lt : ∀ i, i < I.terminals.length → ∀ u ∈ st.heaps.getD i [], u < I.n
  /-- Remaining count `rem` is at most `I.n`. -/
  rem_le : st.rem ≤ I.n

/-- `initDAGState` satisfies `DAGValid` under `I.IsValid`. -/
theorem dagValid_init {I : WeightedInstance} (hvalid : I.IsValid) :
    DAGValid I (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)) := by
  refine ⟨List.length_range, by simp only [initDAGState, List.length_map, List.length_range],
    hvalid.data.capacities_length, by simp only [initDAGState, List.length_map], ?_, ?_⟩
  · intro i hi u hu
    have hget : (I.terminals.map fun t =>
        (nonTerminalInNeighbors I.adj I.terminals).getD t []).getD i [] =
        (nonTerminalInNeighbors I.adj I.terminals).getD (I.terminals[i]'hi) [] := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    rw [show (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).heaps =
        I.terminals.map (fun t => (nonTerminalInNeighbors I.adj I.terminals).getD t []) from rfl,
      hget] at hu
    exact mem_nonTerminalInNeighbors_lt I.adj I.terminals _ u hu
  · rw [initDAGState_rem_eq hvalid]; omega

/-- Advancing one contraction step preserves `DAGValid`. -/
theorem dagValid_contract {I : WeightedInstance} {st : DAGState} (hv : DAGValid I st)
    {i p : ℕ} (hi : i < I.terminals.length) :
    DAGValid I
      { part := st.part.set p (I.terminals.getD i 0)
        used := st.used.set p true
        remCap := st.remCap.set i (st.remCap.getD i 0 - I.weights.getD p 0)
        heaps := st.heaps.set i ((nonTerminalInNeighbors I.adj I.terminals).getD p [] ++
          st.heaps.getD i [])
        rem := st.rem - 1 } := by
  refine ⟨by rw [List.length_set, hv.part_len], by rw [List.length_set, hv.used_len],
    by rw [List.length_set, hv.remCap_len], by rw [List.length_set, hv.heaps_len], ?_,
    by dsimp only; have := hv.rem_le; omega⟩
  intro j hj u hu
  rw [getD_set_eq st.heaps (by rw [hv.heaps_len]; exact hi) (by rw [hv.heaps_len]; exact hj)] at hu
  split_ifs at hu with hji
  · rcases List.mem_append.mp hu with h1 | h2
    · exact mem_nonTerminalInNeighbors_lt I.adj I.terminals p u h1
    · exact hv.heaps_lt i hi u h2
  · exact hv.heaps_lt j hj u hu

/-! ### Amortized potential quantities -/

/-- Total number of entries currently stored across all `k` binary heaps. -/
@[expose] def totalHeapSize (n k m : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (Finset.range k).sum fun i => mem (heapSizeBase n k m + i)

/-- Total number of reverse edges leaving unused vertices (`used[v] = false`). -/
@[expose] def unscannedEdges (I : WeightedInstance) (used : List Bool) : ℕ :=
  (Finset.range I.n).sum fun v =>
    if used.getD v true then 0 else revDegOf I.adj I.terminals v

/-- `totalHeapSize` is `0` when all `heapSize[i]` are `0`. -/
theorem totalHeapSize_zero {n k m : ℕ} {mem : ℕ → ℕ}
    (hz : ∀ i, i < k → mem (heapSizeBase n k m + i) = 0) :
    totalHeapSize n k m mem = 0 :=
  Finset.sum_eq_zero fun i hi => hz i (Finset.mem_range.mp hi)

/-- `totalHeapSize` is unchanged when `heapSize[j]` is unchanged for all `j < k`. -/
theorem totalHeapSize_congr {n k m : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ j, j < k → mem₁ (heapSizeBase n k m + j) = mem₂ (heapSizeBase n k m + j)) :
    totalHeapSize n k m mem₁ = totalHeapSize n k m mem₂ :=
  Finset.sum_congr rfl fun j hj => heq j (Finset.mem_range.mp hj)

/-- Updating `heapSize[i]` to `heapSize[i] + 1` increases `totalHeapSize` by `1`. -/
theorem totalHeapSize_inc {n k m i : ℕ} {mem₁ mem₂ : ℕ → ℕ} (hi : i < k)
    (hself : mem₂ (heapSizeBase n k m + i) = mem₁ (heapSizeBase n k m + i) + 1)
    (hother : ∀ j, j < k → j ≠ i → mem₂ (heapSizeBase n k m + j) = mem₁ (heapSizeBase n k m + j)) :
    totalHeapSize n k m mem₂ = totalHeapSize n k m mem₁ + 1 := by
  unfold totalHeapSize
  have hi_mem : i ∈ Finset.range k := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem, hself]
  have hrest : ((Finset.range k).erase i).sum (fun j => mem₂ (heapSizeBase n k m + j)) =
      ((Finset.range k).erase i).sum (fun j => mem₁ (heapSizeBase n k m + j)) :=
    Finset.sum_congr rfl fun j hj =>
      hother j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  rw [hrest]; omega

/-- Updating `heapSize[i]` from `sz > 0` to `sz - 1` decreases `totalHeapSize` by `1`. -/
theorem totalHeapSize_dec {n k m i : ℕ} {mem₁ mem₂ : ℕ → ℕ} (hi : i < k)
    (hpos : 0 < mem₁ (heapSizeBase n k m + i))
    (hself : mem₂ (heapSizeBase n k m + i) = mem₁ (heapSizeBase n k m + i) - 1)
    (hother : ∀ j, j < k → j ≠ i → mem₂ (heapSizeBase n k m + j) = mem₁ (heapSizeBase n k m + j)) :
    totalHeapSize n k m mem₂ + 1 = totalHeapSize n k m mem₁ := by
  unfold totalHeapSize
  have hi_mem : i ∈ Finset.range k := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem, hself]
  have hrest : ((Finset.range k).erase i).sum (fun j => mem₂ (heapSizeBase n k m + j)) =
      ((Finset.range k).erase i).sum (fun j => mem₁ (heapSizeBase n k m + j)) :=
    Finset.sum_congr rfl fun j hj =>
      hother j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  rw [hrest]; omega

/-- Marking an unused vertex `p < I.n` as used decreases `unscannedEdges` by `revDegOf p`. -/
theorem unscannedEdges_set_true {I : WeightedInstance} {used : List Bool} {p : ℕ}
    (hlen : used.length = I.n) (hp : p < I.n) (hun : used.getD p true = false) :
    unscannedEdges I (used.set p true) + revDegOf I.adj I.terminals p = unscannedEdges I used := by
  unfold unscannedEdges
  have hp_mem : p ∈ Finset.range I.n := Finset.mem_range.mpr hp
  rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ _ hp_mem]
  have hself1 :
      (if (used.set p true).getD p true then 0 else revDegOf I.adj I.terminals p) = 0 := by
    rw [getD_set_eq used (by omega) (by omega)]; simp only [↓reduceIte]
  have hself2 : (if used.getD p true then 0 else revDegOf I.adj I.terminals p) =
      revDegOf I.adj I.terminals p := by
    simp only [hun, Bool.false_eq_true, ↓reduceIte]
  have hrest : ((Finset.range I.n).erase p).sum
      (fun v => if (used.set p true).getD v true then 0 else revDegOf I.adj I.terminals v) =
      ((Finset.range I.n).erase p).sum
      (fun v => if used.getD v true then 0 else revDegOf I.adj I.terminals v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_lt : v < I.n := Finset.mem_range.mp (Finset.mem_of_mem_erase hv)
    have hvp : v ≠ p := Finset.ne_of_mem_erase hv
    rw [getD_set_eq used (by omega) (by omega)]; simp only [hvp, ↓reduceIte]
  rw [hself1, hself2, hrest]; omega

/-- `(Finset.range v).sum (revDegOf adj ts) = revOffset adj ts v`. -/
theorem finset_sum_revDegOf_eq_revOffset (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (Finset.range v).sum (revDegOf adj ts) = revOffset adj ts v := by
  induction v with
  | zero => rw [Finset.sum_range_zero, revOffset_zero]
  | succ v ih => rw [Finset.sum_range_succ, revOffset_succ, ih]

/-- Summing `revDegOf` over terminals equals summing over `v < I.n` filtered by membership in
`I.terminals`. -/
private theorem sum_term_revDeg_eq {I : WeightedInstance} (hvalid : I.IsValid) :
    (Finset.range I.terminals.length).sum
      (fun i => revDegOf I.adj I.terminals (I.terminals.getD i 0)) =
    (Finset.range I.n).sum fun v =>
      if I.terminals.contains v then revDegOf I.adj I.terminals v else 0 := by
  have hfilt : (Finset.range I.n).filter (fun v => I.terminals.contains v) =
      I.terminals.toFinset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, List.contains_iff_mem, List.mem_toFinset,
      and_iff_right_iff_imp]
    exact hvalid.data.terminals_lt v
  rw [← Finset.sum_filter, hfilt]
  refine Finset.sum_bij (fun i _ => I.terminals.getD i 0) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hi']
    exact List.mem_toFinset.mpr (List.getElem_mem hi')
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp hi₁
    have h2 := Finset.mem_range.mp hi₂
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
    exact (List.Nodup.getElem_inj_iff hvalid.data.terminals_nodup).mp heq
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    exact ⟨i, Finset.mem_range.mpr hi, List.getD_eq_getElem _ _ hi⟩
  · intro _ _; rfl

/-- The sum of terminal reverse degrees plus initial `unscannedEdges` is at most `I.m`. -/
theorem sum_term_revDeg_add_unscanned_le {I : WeightedInstance} (hvalid : I.IsValid) :
    (Finset.range I.terminals.length).sum
      (fun i => revDegOf I.adj I.terminals (I.terminals.getD i 0)) +
    unscannedEdges I (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used ≤ I.m := by
  have hunsc : unscannedEdges I
      (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used =
      (Finset.range I.n).sum fun v =>
        if I.terminals.contains v then 0 else revDegOf I.adj I.terminals v := by
    unfold unscannedEdges
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := Finset.mem_range.mp hv
    have hget : (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).used.getD v true =
        I.terminals.contains v := by
      dsimp only [initDAGState]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv'),
        List.getElem_map, List.getElem_range]
    rw [hget]
  rw [sum_term_revDeg_eq hvalid, hunsc, ← Finset.sum_add_distrib]
  have hcomb : (Finset.range I.n).sum (fun v =>
      (if I.terminals.contains v then revDegOf I.adj I.terminals v else 0) +
      (if I.terminals.contains v then 0 else revDegOf I.adj I.terminals v)) =
      (Finset.range I.n).sum (revDegOf I.adj I.terminals) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  rw [hcomb, finset_sum_revDegOf_eq_revOffset]
  exact revOffset_n_le_m I.adj I.terminals

end Papers.arxiv_2608_30945.DAGProgram

end
