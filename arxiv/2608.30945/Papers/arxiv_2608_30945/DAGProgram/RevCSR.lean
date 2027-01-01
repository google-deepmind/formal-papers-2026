/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.CountDegs

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Reverse CSR edge filling and combined preprocessing pass (`O(1 + n + m)`)

This file implements and verifies `fillRevEdgesCode`, which fills `revEdge` with the reverse of
`nonTerminalInNeighbors I.adj I.terminals`, and composes it with `countDegsCode` and
`revPrefixSumCode` into `buildRevAndInDegCode` (`37 * n + 28 * m + 12` instructions).
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

open Cslib.WordRAM
open Reg

/-! ### Pass 3: `fillRevEdgesCode` -/

/-- Partial reverse-CSR memory invariant for `acc : List (List ℕ)`. -/
private structure PartialRevCSR (I : WeightedInstance) (acc : List (List ℕ))
    (mem : ℕ → ℕ) : Prop where
  cur : ∀ v, v < I.n → mem (revCurBase I.n I.terminals.length I.m + v) =
    revOffset I.adj I.terminals v + (acc.getD v []).length
  edges : ∀ v, v < I.n → ∀ t (ht : t < (acc.getD v []).length),
    mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
      (acc.getD v []).reverse[t]'(by rw [List.length_reverse]; exact ht)

/-- Inner loop of `fillRevEdgesCode`. -/
@[expose] def fillRevEdgesInner : Code .standard 40 :=
  ram[
    while rJ < rJEnd do [
      rVal1 ← rEdgeB + rJ;
      rVal1 ← *rVal1;
      rKey1 ← rRevCurB + rVal1;
      rKey2 ← *rKey1;
      rVal2 ← rRevEdgeB + rKey2;
      *rVal2 ← rPos;
      rKey2 ← rKey2 + cOne;
      *rKey1 ← rKey2;
      rJ ← rJ + cOne
    ]
  ]

/-- Fills `revEdge` with the non-terminal in-neighbours of each vertex (in reverse of
`nonTerminalInNeighbors`). -/
@[expose] def fillRevEdgesCode : Code .standard 40 :=
  ram[
    rPos ← cZero;
    while rPos < rN do [
      rVal1 ← rIsTermB + rPos;
      rVal1 ← *rVal1;
      if rVal1 = cZero then [
        rVal1 ← rFwdOffB + rPos;
        rJ ← *rVal1;
        rVal1 ← rVal1 + cOne;
        rJEnd ← *rVal1;
        ⟪fillRevEdgesInner⟫
      ] else [
        rVal1 ← rVal1
      ];
      rPos ← rPos + cOne
    ]
  ]

/-- `fillRevEdgesCode` is `rand`-free. -/
theorem isRandFree_fillRevEdgesCode : fillRevEdgesCode.IsRandFree := by decide +kernel

/-- Preserves the `edges` entry for any vertex `z ≠ v` when appending `u` to bucket `v`. -/
private theorem partialRevCSR_step_ne {I : WeightedInstance} {u v z t : ℕ} {es : List ℕ}
    {acc : List (List ℕ)} {mem : ℕ → ℕ} (hv_lt : v < I.n) (hz : z < I.n) (hzv : z ≠ v)
    (hlen : acc.length = I.n) (hpart : PartialRevCSR I acc mem)
    (hcur_le : (acc.getD v []).length + 1 ≤ revDegOf I.adj I.terminals v)
    (hbound1 : ∀ z, z < I.n →
      ((inNbrEdges I.n u es (acc.set v (u :: acc.getD v []))).getD z []).length ≤
        revDegOf I.adj I.terminals z)
    (ht : t < ((acc.set v (u :: acc.getD v [])).getD z []).length) :
    Function.update mem (revEdgeBase I.n I.terminals.length I.m +
        (revOffset I.adj I.terminals v + (acc.getD v []).length)) u
      (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals z + t) =
      ((acc.set v (u :: acc.getD v [])).getD z []).reverse[t]'(by
        rw [List.length_reverse]; exact ht) := by
  have hget_z := getD_set_eq acc (v := v) (w := z) (by omega) (by omega) (u :: acc.getD v []) []
  have ht' : t < (acc.getD z []).length := by simpa only [hget_z, hzv, ↓reduceIte] using ht
  have hget_rev : ((acc.set v (u :: acc.getD v [])).getD z []).reverse[t]'(by
        rw [List.length_reverse]; exact ht) =
      (acc.getD z []).reverse[t]'(by rw [List.length_reverse]; exact ht') := by
    simp only [hget_z, hzv, ↓reduceIte]
  rw [hget_rev]
  have hzb : t < revDegOf I.adj I.terminals z := by
    have h1 := length_getD_inNbrEdges_le I.n u es (acc.set v (u :: acc.getD v []))
      (by rw [List.length_set, hlen]) z
    rw [getD_set_eq acc (by omega) (by omega)] at h1; simp only [hzv, ↓reduceIte] at h1
    exact lt_of_lt_of_le ht' (h1.trans (hbound1 z hz))
  have hne_slot : revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals z + t ≠
      revEdgeBase I.n I.terminals.length I.m +
        (revOffset I.adj I.terminals v + (acc.getD v []).length) := by
    rcases Nat.lt_or_gt_of_ne hzv with hlt | hgt
    · have := revOffset_succ I.adj I.terminals z
      have := revOffset_mono I.adj I.terminals (by omega : z + 1 ≤ v); omega
    · have := revOffset_succ I.adj I.terminals v
      have := revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ z); omega
  rw [Function.update_of_ne hne_slot]; exact hpart.edges z hz t ht'

/-- Appending `u` into `v`'s reverse-CSR bucket preserves `PartialRevCSR`. -/
private theorem partialRevCSR_step {I : WeightedInstance} {u v : ℕ} {es : List ℕ}
    {acc : List (List ℕ)} {mem mem' : ℕ → ℕ} (hv_lt : v < I.n) (hlen : acc.length = I.n)
    (hpart : PartialRevCSR I acc mem)
    (hcur_le : (acc.getD v []).length + 1 ≤ revDegOf I.adj I.terminals v)
    (hbound1 : ∀ z, z < I.n →
      ((inNbrEdges I.n u es (acc.set v (u :: acc.getD v []))).getD z []).length ≤
        revDegOf I.adj I.terminals z)
    (hmem : mem' = Function.update
      (Function.update mem (revEdgeBase I.n I.terminals.length I.m +
        (revOffset I.adj I.terminals v + (acc.getD v []).length)) u)
      (revCurBase I.n I.terminals.length I.m + v)
      (revOffset I.adj I.terminals v + (acc.getD v []).length + 1)) :
    PartialRevCSR I (acc.set v (u :: acc.getD v [])) mem' := by
  have hdisj_rc_re : revCurBase I.n I.terminals.length I.m + I.n ≤
      revEdgeBase I.n I.terminals.length I.m := by simp only [revEdgeBase]; omega
  constructor
  · intro z hz
    rw [hmem, getD_set_eq acc (by omega) (by omega)]
    by_cases hzv : z = v
    · subst hzv; simp only [Function.update_self, ↓reduceIte, List.length_cons]; omega
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simp only [hzv, ↓reduceIte]; exact hpart.cur z hz
  · intro z hz t ht
    rw [hmem, Function.update_of_ne (by omega)]
    by_cases hzv : z = v
    · subst hzv
      have hget_z := getD_set_eq acc (v := z) (w := z) (by omega) (by omega) (u :: acc.getD z []) []
      have ht' : t < (acc.getD z []).length + 1 := by
        simpa only [hget_z, ↓reduceIte, List.length_cons] using ht
      have hget_rev : ((acc.set z (u :: acc.getD z [])).getD z []).reverse[t]'(by
            rw [List.length_reverse]; exact ht) =
          ((acc.getD z []).reverse ++ [u])[t]'(by
            rw [List.length_append, List.length_reverse, List.length_singleton]; exact ht') := by
        simp only [hget_z, ↓reduceIte, List.reverse_cons]
      rw [hget_rev]
      by_cases htl : t = (acc.getD z []).length
      · subst htl
        rw [Nat.add_assoc, Function.update_self,
          List.getElem_append_right (by rw [List.length_reverse])]
        simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton]
      · have hlt : t < (acc.getD z []).length := by omega
        rw [Function.update_of_ne (by omega),
          List.getElem_append_left (by rw [List.length_reverse]; exact hlt)]
        exact hpart.edges z hz t hlt
    · exact partialRevCSR_step_ne hv_lt hz hzv hlen hpart hcur_le hbound1 ht

/-- Bounds needed for one step of `fillRevEdgesInner`. -/
private structure FillRevInnerBounds (I : WeightedInstance) (w u off v : ℕ)
    (acc : List (List ℕ)) : Prop where
  cur_le : (acc.getD v []).length + 1 ≤ revDegOf I.adj I.terminals v
  slot_lt : revOffset I.adj I.terminals v + (acc.getD v []).length < I.m
  f1 : Fits w (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off))
  f2 : Fits w (revCurBase I.n I.terminals.length I.m + v)
  f3 : Fits w (revEdgeBase I.n I.terminals.length I.m +
    (revOffset I.adj I.terminals v + (acc.getD v []).length))
  f4 : Fits w (revOffset I.adj I.terminals v + (acc.getD v []).length + 1)
  f5 : Fits w (fwdOffset I.adj u + off + 1)
  disj_out_rc : outBase I.n I.terminals.length I.m ≤ revCurBase I.n I.terminals.length I.m
  disj_rc_re : revCurBase I.n I.terminals.length I.m + I.n ≤ revEdgeBase I.n I.terminals.length I.m

/-- Proves `FillRevInnerBounds` for one reverse-edge write of `fillRevEdgesInner`. -/
private theorem fillRevInnerBounds_mk {I : WeightedInstance} {w u off v : ℕ} {es : List ℕ}
    {acc : List (List ℕ)} (hfit : FitsEnvelope I w) (hu : u < I.adj.length) (hv_lt : v < I.n)
    (hoff : off + (es.length + 1) = I.adj[u].length) (hlen : acc.length = I.n)
    (hbound : ∀ z, z < I.n →
      ((inNbrEdges I.n u (v :: es) acc).getD z []).length ≤ revDegOf I.adj I.terminals z) :
    FillRevInnerBounds I w u off v acc := by
  have hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m := by
    rw [← fwdOffset_succ hu]
    have h1 := fwdOffset_mono I.adj (by omega : u + 1 ≤ I.adj.length)
    rw [fwdOffset_length] at h1; exact h1
  have hcur_le : (acc.getD v []).length + 1 ≤ revDegOf I.adj I.terminals v := by
    have h1 := length_getD_inNbrEdges_le I.n u es (acc.set v (u :: acc.getD v []))
      (by rw [List.length_set, hlen]) v
    have h2 := hbound v hv_lt; rw [inNbrEdges_cons] at h2; simp only [hv_lt, ↓reduceIte] at h2
    rw [getD_set_eq acc (by omega) (by omega)] at h1
    simp only [↓reduceIte, List.length_cons] at h1; exact h1.trans h2
  have hslot_lt : revOffset I.adj I.terminals v + (acc.getD v []).length < I.m := by
    have h1 := revOffset_succ I.adj I.terminals v
    have h2 : revOffset I.adj I.terminals (v + 1) ≤ I.m :=
      (revOffset_mono I.adj I.terminals (by omega : v + 1 ≤ I.n)).trans
        (revOffset_n_le_m I.adj I.terminals)
    omega
  have htop := topAddr_eq I.n I.terminals.length I.m
  have hdisj_rc_re : revCurBase I.n I.terminals.length I.m + I.n ≤
      revEdgeBase I.n I.terminals.length I.m := by simp only [revEdgeBase]; omega
  have hre_top : revEdgeBase I.n I.terminals.length I.m + I.m ≤
      topAddr I.n I.terminals.length I.m := by
    simp only [topAddr, heapDataBase, inHeapBase, heapSizeBase, remCapBase, usedBase]; omega
  exact ⟨hcur_le, hslot_lt, hfit.of_le (by simp only [edgeBase]; omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    by simp only [revCurBase, revOffBase, rankBase, queueBase, inDegBase, fwdOffBase, isTermBase,
      partBase]; omega, hdisj_rc_re⟩

/-- Reads the next outgoing edge target `v` and unfolds one step of `inNbrEdges`. -/
private theorem fillRevEdgesInner_step_setup {I : WeightedInstance} {u off v : ℕ} {es : List ℕ}
    {acc : List (List ℕ)} {mem : ℕ → ℕ} (hvalid : I.IsValid) (hu : u < I.adj.length)
    (hoff : off + (es.length + 1) = I.adj[u].length)
    (hget : ∀ q (hq : q < (v :: es).length),
      I.adj[u][off + q]'(by simp only [List.length_cons] at hq; omega) = (v :: es)[q])
    (hbound : ∀ z, z < I.n →
      ((inNbrEdges I.n u (v :: es) acc).getD z []).length ≤ revDegOf I.adj I.terminals z)
    (hin : InputMem I mem) :
    v < I.n ∧ mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v ∧
      inNbrEdges I.n u (v :: es) acc = inNbrEdges I.n u es (acc.set v (u :: acc.getD v [])) ∧
      (∀ z, z < I.n →
        ((inNbrEdges I.n u es (acc.set v (u :: acc.getD v []))).getD z []).length ≤
          revDegOf I.adj I.terminals z) := by
  have hv_eq : I.adj[u][off]'(by omega) = v := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using hget 0 (Nat.zero_lt_succ _)
  have hv_lt : v < I.n :=
    hvalid.data.adj_lt I.adj[u] (List.getElem_mem hu) v (hv_eq ▸ List.getElem_mem (by omega))
  have hedge : mem (edgeBase I.n I.terminals.length I.m + (fwdOffset I.adj u + off)) = v := by
    have hfo_u1 : fwdOffset I.adj u + I.adj[u].length ≤ I.m := by
      rw [← fwdOffset_succ hu]
      have h1 := fwdOffset_mono I.adj (by omega : u + 1 ≤ I.adj.length)
      rw [fwdOffset_length] at h1; exact h1
    rw [hin.edge _ (by omega), getElem_flatten_fwdOffset hu (by omega), hv_eq]
  have hstep_n : inNbrEdges I.n u (v :: es) acc =
      inNbrEdges I.n u es (acc.set v (u :: acc.getD v [])) := by
    rw [inNbrEdges_cons]; simp only [hv_lt, ↓reduceIte]
  exact ⟨hv_lt, hedge, hstep_n, fun z hz => by rw [← hstep_n]; exact hbound z hz⟩

/-- Specification of `fillRevEdgesInner`. -/
private theorem fillRevEdgesInner_spec {I : WeightedInstance} {w u : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (hu : u < I.adj.length) :
    ∀ (es : List ℕ) (off : ℕ) (acc : List (List ℕ)) (x : Data 40)
      (hoff : off + es.length = I.adj[u].length),
      (∀ q (hq : q < es.length), I.adj[u][off + q]'(by omega) = es[q]) →
      acc.length = I.n →
      (∀ v, v < I.n →
        ((inNbrEdges I.n u es acc).getD v []).length ≤ revDegOf I.adj I.terminals v) →
      LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      PartialRevCSR I acc x.mem → x.regs rPos = u →
      x.regs rJ = fwdOffset I.adj u + off →
      x.regs rJEnd = fwdOffset I.adj u + I.adj[u].length →
      ∃ y, ExecWithin w fillRevEdgesInner x y (11 * es.length + 2) ∧
        PartialRevCSR I (inNbrEdges I.n u es acc) y.mem ∧
        (∀ a, ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
            a < revCurBase I.n I.terminals.length I.m + I.n) →
          ¬(revEdgeBase I.n I.terminals.length I.m ≤ a ∧
            a < revEdgeBase I.n I.terminals.length I.m + I.m) → y.mem a = x.mem a) ∧
        (∀ r : Fin 40, r.val < 36 → r ≠ rJ → y.regs r = x.regs r) := by
  intro es; induction es with
  | nil =>
    intro off acc x hoff _ _ _ _ _ hpart _ hj hje
    simp only [List.length_nil, Nat.add_zero] at hoff
    exact ⟨x, (ExecWithin.loop_exit (by simp only [Cond.Holds]; omega)).mono (by omega),
      hpart, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons v es ih =>
    intro off acc x hoff hget hlen hbound hL hin hpart hpos hj hje
    simp only [List.length_cons] at hoff
    obtain ⟨hv_lt, hedge, hstep_n, hbound1⟩ :=
      fillRevEdgesInner_step_setup hvalid hu hoff hget hbound hin
    obtain ⟨hcur_le, hslot_lt, hf1, hf2, hf3, hf4, hf5, hdisj_out_rc, hdisj_rc_re⟩ :=
      fillRevInnerBounds_mk hfit hu hv_lt hoff hlen hbound
    apply WP.exists_execWithin; unfold fillRevEdgesInner
    apply WP.loop_iter (by simp only [Cond.Holds]; omega)
    wram_exec [hL.regs_cOne_eq, hL.regs_rEdgeB_eq, hL.regs_rRevCurB_eq, hL.regs_rRevEdgeB_eq, hpos,
      hj, hedge, hpart.cur v hv_lt]
    apply WP.name; intro s₁ hs₁
    have hmem_s₁ : s₁.mem = Function.update (Function.update x.mem
        (revEdgeBase I.n I.terminals.length I.m +
          (revOffset I.adj I.terminals v + (acc.getD v []).length)) u)
        (revCurBase I.n I.terminals.length I.m + v)
        (revOffset I.adj I.terminals v + (acc.getD v []).length + 1) := by
      subst hs₁; simp only [Data.set_mem, Data.write_mem]
    obtain ⟨y, hy_ex, hy_part, hy_out, hy_reg⟩ :=
      ih (off + 1) (acc.set v (u :: acc.getD v [])) s₁ (by omega)
        (fun q hq => by
          have h1 := hget (q + 1) (by simp only [List.length_cons]; omega)
          simp only [List.getElem_cons_succ] at h1
          simpa only [Nat.add_assoc, Nat.add_comm 1 q] using h1)
        (by rw [List.length_set, hlen]) hbound1
        (hL.of_eq fun r hr => by subst hs₁; wram_simp)
        (hin.of_eq_below fun a ha => by
          rw [hmem_s₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
        (partialRevCSR_step hv_lt hlen hpart hcur_le hbound1 hmem_s₁)
        (by subst hs₁; wram_simp [hpos]) (by rw [hs₁, Data.set_regs_self, Nat.add_assoc])
        (by subst hs₁; wram_simp [hje])
    apply WP.of_execWithin hy_ex
    refine ⟨by simp only [List.length_cons]; omega, hstep_n.symm ▸ hy_part, fun a ha1 ha2 => by
        rw [hy_out a ha1 ha2, hmem_s₁, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)],
      fun r hr hne => (hy_reg r hr hne).trans (by subst hs₁; wram_simp [hne])⟩

/-- Postcondition of the outer loop of `fillRevEdgesCode`. -/
private def FillRevEdgesOuterPost (I : WeightedInstance) (w rem u : ℕ) (x : Data 40) : Prop :=
  ∃ y, ExecWithin w
      (ram[
        while rPos < rN do [
          rVal1 ← rIsTermB + rPos; rVal1 ← *rVal1;
          if rVal1 = cZero then [
            rVal1 ← rFwdOffB + rPos; rJ ← *rVal1; rVal1 ← rVal1 + cOne; rJEnd ← *rVal1;
            ⟪fillRevEdgesInner⟫
          ] else [rVal1 ← rVal1];
          rPos ← rPos + cOne
        ]
      ]) x y (14 * rem + 11 * (I.m - fwdOffset I.adj u) + 2) ∧
    PartialRevCSR I (nonTerminalInNeighbors I.adj I.terminals) y.mem ∧
    (∀ a, ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
        a < revCurBase I.n I.terminals.length I.m + I.n) →
      ¬(revEdgeBase I.n I.terminals.length I.m ≤ a ∧
        a < revEdgeBase I.n I.terminals.length I.m + I.m) → y.mem a = x.mem a) ∧
    (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r)

/-- Address-fit bounds for one iteration of `fillRevEdgesOuter`. -/
private theorem fillRevOuter_fits {I : WeightedInstance} {w u : ℕ}
    (hfit : FitsEnvelope I w) (hu : u < I.n) :
    Fits w (isTermBase I.n I.terminals.length I.m + u) ∧
    Fits w (fwdOffBase I.n I.terminals.length I.m + u) ∧
    Fits w (fwdOffBase I.n I.terminals.length I.m + u + 1) ∧
    Fits w (u + 1) := by
  have htop := topAddr_eq I.n I.terminals.length I.m
  exact ⟨hfit.of_le (by simp only [isTermBase, partBase, outBase]; omega),
    hfit.of_le (by simp only [fwdOffBase, isTermBase, partBase, outBase]; omega),
    hfit.of_le (by simp only [fwdOffBase, isTermBase, partBase, outBase]; omega),
    hfit.of_le (by omega)⟩

/-- Transfers input, `isTerm`, and `fwdOff` memory invariants below `revCurBase`. -/
private theorem fillRevOuter_frame {I : WeightedInstance} {mem0 mem1 : ℕ → ℕ}
    (hin : InputMem I mem0)
    (hit : ∀ v, v < I.n → mem0 (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → mem0 (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hbelow : ∀ a, a < revCurBase I.n I.terminals.length I.m → mem1 a = mem0 a) :
    InputMem I mem1 ∧
      (∀ v, v < I.n → mem1 (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) ∧
      (∀ v, v ≤ I.n → mem1 (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) :=
  ⟨hin.of_eq_below fun a ha => hbelow a (by
      simp only [revCurBase, revOffBase, rankBase, queueBase, inDegBase, fwdOffBase, isTermBase,
        partBase]; omega),
    fun v hv => (hbelow _ (by
      simp only [revCurBase, revOffBase, rankBase, queueBase, inDegBase, fwdOffBase]
      omega)).trans (hit v hv),
    fun v hv => (hbelow _ (by
      simp only [revCurBase, revOffBase, rankBase, queueBase, inDegBase]; omega)).trans (hfo v hv)⟩

/-- Non-terminal iteration of `fillRevEdgesOuter`. -/
private theorem fillRevEdgesOuter_nonterm_step {I : WeightedInstance} {w rem u : ℕ} {x : Data 40}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) (hu : u < I.adj.length)
    (htu' : I.terminals.contains u = false) (hfo_le : fwdOffset I.adj (u + 1) ≤ I.m)
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hpart : PartialRevCSR I (inNbrPrefix I.adj I.terminals u) x.mem) (hpos : x.regs rPos = u)
    (hstep_n' : inNbrPrefix I.adj I.terminals (u + 1) =
      inNbrEdges I.n u I.adj[u] (inNbrPrefix I.adj I.terminals u))
    (hih : ∀ s₃, LayoutRegs I.n I.terminals.length I.m s₃ → InputMem I s₃.mem →
      (∀ v, v < I.n → s₃.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v ≤ I.n → s₃.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) →
      PartialRevCSR I (inNbrPrefix I.adj I.terminals (u + 1)) s₃.mem →
      s₃.regs rPos = u + 1 → FillRevEdgesOuterPost I w rem (u + 1) s₃) :
    FillRevEdgesOuterPost I w (rem + 1) u x := by
  have hun : u < I.n := hu
  have hfo_succ := fwdOffset_succ hu
  obtain ⟨hf1, hf2, hf3, hf4⟩ := fillRevOuter_fits hfit hun
  have hfo_u1 : x.mem (fwdOffBase I.n I.terminals.length I.m + u + 1) =
      fwdOffset I.adj u + I.adj[u].length := by
    rw [Nat.add_assoc, hfo (u + 1) (by omega), hfo_succ]
  have hz0 : (if I.terminals.contains u = true then 1 else 0) = 0 := by
    simp only [htu', Bool.false_eq_true, ↓reduceIte]
  have hbound : ∀ v, v < I.n →
      ((inNbrEdges I.n u I.adj[u] (inNbrPrefix I.adj I.terminals u)).getD v []).length ≤
        revDegOf I.adj I.terminals v := fun v _ => by
    rw [← hstep_n']; exact length_getD_inNbrPrefix_mono I.adj I.terminals (by omega : u + 1 ≤ I.n) v
  apply WP.exists_execWithin
  apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
  wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hL.regs_rFwdOffB_eq, hpos,
    hit u hu, hz0, hfo u (by omega), hfo_u1]
  apply WP.name; intro s₁ hs₁
  have hs₁_mem : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
  obtain ⟨s₂, hs₂_ex, hs₂_part, hs₂_out, hs₂_reg⟩ :=
    fillRevEdgesInner_spec hvalid hfit hu I.adj[u] 0 (inNbrPrefix I.adj I.terminals u) s₁
      (by omega) (fun _ _ => by simp only [Nat.zero_add]) (length_inNbrPrefix I.adj I.terminals u)
      hbound (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by rw [hs₁_mem]; exact hin)
      (by rw [hs₁_mem]; exact hpart) (by subst hs₁; wram_simp [hpos])
      (by subst hs₁; wram_simp) (by subst hs₁; wram_simp)
  have hs₂_L := hL.of_eq fun r hr =>
    (hs₂_reg r (by omega) (fun h => by subst h; exact absurd hr (by decide))).trans
      (by subst hs₁; wram_simp)
  have hs₂_pos : s₂.regs rPos = u :=
    (hs₂_reg rPos (by decide) (by decide)).trans (by subst hs₁; wram_simp [hpos])
  apply WP.of_execWithin hs₂_ex
  wram_exec [hs₂_L.regs_cOne_eq, hs₂_pos]
  apply WP.name; intro s₃ hs₃
  have hs₃_mem : s₃.mem = s₂.mem := by subst hs₃; simp only [Data.set_mem]
  obtain ⟨hs₃_in, hs₃_it, hs₃_fo⟩ := fillRevOuter_frame (mem1 := s₃.mem) hin hit hfo
    (fun a ha => by rw [hs₃_mem, hs₂_out a (by omega) (by simp only [revEdgeBase]; omega), hs₁_mem])
  obtain ⟨y, hy_ex, hy_part, hy_out, hy_reg⟩ := hih s₃
    (hs₂_L.of_eq fun r hr => by subst hs₃; wram_simp) hs₃_in hs₃_it hs₃_fo
    (by rw [hs₃_mem, hstep_n']; exact hs₂_part) (by rw [hs₃, Data.set_regs_self])
  apply WP.of_execWithin hy_ex
  refine ⟨by omega, hy_part,
    fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by rw [hs₃_mem, hs₂_out a ha1 ha2, hs₁_mem]),
    fun r hr => (hy_reg r hr).trans ((by subst hs₃; wram_simp : s₃.regs r = s₂.regs r).trans
      ((hs₂_reg r (by omega) (fun h => by subst h; exact absurd hr (by decide))).trans
        (by subst hs₁; wram_simp)))⟩

/-- Outer loop proof for `fillRevEdgesCode`. -/
private theorem fillRevEdgesOuter_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) :
    ∀ (rem u : ℕ) (x : Data 40),
      u + rem = I.n → LayoutRegs I.n I.terminals.length I.m x → InputMem I x.mem →
      (∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
        if I.terminals.contains v then 1 else 0) →
      (∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v) →
      PartialRevCSR I (inNbrPrefix I.adj I.terminals u) x.mem →
      x.regs rPos = u → FillRevEdgesOuterPost I w rem u x := by
  intro rem; induction rem with
  | zero =>
    intro u x hun hL _ _ _ hpart hpos
    have hu : u = I.n := by omega
    subst hu
    have hexit : ¬ (Cond.lt rPos rN).Holds x := by
      simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hexit).mono (by omega), hpart, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro u x hun hL hin hit hfo hpart hpos
    have hu : u < I.adj.length := by dsimp only [WeightedInstance.n] at hun; omega
    have htop := topAddr_eq I.n I.terminals.length I.m
    have hfo_le : fwdOffset I.adj (u + 1) ≤ I.m := by
      have h1 := fwdOffset_mono I.adj (by omega : u + 1 ≤ I.adj.length)
      rw [fwdOffset_length] at h1; exact h1
    have hstep_n : inNbrPrefix I.adj I.terminals (u + 1) =
        if I.terminals.contains u then inNbrPrefix I.adj I.terminals u
        else inNbrEdges I.n u I.adj[u] (inNbrPrefix I.adj I.terminals u) := by
      simp only [inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    by_cases htu : I.terminals.contains u = true
    · have hf1 : Fits w (isTermBase I.n I.terminals.length I.m + u) :=
        hfit.of_le (by simp only [isTermBase, partBase, outBase]; omega)
      have hf4 : Fits w (u + 1) := hfit.of_le (by omega)
      have hne0 : (if I.terminals.contains u = true then 1 else 0) ≠ 0 := by
        simp only [htu, ↓reduceIte]; omega
      apply WP.exists_execWithin
      apply WP.loop_iter (by simp only [Cond.Holds]; rw [hpos, hL.regs_rN_eq]; omega)
      wram_exec [hL.regs_cZero_eq, hL.regs_cOne_eq, hL.regs_rIsTermB_eq, hpos, hit u hu, hne0]
      apply WP.name; intro s₁ hs₁
      have hmem_s₁ : s₁.mem = x.mem := by subst hs₁; simp only [Data.set_mem]
      obtain ⟨y, hy_ex, hy_part, hy_out, hy_reg⟩ :=
        ih (u + 1) s₁ (by omega) (hL.of_eq fun r hr => by subst hs₁; wram_simp)
          (by rw [hmem_s₁]; exact hin) (by rw [hmem_s₁]; exact hit) (by rw [hmem_s₁]; exact hfo)
          (by rw [hmem_s₁, hstep_n]; simp only [htu, ↓reduceIte]; exact hpart)
          (by rw [hs₁, Data.set_regs_self])
      apply WP.of_execWithin hy_ex
      exact ⟨by have := fwdOffset_succ hu; omega, hy_part,
        fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by rw [hmem_s₁]),
        fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩
    · have htu' : I.terminals.contains u = false := Bool.eq_false_iff.mpr htu
      exact fillRevEdgesOuter_nonterm_step hvalid hfit hu htu' hfo_le hL hin hit hfo hpart hpos
        (by rw [hstep_n]; simp only [htu', Bool.false_eq_true, ↓reduceIte])
        (fun s₃ => ih (u + 1) s₃ (by omega))

/-- Specification of `fillRevEdgesCode` in `14 * n + 11 * m + 3` instructions. -/
theorem fillRevEdgesCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) {x : Data 40}
    (hL : LayoutRegs I.n I.terminals.length I.m x) (hin : InputMem I x.mem)
    (hit : ∀ v, v < I.n → x.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0)
    (hfo : ∀ v, v ≤ I.n → x.mem (fwdOffBase I.n I.terminals.length I.m + v) = fwdOffset I.adj v)
    (hrc : ∀ v, v < I.n → x.mem (revCurBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v) :
    ∃ y, ExecWithin w fillRevEdgesCode x y (14 * I.n + 11 * I.m + 3) ∧
      (∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
        y.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
          ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
            rw [List.length_reverse]; exact ht)) ∧
      (∀ a, ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
          a < revCurBase I.n I.terminals.length I.m + I.n) →
        ¬(revEdgeBase I.n I.terminals.length I.m ≤ a ∧
          a < revEdgeBase I.n I.terminals.length I.m + I.m) → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, r.val < 26 → y.regs r = x.regs r) := by
  have hpart0 : PartialRevCSR I (inNbrPrefix I.adj I.terminals 0) x.mem := by
    constructor
    · intro v hv
      simp only [inNbrPrefix, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some, List.length_nil, Nat.add_zero]
      exact hrc v hv
    · intro v hv t ht
      simp only [inNbrPrefix, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some, List.length_nil] at ht
      omega
  apply WP.exists_execWithin
  unfold fillRevEdgesCode
  wram_exec [hL.regs_cZero_eq]
  apply WP.name; intro s₁ hs₁
  obtain ⟨y, hy_ex, hy_part, hy_out, hy_reg⟩ :=
    fillRevEdgesOuter_spec hvalid hfit I.n 0 s₁ (by omega)
      (hL.of_eq fun r hr => by subst hs₁; wram_simp) (by subst hs₁; exact hin)
      (by subst hs₁; exact hit) (by subst hs₁; exact hfo) (by subst hs₁; exact hpart0)
      (by rw [hs₁, Data.set_regs_self])
  rw [fwdOffset_zero, Nat.sub_zero] at hy_ex
  apply WP.of_execWithin hy_ex
  exact ⟨by omega, hy_part.edges, fun a ha1 ha2 => (hy_out a ha1 ha2).trans (by subst hs₁; rfl),
    fun r hr => (hy_reg r hr).trans (by subst hs₁; wram_simp)⟩

/-! ### Combined pass (`buildRevAndInDegCode`) -/

/-- Complete reverse-CSR and in-degree construction pass (`O(1 + n + m)`). -/
@[expose] def buildRevAndInDegCode : Code .standard 40 :=
  countDegsCode.seq (revPrefixSumCode.seq fillRevEdgesCode)

/-- `buildRevAndInDegCode` is `rand`-free. -/
theorem isRandFree_buildRevAndInDegCode : buildRevAndInDegCode.IsRandFree := by decide +kernel

/-- Postcondition bundle after `initLayoutCode` and `buildRevAndInDegCode`. -/
structure PreKahnState (I : WeightedInstance) (y : Data 40) : Prop where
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
  /-- `inDeg[v] = (nonTerminalInDegrees I.adj I.terminals).getD v 0`. -/
  in_deg : ∀ v, v < I.n → y.mem (inDegBase I.n I.terminals.length I.m + v) =
    (nonTerminalInDegrees I.adj I.terminals).getD v 0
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
  /-- Heap arrays `heapSize`, `inHeap`, `heapData` and above are still all `0`. -/
  zero_high : ∀ a, heapSizeBase I.n I.terminals.length I.m ≤ a → y.mem a = 0

/-- Assembling `PreKahnState I y` from the three stages of `buildRevAndInDegCode`. -/
private theorem buildRevAndInDeg_assemble {I : WeightedInstance} {x s₁ s₂ y : Data 40}
    (hx : InitState I x) (hy_L : LayoutRegs I.n I.terminals.length I.m y)
    (hs₁_id : ∀ v, v < I.n → s₁.mem (inDegBase I.n I.terminals.length I.m + v) =
      (nonTerminalInDegrees I.adj I.terminals).getD v 0)
    (hs₁_out : ∀ a, ¬(inDegBase I.n I.terminals.length I.m ≤ a ∧
        a < inDegBase I.n I.terminals.length I.m + I.n) →
      ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
        a < revCurBase I.n I.terminals.length I.m + I.n) → s₁.mem a = x.mem a)
    (hs₂_ro : ∀ v, v ≤ I.n → s₂.mem (revOffBase I.n I.terminals.length I.m + v) =
      revOffset I.adj I.terminals v)
    (hs₂_out : ∀ a, ¬(revOffBase I.n I.terminals.length I.m ≤ a ∧
        a < revOffBase I.n I.terminals.length I.m + (I.n + 1)) →
      ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
        a < revCurBase I.n I.terminals.length I.m + I.n) → s₂.mem a = s₁.mem a)
    (hy_re : ∀ v, v < I.n → ∀ t (ht : t < revDegOf I.adj I.terminals v),
      y.mem (revEdgeBase I.n I.terminals.length I.m + revOffset I.adj I.terminals v + t) =
        ((nonTerminalInNeighbors I.adj I.terminals).getD v []).reverse[t]'(by
          rw [List.length_reverse]; exact ht))
    (hy_out : ∀ a, ¬(revCurBase I.n I.terminals.length I.m ≤ a ∧
        a < revCurBase I.n I.terminals.length I.m + I.n) →
      ¬(revEdgeBase I.n I.terminals.length I.m ≤ a ∧
        a < revEdgeBase I.n I.terminals.length I.m + I.m) → y.mem a = s₂.mem a) :
    PreKahnState I y := by
  have hy_below : ∀ a, a < inDegBase I.n I.terminals.length I.m → y.mem a = x.mem a := by
    intro a ha
    rw [hy_out a (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega)
        (by simp only [revEdgeBase, revCurBase, revOffBase, rankBase, queueBase]; omega),
      hs₂_out a (by simp only [revOffBase, rankBase, queueBase]; omega)
        (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega),
      hs₁_out a (by omega) (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega)]
  have hy_above : ∀ a, usedBase I.n I.terminals.length I.m ≤ a → y.mem a = x.mem a := fun a ha => by
    rw [hy_out a (by simp only [usedBase, revEdgeBase] at ha; omega)
        (by simp only [usedBase] at ha; omega),
      hs₂_out a (by simp only [usedBase, revEdgeBase, revCurBase] at ha; omega)
        (by simp only [usedBase, revEdgeBase] at ha; omega),
      hs₁_out a (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase,
          queueBase] at ha; omega) (by simp only [usedBase, revEdgeBase] at ha; omega)]
  refine ⟨hy_L, hx.input.of_eq_below fun a ha => hy_below a (by
      simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega),
    (hy_below _ (by simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega)).trans
      hx.out_header,
    fun v hv => (hy_below _ (by simp only [inDegBase, fwdOffBase, isTermBase]; omega)).trans
      (hx.part v hv),
    fun v hv => (hy_below _ (by simp only [inDegBase, fwdOffBase]; omega)).trans (hx.is_term v hv),
    fun v hv => (hy_below _ (by simp only [inDegBase]; omega)).trans (hx.fwd_off v hv),
    fun v hv => ?_, fun v hv => ?_, hy_re,
    fun v hv => (hy_above _ (by omega)).trans (hx.used v hv),
    fun i hi => (hy_above _ (by simp only [remCapBase]; omega)).trans (hx.rem_cap i hi),
    fun a ha => (hy_above _ (by simp only [heapSizeBase, remCapBase] at ha; omega)).trans
      (hx.zero_high a ha)⟩
  · rw [hy_out _ (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega)
        (by simp only [revEdgeBase, revCurBase, revOffBase, rankBase, queueBase]; omega),
      hs₂_out _ (by simp only [revOffBase, rankBase, queueBase]; omega)
        (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega)]
    exact hs₁_id v hv
  · rw [hy_out _ (by simp only [revCurBase]; omega) (by simp only [revEdgeBase, revCurBase]; omega)]
    exact hs₂_ro v hv

/-- Specification of `buildRevAndInDegCode` from `InitState I x` in `37 * n + 28 * m + 12`
instructions. -/
theorem buildRevAndInDegCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : FitsEnvelope I w) {x : Data 40} (hx : InitState I x) :
    ∃ y, ExecWithin w buildRevAndInDegCode x y (37 * I.n + 28 * I.m + 12) ∧
      PreKahnState I y := by
  have hid0 : ∀ v, v < I.n → x.mem (inDegBase I.n I.terminals.length I.m + v) = 0 :=
    fun v hv => hx.zero_mid _ (by omega)
      (by simp only [usedBase, revEdgeBase, revCurBase, revOffBase, rankBase, queueBase]; omega)
  have hrc0 : ∀ v, v < I.n → x.mem (revCurBase I.n I.terminals.length I.m + v) = 0 :=
    fun v hv => hx.zero_mid _ (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega)
      (by simp only [usedBase, revEdgeBase]; omega)
  obtain ⟨s₁, hs₁_ex, hs₁_id, hs₁_rc, hs₁_out, hs₁_reg⟩ :=
    countDegsCode_spec hvalid hfit hx.layout hx.input hx.is_term hx.fwd_off hid0 hrc0
  have hs₁_L := hx.layout.of_eq hs₁_reg
  obtain ⟨s₂, hs₂_ex, hs₂_ro, hs₂_rc, hs₂_out, hs₂_reg⟩ :=
    revPrefixSumCode_spec hfit hs₁_L hs₁_rc
  have hs₂_L := hs₁_L.of_eq fun r hr => hs₂_reg r (by omega)
  have hs₂_below : ∀ a, a < inDegBase I.n I.terminals.length I.m → s₂.mem a = x.mem a := by
    intro a ha
    rw [hs₂_out a (by simp only [revOffBase, rankBase, queueBase]; omega)
        (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega),
      hs₁_out a (by omega) (by simp only [revCurBase, revOffBase, rankBase, queueBase]; omega)]
  have hs₂_in : InputMem I s₂.mem := hx.input.of_eq_below fun a ha =>
    hs₂_below a (by simp only [inDegBase, fwdOffBase, isTermBase, partBase]; omega)
  have hs₂_it : ∀ v, v < I.n → s₂.mem (isTermBase I.n I.terminals.length I.m + v) =
      if I.terminals.contains v then 1 else 0 := fun v hv =>
    (hs₂_below _ (by simp only [inDegBase, fwdOffBase]; omega)).trans (hx.is_term v hv)
  have hs₂_fo : ∀ v, v ≤ I.n → s₂.mem (fwdOffBase I.n I.terminals.length I.m + v) =
      fwdOffset I.adj v := fun v hv =>
    (hs₂_below _ (by simp only [inDegBase]; omega)).trans (hx.fwd_off v hv)
  obtain ⟨y, hy_ex, hy_re, hy_out, hy_reg⟩ :=
    fillRevEdgesCode_spec hvalid hfit hs₂_L hs₂_in hs₂_it hs₂_fo hs₂_rc
  exact ⟨y, (hs₁_ex.seq (hs₂_ex.seq hy_ex)).mono (by omega),
    buildRevAndInDeg_assemble hx (hs₂_L.of_eq hy_reg) hs₁_id hs₁_out hs₂_ro hs₂_out hy_re hy_out⟩

end Papers.arxiv_2608_30945.DAGProgram

end
