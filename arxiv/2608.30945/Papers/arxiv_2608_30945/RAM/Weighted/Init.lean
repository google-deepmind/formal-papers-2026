/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Weighted.InitParse

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Normalization pass and full initialization of `GLWState`

Completes `initStateCode`, which starts from `Data.init I.limbWords` on any valid
`WeightedInstance` `I` and constructs `HoldsState y.mem st I.limbWidth I.m fr (initialWState I)`
at `st = I.limbWords.length + 1`, `fr = stateEnd st I.n I.m`, in `O(n + m + 1)` instructions:

* `initNormInner` / `initNormBody` / `initNormCode`: computes `Algorithm.normalize I.adj
  I.terminals` into CSR `(off, edge)` in `O(n + m)` using the timestamp array `seen`, and writes
  `hdrCapEdges = I.m` and `hdrStamp`.
* `initStateCode`: sequences `initHdrCode`, `initAliveCode`, `initTermsCode`, `initCapsCode`,
  `initWtsCode`, and `initNormCode`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM
open InitReg

/-! ## Normalization pass (`initNormCode`) and full `initStateCode` -/

/-- Inner loop of `initNormCode`: filters and deduplicates `rDeg` raw neighbours of `rI`. -/
@[expose] def initNormInner : Code .standard 24 :=
  ram[
    while rJ < rDeg do [
      rT1 ← rEdgeIn + rInIdx;
      rT2 ← *rT1;
      rInIdx ← rInIdx + rC1;
      if rT2 < rN then [
        if rT2 = rI then [
          rT3 ← rT3
        ] else [
          rT3 ← rB2 + rT2;
          rT4 ← *rT3;
          if rT4 = rStamp then [
            rT4 ← rT4
          ] else [
            *rT3 ← rStamp;
            rT3 ← rB1 + rOutIdx;
            *rT3 ← rT2;
            rOutIdx ← rOutIdx + rC1
          ]
        ]
      ] else [
        rT3 ← rT3
      ];
      rJ ← rJ + rC1
    ]
  ]

/-- Outer loop body of `initNormCode`: normalizes row `rI`. -/
@[expose] def initNormBody : Code .standard 24 :=
  ram[
    rT1 ← #11; rT1 ← rSt + rT1; rT1 ← *rT1; rT1 ← rT1 + rI; *rT1 ← rOutIdx;
    rT1 ← rDegIn + rI; rDeg ← *rT1;
    rT1 ← #7; rT1 ← rSt + rT1; rT1 ← *rT1; rT1 ← rT1 + rI; rT2 ← *rT1;
    if rT2 = rC0 then [
      rStamp ← rStamp + rC1;
      rJ ← #0;
      ⟪initNormInner⟫
    ] else [
      rInIdx ← rInIdx + rDeg
    ];
    rI ← rI + rC1
  ]

/-- Phase 6: compute `normalize I.adj I.terminals` into CSR `(off, edge)` and finish header. -/
@[expose] def initNormCode : Code .standard 24 :=
  ram[
    rDegIn ← rPtr;
    rEdgeIn ← rDegIn + rN;
    rCapE ← rSt - rEdgeIn;
    rT1 ← #15;
    rT1 ← rSt + rT1;
    *rT1 ← rCapE;
    rT1 ← #12;
    rT1 ← rSt + rT1;
    rB1 ← *rT1;
    rFr ← rB1 + rCapE;
    rT1 ← #13;
    rT1 ← rSt + rT1;
    rB2 ← *rT1;
    rOutIdx ← #0;
    rInIdx ← #0;
    rStamp ← #0;
    rI ← #0;
    while rI < rN do [ ⟪initNormBody⟫ ];
    rT1 ← #11;
    rT1 ← rSt + rT1;
    rT1 ← *rT1;
    rT1 ← rT1 + rN;
    *rT1 ← rOutIdx;
    rT1 ← #14;
    rT1 ← rSt + rT1;
    *rT1 ← rStamp
  ]

/-- Full initialization from `Data.init I.limbWords` to `HoldsState ... (initialWState I)`. -/
@[expose] def initStateCode : Code .standard 24 :=
  ram[
    ⟪initHdrCode⟫;
    ⟪initAliveCode⟫;
    ⟪initTermsCode⟫;
    ⟪initCapsCode⟫;
    ⟪initWtsCode⟫;
    ⟪initNormCode⟫
  ]

/-- `initStateCode` is `rand`-free. -/
theorem isRandFree_initStateCode : initStateCode.IsRandFree := by decide +kernel

/-! ## Pure helpers for `normalize` -/

/-- Row `u` of `Algorithm.normalize I.adj I.terminals`. -/
private theorem getElem_normalize {I : WeightedInstance} {u : ℕ} (hu : u < I.n) :
    (Algorithm.normalize I.adj I.terminals)[u]'(by
      unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu) =
      if u ∈ I.terminals then []
      else dedupKeep (fun _ => false) (I.adj[u].filter fun w => decide (w < I.n ∧ w ≠ u)) := by
  unfold Algorithm.normalize
  simp only [List.getElem_mapIdx, dedupKeep_false]

/-- Helper: `eraseDups` does not increase list length. -/
private theorem length_eraseDups_le (l : List ℕ) : l.eraseDups.length ≤ l.length :=
  match l with
  | [] => le_refl 0
  | x :: xs => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h2 : (xs.filter fun b => !(b == x)).length ≤ xs.length := List.length_filter_le _ xs
    have h1 := length_eraseDups_le (xs.filter fun b => !(b == x))
    omega
termination_by l.length
decreasing_by
  have := List.length_filter_le (fun b => !(b == x)) xs
  simp only [List.length_cons]; omega

/-- Normalization does not increase the total number of edges. -/
theorem numEdges_normalize_le (I : WeightedInstance) :
    Algorithm.numEdges (Algorithm.normalize I.adj I.terminals) ≤ I.m := by
  unfold Algorithm.numEdges Algorithm.normalize WeightedInstance.m
  suffices ∀ (xs : List (List ℕ)) (k : ℕ),
      ((xs.mapIdx fun u row => if (k + u) ∈ I.terminals then []
        else (row.filter fun w => decide (w < I.adj.length ∧ w ≠ k + u)).eraseDups).map
        List.length).sum ≤ (xs.map List.length).sum by
    simpa only [zero_add] using this I.adj 0
  intro xs
  induction xs with
  | nil => intro _; simp only [List.mapIdx_nil, List.map_nil, List.sum_nil, le_refl]
  | cons r rs ih =>
    intro k
    simp only [List.mapIdx_cons, List.map_cons, List.sum_cons, Nat.add_zero]
    have hih := ih (k + 1)
    have hmap : (rs.mapIdx fun u row => if (k + (u + 1)) ∈ I.terminals then []
        else (row.filter fun w => decide (w < I.adj.length ∧ w ≠ k + (u + 1))).eraseDups) =
        (rs.mapIdx fun u row => if (k + 1 + u) ∈ I.terminals then []
        else (row.filter fun w => decide (w < I.adj.length ∧ w ≠ k + 1 + u)).eraseDups) := by
      congr 1; funext u row; simp only [Nat.add_assoc, Nat.add_comm 1 u]
    rw [hmap]
    have hr : (if k ∈ I.terminals then ([] : List ℕ)
        else (r.filter fun w => decide (w < I.adj.length ∧ w ≠ k)).eraseDups).length ≤
        r.length := by
      split_ifs
      · exact Nat.zero_le _
      · exact le_trans (length_eraseDups_le _) (List.length_filter_le _ _)
    omega

/-! ## Verification of `initNormInner` and `initNormCode` -/

/-- Helper: keep branch of `initNormInner`'s loop body (`x < I.n`, `x ≠ u`, unseen at `stamp`). -/
private theorem initNormInner_keep_step {I : WeightedInstance} {w st u out0 in0 stamp j0 x : ℕ}
    {seenFn : ℕ → Bool} {acc : List ℕ} {s : Data 24}
    (hfit : Fits w (stateEnd st I.n I.m)) (hst : st = I.limbWords.length + 1)
    (hxn : x < I.n) (hxu : x ≠ u) (hseen_x : s.mem (seenBase st I.n + x) ≠ stamp)
    (hin_lt : in0 + j0 < I.m) (hle : out0 + acc.length ≤ in0 + j0)
    (hIn : InputSlices I s.mem) (hread : s.mem (edgeInBase I + (in0 + j0)) = x)
    (hrN : s.regs rN = I.n) (hrI : s.regs rI = u) (hrEI : s.regs rEdgeIn = edgeInBase I)
    (hrB1 : s.regs rB1 = edgeBase st I.n) (hrB2 : s.regs rB2 = seenBase st I.n)
    (hrJ : s.regs rJ = j0) (hrIn : s.regs rInIdx = in0 + j0)
    (hrOut : s.regs rOutIdx = out0 + acc.length) (hrStp : s.regs rStamp = stamp)
    (hr1 : s.regs rC1 = 1) (hseen : ∀ v < I.n, s.mem (seenBase st I.n + v) ≤ stamp)
    (hseenFn : ∀ v < I.n, seenFn v = decide (s.mem (seenBase st I.n + v) = stamp))
    (hAcc : Block.HoldsList (edgeBase st I.n + out0) acc s.mem) :
    ∃ z, ExecWithin w
      ram[rT1 ← rEdgeIn + rInIdx; rT2 ← *rT1; rInIdx ← rInIdx + rC1;
        if rT2 < rN then [
          if rT2 = rI then [ rT3 ← rT3 ] else [
            rT3 ← rB2 + rT2; rT4 ← *rT3;
            if rT4 = rStamp then [ rT4 ← rT4 ] else [
              *rT3 ← rStamp; rT3 ← rB1 + rOutIdx; *rT3 ← rT2; rOutIdx ← rOutIdx + rC1
            ]
          ]
        ] else [ rT3 ← rT3 ];
        rJ ← rJ + rC1] s z 20 ∧
      InputSlices I z.mem ∧
      z.regs rJ = j0 + 1 ∧ z.regs rInIdx = in0 + (j0 + 1) ∧
      z.regs rOutIdx = out0 + (acc ++ [x]).length ∧
      (∀ v < I.n, z.mem (seenBase st I.n + v) ≤ stamp) ∧
      (∀ v < I.n, (seenFn v || v == x) = decide (z.mem (seenBase st I.n + v) = stamp)) ∧
      Block.HoldsList (edgeBase st I.n + out0) (acc ++ [x]) z.mem ∧
      (∀ p, p < seenBase st I.n ∨
        (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
        edgeBase st I.n + out0 + acc.length + 1 ≤ p → z.mem p = s.mem p) ∧
      (∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
        r ≠ rT3 → r ≠ rT4 → z.regs r = s.regs r) := by
  have htot := limbWords_length_eq I
  have hf_se : ∀ v, v ≤ st + 17 + 9 * I.n + I.m → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hf_in : Fits w (edgeInBase I + (in0 + j0)) := hf_se _ (by omega)
  have hf_in1 : Fits w (in0 + j0 + 1) := hf_se _ (by omega)
  have hf_j1 : Fits w (j0 + 1) := hf_se _ (by omega)
  have hf_seen : Fits w (seenBase st I.n + x) := hf_se _ (by dsimp only [seenBase]; omega)
  have hf_out : Fits w (edgeBase st I.n + (out0 + acc.length)) :=
    hf_se _ (by dsimp only [edgeBase]; omega)
  have hf_out1 : Fits w (out0 + acc.length + 1) := hf_se _ (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hrN, hrI, hrEI, hrB1, hrB2, hrJ, hrIn, hrOut, hrStp, hr1,
    hread, hf_in, hf_in1, hf_j1, hf_seen, hf_out, hf_out1]
  refine ⟨hIn.frame fun p hp => by dsimp only [seenBase, edgeBase]; wram_simp,
    by wram_simp [hrJ], by wram_simp [hrIn]; omega,
    by wram_simp [hrOut]; simp only [List.length_append, List.length_singleton]; omega,
    fun v hv => by
      dsimp only [seenBase, edgeBase]; by_cases hvx : v = x
      · subst hvx; wram_simp; exact le_refl _
      · wram_simp; exact hseen v hv,
    fun v hv => by
      dsimp only [seenBase, edgeBase]; by_cases hvx : v = x
      · subst hvx; wram_simp; simp only [beq_self_eq_true, Bool.or_true, decide_true]
      · wram_simp; rw [hseenFn v hv, beq_eq_false_iff_ne.mpr hvx, Bool.or_false],
    ?_, fun p hp => ?_, fun r h1 h2 h3 h4 h5 h6 h7 => by wram_simp [h1, h2, h3, h4, h5, h6, h7]⟩
  · rw [Block.holdsList_append_iff, Block.holdsList_cons_iff]
    refine ⟨hAcc.frame fun p hp1 hp2 => by dsimp only [seenBase, edgeBase] at hp1 hp2 ⊢; wram_simp,
      by dsimp only [seenBase, edgeBase]; wram_simp, Block.holdsList_nil _ _⟩
  · dsimp only [seenBase, edgeBase] at hp ⊢
    rcases hp with h1 | ⟨h2, h3⟩ | h4 <;> wram_simp

/-- Helper: one iteration of `initNormInner`'s loop body on element `x` (skip or keep). -/
private theorem initNormInner_body_step {I : WeightedInstance} {w st u out0 in0 stamp j0 x : ℕ}
    {seenFn : ℕ → Bool} {acc : List ℕ} {s : Data 24}
    (hfit : Fits w (stateEnd st I.n I.m)) (hst : st = I.limbWords.length + 1)
    (hin_lt : in0 + j0 < I.m) (hle : out0 + acc.length ≤ in0 + j0)
    (hIn : InputSlices I s.mem) (hread : s.mem (edgeInBase I + (in0 + j0)) = x)
    (hrN : s.regs rN = I.n) (hrI : s.regs rI = u) (hrEI : s.regs rEdgeIn = edgeInBase I)
    (hrB1 : s.regs rB1 = edgeBase st I.n) (hrB2 : s.regs rB2 = seenBase st I.n)
    (hrJ : s.regs rJ = j0)
    (hrIn : s.regs rInIdx = in0 + j0) (hrOut : s.regs rOutIdx = out0 + acc.length)
    (hrStp : s.regs rStamp = stamp) (hr1 : s.regs rC1 = 1)
    (hseen : ∀ v < I.n, s.mem (seenBase st I.n + v) ≤ stamp)
    (hseenFn : ∀ v < I.n, seenFn v = decide (s.mem (seenBase st I.n + v) = stamp))
    (hAcc : Block.HoldsList (edgeBase st I.n + out0) acc s.mem) :
    let keep := decide (x < I.n ∧ x ≠ u) && !seenFn x
    let seenFn' := if keep then fun v => seenFn v || v == x else seenFn
    let acc' := if keep then acc ++ [x] else acc
    ∃ z, ExecWithin w
      ram[rT1 ← rEdgeIn + rInIdx; rT2 ← *rT1; rInIdx ← rInIdx + rC1;
        if rT2 < rN then [
          if rT2 = rI then [ rT3 ← rT3 ] else [
            rT3 ← rB2 + rT2; rT4 ← *rT3;
            if rT4 = rStamp then [ rT4 ← rT4 ] else [
              *rT3 ← rStamp; rT3 ← rB1 + rOutIdx; *rT3 ← rT2; rOutIdx ← rOutIdx + rC1
            ]
          ]
        ] else [ rT3 ← rT3 ];
        rJ ← rJ + rC1] s z 20 ∧
      InputSlices I z.mem ∧
      z.regs rJ = j0 + 1 ∧ z.regs rInIdx = in0 + (j0 + 1) ∧
      z.regs rOutIdx = out0 + acc'.length ∧
      (∀ v < I.n, z.mem (seenBase st I.n + v) ≤ stamp) ∧
      (∀ v < I.n, seenFn' v = decide (z.mem (seenBase st I.n + v) = stamp)) ∧
      Block.HoldsList (edgeBase st I.n + out0) acc' z.mem ∧
      (∀ p, p < seenBase st I.n ∨
        (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
        edgeBase st I.n + out0 + acc'.length ≤ p → z.mem p = s.mem p) ∧
      (∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
        r ≠ rT3 → r ≠ rT4 → z.regs r = s.regs r) := by
  intro keep seenFn' acc'
  have htot := limbWords_length_eq I
  have hf_se : ∀ v, v ≤ st + 17 + 9 * I.n + I.m → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hf_in : Fits w (edgeInBase I + (in0 + j0)) := hf_se _ (by omega)
  have hf_in1 : Fits w (in0 + j0 + 1) := hf_se _ (by omega)
  have hf_j1 : Fits w (j0 + 1) := hf_se _ (by omega)
  by_cases hxn : x < I.n
  · have hf_seen : Fits w (seenBase st I.n + x) := hf_se _ (by dsimp only [seenBase]; omega)
    by_cases hxu : x = u
    · have hk : keep = false := by
        dsimp only [keep]; rw [decide_eq_false (by omega)]; exact Bool.false_and _
      simp only [seenFn', acc', hk, Bool.false_eq_true, ↓reduceIte]
      refine WP.exists_execWithin ?_
      wram_exec [hrN, hrI, hrEI, hrB1, hrB2, hrJ, hrIn, hrOut, hrStp, hr1,
        hread, hf_in, hf_in1, hf_j1]
      exact ⟨hIn, by wram_simp [hrJ], by wram_simp [hrIn]; omega, by wram_simp [hrOut], hseen,
        hseenFn, hAcc, fun _ _ => rfl, fun r h1 h2 h3 h4 h5 h6 h7 => by
          wram_simp [h1, h2, h3, h4, h5, h6, h7]⟩
    · by_cases hseen_x : s.mem (seenBase st I.n + x) = stamp
      · have hsf : seenFn x = true := by rw [hseenFn x hxn]; exact decide_eq_true hseen_x
        have hk : keep = false := by
          dsimp only [keep]; simp only [hsf, Bool.not_true, Bool.and_false]
        simp only [seenFn', acc', hk, Bool.false_eq_true, ↓reduceIte]
        refine WP.exists_execWithin ?_
        wram_exec [hrN, hrI, hrEI, hrB1, hrB2, hrJ, hrIn, hrOut, hrStp, hr1,
          hread, hseen_x, hf_in, hf_in1, hf_j1, hf_seen]
        exact ⟨hIn, by wram_simp [hrJ], by wram_simp [hrIn]; omega, by wram_simp [hrOut], hseen,
          hseenFn, hAcc, fun _ _ => rfl, fun r h1 h2 h3 h4 h5 h6 h7 => by
            wram_simp [h1, h2, h3, h4, h5, h6, h7]⟩
      · have hsf : seenFn x = false := by rw [hseenFn x hxn]; exact decide_eq_false hseen_x
        have hk : keep = true := by
          dsimp only [keep]; rw [decide_eq_true ⟨hxn, hxu⟩, hsf]; rfl
        simp only [seenFn', acc', hk, ↓reduceIte]
        obtain ⟨z, hzExec, hzIn, hzJ, hzInI, hzOut, hzSeen, hzSF, hzAcc, hzFr, hzRegs⟩ :=
          initNormInner_keep_step hfit hst hxn hxu hseen_x hin_lt hle hIn hread hrN hrI hrEI hrB1
            hrB2 hrJ hrIn hrOut hrStp hr1 hseen hseenFn hAcc
        exact ⟨z, hzExec, hzIn, hzJ, hzInI, hzOut, hzSeen, hzSF, hzAcc,
          fun p hp => hzFr p (by rw [List.length_append, List.length_singleton] at hp; exact hp),
          hzRegs⟩
  · have hk : keep = false := by
      dsimp only [keep]; rw [decide_eq_false (by omega)]; exact Bool.false_and _
    simp only [seenFn', acc', hk, Bool.false_eq_true, ↓reduceIte]
    refine WP.exists_execWithin ?_
    wram_exec [hrN, hrI, hrEI, hrB1, hrB2, hrJ, hrIn, hrOut, hrStp, hr1,
      hread, hf_in, hf_in1, hf_j1]
    exact ⟨hIn, by wram_simp [hrJ], by wram_simp [hrIn]; omega, by wram_simp [hrOut], hseen,
      hseenFn, hAcc, fun _ _ => rfl, fun r h1 h2 h3 h4 h5 h6 h7 => by
        wram_simp [h1, h2, h3, h4, h5, h6, h7]⟩

/-- Helper: `csrOffset I.adj (u + 1) ≤ I.m` for any vertex `u < I.n`. -/
private theorem csrOffset_succ_le_m {I : WeightedInstance} {u : ℕ} (hu : u < I.n) :
    csrOffset I.adj (u + 1) ≤ I.m := by
  simpa only [WeightedInstance.m, Algorithm.numEdges] using
    csrOffset_le_numEdges (adj := I.adj) (u := u + 1)
      (by dsimp only [WeightedInstance.n] at hu; omega)

/-- Helper: appending a deduplicated step `x :: xs` matches the accumulator update. -/
private theorem dedupKeep_acc_cons {n u x : ℕ} {xs acc : List ℕ} {seenFn : ℕ → Bool} :
    let keep := decide (x < n ∧ x ≠ u) && !seenFn x
    let seenFn' := if keep then fun v => seenFn v || v == x else seenFn
    let acc' := if keep then acc ++ [x] else acc
    acc ++ dedupKeep seenFn ((x :: xs).filter fun v => decide (v < n ∧ v ≠ u)) =
      acc' ++ dedupKeep seenFn' (xs.filter fun v => decide (v < n ∧ v ≠ u)) := by
  intro keep seenFn' acc'
  have hstep : dedupKeep seenFn ((x :: xs).filter fun v => decide (v < n ∧ v ≠ u)) =
      (if keep then [x] else []) ++
        dedupKeep seenFn' (xs.filter fun v => decide (v < n ∧ v ≠ u)) := by
    rw [dedupKeep_filter_cons]; dsimp only [keep, seenFn']; split_ifs <;> rfl
  rw [hstep, ← List.append_assoc]; dsimp only [acc']
  split_ifs <;> simp only [List.append_nil]

/-- Helper: combine the inner-loop body frame and tail frame in `initNormInner_spec`. -/
private theorem initNormInner_cons_frame {I : WeightedInstance} {st u out0 : ℕ}
    {x : ℕ} {xs acc : List ℕ} {seenFn : ℕ → Bool} {s z y : Data 24} :
    let keep := decide (x < I.n ∧ x ≠ u) && !seenFn x
    let seenFn' := if keep then fun v => seenFn v || v == x else seenFn
    let acc' := if keep then acc ++ [x] else acc
    acc.length +
      (dedupKeep seenFn ((x :: xs).filter fun v => decide (v < I.n ∧ v ≠ u))).length =
      acc'.length + (dedupKeep seenFn' (xs.filter fun v => decide (v < I.n ∧ v ≠ u))).length →
    (∀ p, p < seenBase st I.n ∨
      (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
      edgeBase st I.n + out0 + acc'.length ≤ p → z.mem p = s.mem p) →
    (∀ p, p < seenBase st I.n ∨
      (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc'.length) ∨
      edgeBase st I.n + out0 + acc'.length +
        (dedupKeep seenFn' (xs.filter fun v => decide (v < I.n ∧ v ≠ u))).length ≤ p →
      y.mem p = z.mem p) →
    ∀ p, p < seenBase st I.n ∨
      (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
      edgeBase st I.n + out0 + acc.length +
        (dedupKeep seenFn ((x :: xs).filter fun v => decide (v < I.n ∧ v ≠ u))).length ≤ p →
      y.mem p = s.mem p := by
  intro keep seenFn' acc' hlen_cat hzFr hyFr p hp
  have hacc_le : acc.length ≤ acc'.length := by
    dsimp only [acc']
    split_ifs <;> simp only [List.length_append, List.length_singleton, Nat.le_succ, le_refl]
  have hp_y : p < seenBase st I.n ∨
      (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc'.length) ∨
      edgeBase st I.n + out0 + acc'.length +
        (dedupKeep seenFn' (xs.filter fun v => decide (v < I.n ∧ v ≠ u))).length ≤ p := by
    rcases hp with h1 | ⟨h2, h3⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, by omega⟩)
    · exact Or.inr (Or.inr (by omega))
  have hp_z : p < seenBase st I.n ∨
      (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
      edgeBase st I.n + out0 + acc'.length ≤ p := by
    rcases hp with h1 | ⟨h2, h3⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exact Or.inr (Or.inr (by omega))
  exact (hyFr p hp_y).trans (hzFr p hp_z)

/-- Helper: inductive step (`x :: xs`) of `initNormInner_spec`. -/
private theorem initNormInner_cons_step {I : WeightedInstance} {w st u out0 in0 stamp : ℕ}
    (hu : u < I.n) (hfit : Fits w (stateEnd st I.n I.m))
    (hst : st = I.limbWords.length + 1) (hin0 : in0 = csrOffset I.adj u)
    {x : ℕ} {xs : List ℕ} {j0 : ℕ} {seenFn : ℕ → Bool} {acc : List ℕ} {s : Data 24}
    (ih : ∀ (j0 : ℕ) (seenFn : ℕ → Bool) (acc : List ℕ) (s : Data 24)
      (hj : j0 + xs.length = I.adj[u].length),
      (∀ q (hq : q < xs.length), I.adj[u][j0 + q]'(by omega) = xs[q]) →
      InputSlices I s.mem →
      s.regs rN = I.n → s.regs rI = u → s.regs rEdgeIn = edgeInBase I →
      s.regs rB1 = edgeBase st I.n → s.regs rB2 = seenBase st I.n →
      s.regs rDeg = I.adj[u].length → s.regs rJ = j0 →
      s.regs rInIdx = in0 + j0 → s.regs rOutIdx = out0 + acc.length →
      out0 + acc.length ≤ in0 + j0 →
      s.regs rStamp = stamp → s.regs rC1 = 1 →
      (∀ v < I.n, s.mem (seenBase st I.n + v) ≤ stamp) →
      (∀ v < I.n, seenFn v = decide (s.mem (seenBase st I.n + v) = stamp)) →
      Block.HoldsList (edgeBase st I.n + out0) acc s.mem →
      ∃ y, ExecWithin w initNormInner s y (22 * xs.length + 2) ∧
        let res := dedupKeep seenFn (xs.filter fun x => decide (x < I.n ∧ x ≠ u))
        y.regs rInIdx = in0 + I.adj[u].length ∧
        y.regs rOutIdx = out0 + acc.length + res.length ∧
        y.regs rOutIdx ≤ y.regs rInIdx ∧
        Block.HoldsList (edgeBase st I.n + out0) (acc ++ res) y.mem ∧
        (∀ v < I.n, y.mem (seenBase st I.n + v) ≤ stamp) ∧
        (∀ p, p < seenBase st I.n ∨
          (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
          edgeBase st I.n + out0 + acc.length + res.length ≤ p → y.mem p = s.mem p) ∧
        (∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
          r ≠ rT3 → r ≠ rT4 → y.regs r = s.regs r))
    (hj : j0 + (x :: xs).length = I.adj[u].length)
    (hget : ∀ q (hq : q < (x :: xs).length), I.adj[u][j0 + q]'(by omega) = (x :: xs)[q])
    (hIn : InputSlices I s.mem) (hrN : s.regs rN = I.n) (hrI : s.regs rI = u)
    (hrEI : s.regs rEdgeIn = edgeInBase I) (hrB1 : s.regs rB1 = edgeBase st I.n)
    (hrB2 : s.regs rB2 = seenBase st I.n) (hrDeg : s.regs rDeg = I.adj[u].length)
    (hrJ : s.regs rJ = j0) (hrIn : s.regs rInIdx = in0 + j0)
    (hrOut : s.regs rOutIdx = out0 + acc.length) (hle : out0 + acc.length ≤ in0 + j0)
    (hrStp : s.regs rStamp = stamp) (hr1 : s.regs rC1 = 1)
    (hseen : ∀ v < I.n, s.mem (seenBase st I.n + v) ≤ stamp)
    (hseenFn : ∀ v < I.n, seenFn v = decide (s.mem (seenBase st I.n + v) = stamp))
    (hAcc : Block.HoldsList (edgeBase st I.n + out0) acc s.mem) :
    ∃ y, ExecWithin w initNormInner s y (22 * (x :: xs).length + 2) ∧
      let res := dedupKeep seenFn ((x :: xs).filter fun v => decide (v < I.n ∧ v ≠ u))
      y.regs rInIdx = in0 + I.adj[u].length ∧
      y.regs rOutIdx = out0 + acc.length + res.length ∧
      y.regs rOutIdx ≤ y.regs rInIdx ∧
      Block.HoldsList (edgeBase st I.n + out0) (acc ++ res) y.mem ∧
      (∀ v < I.n, y.mem (seenBase st I.n + v) ≤ stamp) ∧
      (∀ p, p < seenBase st I.n ∨
        (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
        edgeBase st I.n + out0 + acc.length + res.length ≤ p → y.mem p = s.mem p) ∧
      (∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
        r ≠ rT3 → r ≠ rT4 → y.regs r = s.regs r) := by
  have hlen_x : j0 < I.adj[u].length := by simp only [List.length_cons] at hj; omega
  have hin_lt : in0 + j0 < I.m := by
    have h1 := csrOffset_succ (adj := I.adj) hu; have h2 := csrOffset_succ_le_m hu
    rw [hin0]; omega
  have hread : s.mem (edgeInBase I + (in0 + j0)) = x := by
    have h0 := hget 0 (by simp only [List.length_cons]; omega); simp only [Nat.add_zero] at h0
    have hfl := hIn.edges.get (in0 + j0) (by rw [length_flatten_eq_numEdges]; exact hin_lt)
    subst hin0; rw [hfl, getElem_flatten_csrOffset hu hlen_x, h0]; rfl
  have hcond : (Cond.lt rJ rDeg).Holds s := by simp only [Cond.Holds]; omega
  let keep := decide (x < I.n ∧ x ≠ u) && !seenFn x
  let seenFn' := if keep then fun v => seenFn v || v == x else seenFn
  let acc' := if keep then acc ++ [x] else acc
  obtain ⟨z, hzExec, hzIn, hzJ, hzInI, hzOut, hzSeen, hzSF, hzAcc, hzFr, hzRegs⟩ :=
    initNormInner_body_step hfit hst hin_lt hle hIn hread hrN hrI hrEI hrB1 hrB2
      hrJ hrIn hrOut hrStp hr1 hseen hseenFn hAcc
  have hget' : ∀ q (hq : q < xs.length), I.adj[u][j0 + 1 + q]'(by
      simp only [List.length_cons] at hj; omega) = xs[q] := fun q hq => by
    have h1 := hget (q + 1) (by simp only [List.length_cons]; omega)
    simpa only [show j0 + (q + 1) = j0 + 1 + q by omega, List.getElem_cons_succ] using h1
  have hacc'_le : acc'.length ≤ acc.length + 1 := by
    dsimp only [acc']
    split_ifs <;> simp only [List.length_append, List.length_singleton, Nat.le_succ, le_refl]
  have hrz : ∀ {r : Fin 24},
      decide (r ≠ rJ ∧ r ≠ rInIdx ∧ r ≠ rOutIdx ∧ r ≠ rT1 ∧ r ≠ rT2 ∧ r ≠ rT3 ∧ r ≠ rT4) = true →
      z.regs r = s.regs r := fun hr => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := of_decide_eq_true hr
    exact hzRegs _ h1 h2 h3 h4 h5 h6 h7
  obtain ⟨y, hyExec, hyIn, hyOut, hyLe, hyAcc, hySeen, hyFr, hyRegs⟩ :=
    ih (j0 + 1) seenFn' acc' z (by simp only [List.length_cons] at hj; omega) hget' hzIn
      ((hrz rfl).trans hrN) ((hrz rfl).trans hrI) ((hrz rfl).trans hrEI)
      ((hrz rfl).trans hrB1) ((hrz rfl).trans hrB2) ((hrz rfl).trans hrDeg)
      hzJ hzInI hzOut (by omega) ((hrz rfl).trans hrStp) ((hrz rfl).trans hr1) hzSeen hzSF hzAcc
  have hacc_cat := dedupKeep_acc_cons (n := I.n) (u := u) (x := x) (xs := xs) (acc := acc)
    (seenFn := seenFn)
  have hlen_cat : acc.length +
      (dedupKeep seenFn ((x :: xs).filter fun v => decide (v < I.n ∧ v ≠ u))).length =
      acc'.length + (dedupKeep seenFn' (xs.filter fun v => decide (v < I.n ∧ v ≠ u))).length := by
    have := congrArg List.length hacc_cat; simpa only [List.length_append] using this
  have hloop_exec : ExecWithin w initNormInner s y (22 * (x :: xs).length + 2) := by
    obtain ⟨_, he, rfl⟩ : ∃ y', ExecWithin w initNormInner s y' (22 * (x :: xs).length + 2) ∧
        y' = y :=
      WP.exists_execWithin (by
        unfold initNormInner
        exact WP.loop_iter hcond (WP.of_execWithin hzExec (WP.of_execWithin hyExec
          ⟨by simp only [List.length_cons]; omega, rfl⟩)))
    exact he
  exact ⟨y, hloop_exec, hyIn, by omega, hyLe, by rw [hacc_cat]; exact hyAcc, hySeen,
    initNormInner_cons_frame hlen_cat hzFr hyFr,
    fun r h1 h2 h3 h4 h5 h6 h7 => (hyRegs r h1 h2 h3 h4 h5 h6 h7).trans
      (hzRegs r h1 h2 h3 h4 h5 h6 h7)⟩

/-- Inner loop spec for `initNormInner`: scans `es` from input flat edges, appending the
filtered and deduplicated neighbours into `edge[out0 + acc.length ..]`. -/
private theorem initNormInner_spec {I : WeightedInstance} {w st u out0 in0 stamp : ℕ}
    (hu : u < I.n) (hfit : Fits w (stateEnd st I.n I.m))
    (hst : st = I.limbWords.length + 1)
    (hin0 : in0 = csrOffset I.adj u) (_ : out0 ≤ in0) :
    ∀ (es : List ℕ) (j0 : ℕ) (seenFn : ℕ → Bool) (acc : List ℕ) (s : Data 24)
      (hj : j0 + es.length = I.adj[u].length),
      (∀ q (hq : q < es.length), I.adj[u][j0 + q]'(by omega) = es[q]) →
      InputSlices I s.mem →
      s.regs rN = I.n → s.regs rI = u → s.regs rEdgeIn = edgeInBase I →
      s.regs rB1 = edgeBase st I.n → s.regs rB2 = seenBase st I.n →
      s.regs rDeg = I.adj[u].length → s.regs rJ = j0 →
      s.regs rInIdx = in0 + j0 → s.regs rOutIdx = out0 + acc.length →
      out0 + acc.length ≤ in0 + j0 →
      s.regs rStamp = stamp → s.regs rC1 = 1 →
      (∀ v < I.n, s.mem (seenBase st I.n + v) ≤ stamp) →
      (∀ v < I.n, seenFn v = decide (s.mem (seenBase st I.n + v) = stamp)) →
      Block.HoldsList (edgeBase st I.n + out0) acc s.mem →
      ∃ y, ExecWithin w initNormInner s y (22 * es.length + 2) ∧
        let res := dedupKeep seenFn (es.filter fun x => decide (x < I.n ∧ x ≠ u))
        y.regs rInIdx = in0 + I.adj[u].length ∧
        y.regs rOutIdx = out0 + acc.length + res.length ∧
        y.regs rOutIdx ≤ y.regs rInIdx ∧
        Block.HoldsList (edgeBase st I.n + out0) (acc ++ res) y.mem ∧
        (∀ v < I.n, y.mem (seenBase st I.n + v) ≤ stamp) ∧
        (∀ p, p < seenBase st I.n ∨
          (seenBase st I.n + I.n ≤ p ∧ p < edgeBase st I.n + out0 + acc.length) ∨
          edgeBase st I.n + out0 + acc.length + res.length ≤ p → y.mem p = s.mem p) ∧
        (∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
          r ≠ rT3 → r ≠ rT4 → y.regs r = s.regs r) := by
  intro es
  induction es with
  | nil =>
    intro j0 seenFn acc s hj _ _ _ _ _ _ _ _ hrJ hrIn hrOut hle _ _ hseen _ hAcc
    simp only [List.length_nil, Nat.add_zero] at hj
    have hexit : ¬ (Cond.lt rJ rDeg).Holds s := by simp only [Cond.Holds]; omega
    exact ⟨s, (ExecWithin.loop_exit hexit).mono (by omega), by omega,
      by simp only [List.filter_nil, dedupKeep, List.length_nil, Nat.add_zero]; exact hrOut,
      by omega, by simp only [List.filter_nil, dedupKeep, List.append_nil]; exact hAcc, hseen,
      fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  | cons x xs ih =>
    intro j0 seenFn acc s hj hget hIn hrN hrI hrEI hrB1 hrB2 hrDeg hrJ hrIn hrOut hle
      hrStp hr1 hseen hseenFn hAcc
    exact initNormInner_cons_step hu hfit hst hin0 ih hj hget hIn hrN hrI hrEI hrB1 hrB2 hrDeg
      hrJ hrIn hrOut hle hrStp hr1 hseen hseenFn hAcc

/-- Loop invariant for `initNormCode`. -/
private structure InitNormInv (I : WeightedInstance) (mem0 : ℕ → ℕ) (z : Data 24) : Prop where
  inputSlices : InputSlices I z.mem
  regs_rSt_eq : z.regs rSt = I.limbWords.length + 1
  regs_rFr_eq : z.regs rFr = stateEnd (I.limbWords.length + 1) I.n I.m
  regs_rN_eq : z.regs rN = I.n
  regs_rDegIn_eq : z.regs rDegIn = degInBase I
  regs_rEdgeIn_eq : z.regs rEdgeIn = edgeInBase I
  regs_rB1_eq : z.regs rB1 = edgeBase (I.limbWords.length + 1) I.n
  regs_rB2_eq : z.regs rB2 = seenBase (I.limbWords.length + 1) I.n
  regs_rC0_eq : z.regs rC0 = 0
  regs_rC1_eq : z.regs rC1 = 1
  regs_rI_le : z.regs rI ≤ I.n
  regs_rStamp_le : z.regs rStamp ≤ z.regs rI
  regs_rInIdx_eq : z.regs rInIdx = csrOffset I.adj (z.regs rI)
  regs_rOutIdx_eq : z.regs rOutIdx = csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI)
  regs_rOutIdx_le : z.regs rOutIdx ≤ z.regs rInIdx
  off : ∀ u < z.regs rI,
    z.mem (offBase (I.limbWords.length + 1) I.n + u) =
      csrOffset (Algorithm.normalize I.adj I.terminals) u
  edge : ∀ u (hu : u < I.n), u < z.regs rI →
    ∀ j (hj : j < ((Algorithm.normalize I.adj I.terminals)[u]'(by
      unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)).length),
    z.mem (edgeBase (I.limbWords.length + 1) I.n +
      csrOffset (Algorithm.normalize I.adj I.terminals) u + j) =
      ((Algorithm.normalize I.adj I.terminals)[u]'(by
        unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu))[j]
  seen_le : ∀ v < I.n, z.mem (seenBase (I.limbWords.length + 1) I.n + v) ≤ z.regs rStamp
  hdr_cap_edges_eq : z.mem (I.limbWords.length + 1 + hdrCapEdges) = I.m
  mem_frame : ∀ p, p < I.limbWords.length + 1 + hdrStamp ∨
    (I.limbWords.length + 1 + 16 ≤ p ∧ p < seenBase (I.limbWords.length + 1) I.n) ∨
    stateEnd (I.limbWords.length + 1) I.n I.m ≤ p → z.mem p = mem0 p

/-- Helper: memory invariants (`off`, `edge`, `seen_le`, `hdr_cap_edges_eq`, `mem_frame`) for
the terminal-row branch of `initNormBody`. -/
private theorem initNormBody_term_mem_inv {I : WeightedInstance} {mem0 : ℕ → ℕ}
    {z : Data 24} (hIz : InitNormInv I mem0 z) (hu : z.regs rI < I.n)
    (huT : z.regs rI ∈ I.terminals) :
    let st := I.limbWords.length + 1
    let adj' := Algorithm.normalize I.adj I.terminals
    let mem' := Function.update z.mem (offBase st I.n + z.regs rI) (csrOffset adj' (z.regs rI))
    (∀ u' < z.regs rI + 1, mem' (offBase st I.n + u') = csrOffset adj' u') ∧
    (∀ u' (hu' : u' < I.n), u' < z.regs rI + 1 →
      ∀ j (hj : j < (adj'[u']'(by
        unfold adj' Algorithm.normalize; rw [List.length_mapIdx]; exact hu')).length),
      mem' (edgeBase st I.n + csrOffset adj' u' + j) =
        (adj'[u']'(by unfold adj' Algorithm.normalize; rw [List.length_mapIdx]; exact hu'))[j]) ∧
    (∀ v < I.n, mem' (seenBase st I.n + v) ≤ z.regs rStamp) ∧
    mem' (st + hdrCapEdges) = I.m ∧
    (∀ p, p < st + hdrStamp ∨ (st + 16 ≤ p ∧ p < seenBase st I.n) ∨
      stateEnd st I.n I.m ≤ p → mem' p = mem0 p) := by
  intro st adj' mem'
  have hadj'_len : adj'.length = I.n := by unfold adj' Algorithm.normalize; exact List.length_mapIdx
  have hrow_nil : adj'[z.regs rI]'(by omega) = [] := by
    rw [getElem_normalize hu]; simp only [huT, ↓reduceIte]
  refine ⟨fun u' hu' => ?_, fun u' hu' hu'' j hj => ?_,
    fun v hv => by
      dsimp only [mem', seenBase, offBase]
      rw [Function.update_of_ne (by omega)]; exact hIz.seen_le v hv,
    by dsimp only [mem', hdrCapEdges, offBase]
       rw [Function.update_of_ne (by omega)]; exact hIz.hdr_cap_edges_eq,
    fun p hp => by
      dsimp only [mem', hdrStamp, seenBase, offBase, stateEnd] at hp ⊢
      rcases hp with h1 | ⟨h2, h3⟩ | h4 <;>
        (rw [Function.update_of_ne (by omega)]; exact hIz.mem_frame p (by
          dsimp only [hdrStamp, seenBase, stateEnd]; omega))⟩
  · dsimp only [mem', offBase]
    by_cases huu : u' = z.regs rI
    · subst huu; exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]; exact hIz.off u' (by omega)
  · dsimp only [mem', edgeBase, offBase]
    by_cases huu : u' = z.regs rI
    · subst huu; rw [hrow_nil] at hj; simp only [List.length_nil] at hj; omega
    · rw [Function.update_of_ne (by omega)]; exact hIz.edge u' hu' (by omega) j hj

/-- Helper: terminal-row branch of `initNormBody_step` (`u ∈ I.terminals`). -/
private theorem initNormBody_term {I : WeightedInstance} {w : ℕ} {mem0 : ℕ → ℕ}
    {z : Data 24} (hIz : InitNormInv I mem0 z) (hu : z.regs rI < I.n)
    (huT : z.regs rI ∈ I.terminals)
    (hzOP : z.mem (I.limbWords.length + 1 + 11) = offBase (I.limbWords.length + 1) I.n)
    (hzITP : z.mem (I.limbWords.length + 1 + 7) = isTermBase (I.limbWords.length + 1) I.n)
    (hIT1 : z.mem (isTermBase (I.limbWords.length + 1) I.n + z.regs rI) = 1)
    (hdeg_read : z.mem (degInBase I + z.regs rI) = I.adj[z.regs rI].length)
    (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m)) :
    ∃ y, ExecWithin w initNormBody z y (22 + 22 * I.adj[z.regs rI].length) ∧
      InitNormInv I mem0 y ∧
      (22 + 22 * I.adj[z.regs rI].length) + 2 +
        (24 * (I.n - y.regs rI) + 22 * (I.m - y.regs rInIdx)) ≤
      24 * (I.n - z.regs rI) + 22 * (I.m - z.regs rInIdx) := by
  let st := I.limbWords.length + 1; let adj' := Algorithm.normalize I.adj I.terminals
  let u := z.regs rI; have htot := limbWords_length_eq I
  have hadj'_len : adj'.length = I.n := by unfold adj' Algorithm.normalize; exact List.length_mapIdx
  have hf_se : ∀ v, v ≤ st + 17 + 9 * I.n + I.m → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hin_succ : csrOffset I.adj (u + 1) = csrOffset I.adj u + I.adj[u].length := csrOffset_succ hu
  have hin_le_m : csrOffset I.adj (u + 1) ≤ I.m := by
    simpa only [WeightedInstance.m, Algorithm.numEdges] using
      csrOffset_le_numEdges (adj := I.adj) (u := u + 1)
        (by dsimp only [WeightedInstance.n] at hu; omega)
  have hrow_nil : adj'[u]'(by omega) = [] := by
    rw [getElem_normalize hu]; simp only [huT, ↓reduceIte]
  have hoff'_succ : csrOffset adj' (u + 1) = csrOffset adj' u + (adj'[u]'(by omega)).length :=
    csrOffset_succ (by omega)
  have hf11 : Fits w (st + 11) := hf_se _ (by omega)
  have hf_off : Fits w (offBase st I.n + u) := hf_se _ (by dsimp only [offBase]; omega)
  have hf_deg : Fits w (degInBase I + u) := hf_se _ (by dsimp only [edgeInBase] at htot; omega)
  have hf_it : Fits w (isTermBase st I.n + u) := hf_se _ (by dsimp only [isTermBase]; omega)
  have hf_u1 : Fits w (u + 1) := hf_se _ (by omega)
  have hf_in_succ : Fits w (csrOffset I.adj u + I.adj[u].length) := hf_se _ (by omega)
  have hne_itp : st + 7 ≠ offBase st I.n + u := by dsimp only [offBase]; omega
  have hne_it : isTermBase st I.n + u ≠ offBase st I.n + u := by
    dsimp only [isTermBase, offBase]; omega
  have hne_deg : degInBase I + u ≠ offBase st I.n + u := by
    dsimp only [offBase, edgeInBase] at htot ⊢; omega
  obtain ⟨hoff', hedge', hseen', hcap', hfr'⟩ := initNormBody_term_mem_inv hIz hu huT
  refine WP.exists_execWithin ?_; unfold initNormBody
  wram_exec [hIz.regs_rSt_eq, hIz.regs_rFr_eq, hIz.regs_rN_eq, hIz.regs_rDegIn_eq,
    hIz.regs_rEdgeIn_eq, hIz.regs_rB1_eq, hIz.regs_rB2_eq, hIz.regs_rC0_eq, hIz.regs_rC1_eq,
    hIz.regs_rInIdx_eq, hIz.regs_rOutIdx_eq, hzOP, hzITP, hIT1, hdeg_read, hne_itp, hne_it, hne_deg,
    hf11, hf_off, hf_deg, hf_it, hf_u1, hf_in_succ]
  refine ⟨⟨hIz.inputSlices.frame fun p hp => by dsimp only [offBase]; wram_simp,
    by wram_simp [hIz.regs_rSt_eq], by wram_simp [hIz.regs_rFr_eq], by wram_simp [hIz.regs_rN_eq],
    by wram_simp [hIz.regs_rDegIn_eq], by wram_simp [hIz.regs_rEdgeIn_eq],
    by wram_simp [hIz.regs_rB1_eq], by wram_simp [hIz.regs_rB2_eq],
    by wram_simp [hIz.regs_rC0_eq], by wram_simp [hIz.regs_rC1_eq],
    by wram_simp; omega, by wram_simp; have := hIz.regs_rStamp_le; omega,
    by wram_simp; exact hin_succ.symm,
    by wram_simp [hIz.regs_rOutIdx_eq]; rw [hoff'_succ, hrow_nil, List.length_nil, Nat.add_zero],
    by wram_simp; have := hIz.regs_rOutIdx_le; have := hIz.regs_rInIdx_eq; have :=
       hIz.regs_rOutIdx_eq; omega,
    fun u' hu' => by wram_simp at hu' ⊢; exact hoff' u' hu',
    fun u' hu' hu'' j hj => by wram_simp at hu'' ⊢; exact hedge' u' hu' hu'' j hj,
    fun v hv => by wram_simp; exact hseen' v hv,
    by wram_simp; exact hcap', fun p hp => by wram_simp; exact hfr' p hp⟩,
    by wram_simp; have := hIz.regs_rInIdx_eq; dsimp only [u] at hin_succ hin_le_m ⊢; omega⟩

/-- Helper: memory invariants (`off`, `edge`, `mem_frame`) after `initNormInner` in the
non-terminal branch of `initNormBody`. -/
private theorem initNormBody_nonterm_mem_inv {I : WeightedInstance} {mem0 : ℕ → ℕ}
    {z z1 w1 : Data 24} (hIz : InitNormInv I mem0 z) (hu : z.regs rI < I.n)
    (hz1_mem : ∀ p, z1.mem p = Function.update z.mem
      (offBase (I.limbWords.length + 1) I.n + z.regs rI)
      (csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI)) p)
    (hwIn : w1.regs rInIdx = csrOffset I.adj (z.regs rI) + I.adj[z.regs rI].length)
    (hwOut : w1.regs rOutIdx = csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI) + 0 +
      ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
        unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)).length)
    (hwLe : w1.regs rOutIdx ≤ w1.regs rInIdx)
    (hwAcc : Block.HoldsList
      (edgeBase (I.limbWords.length + 1) I.n +
        csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI))
      ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
        unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)) w1.mem)
    (hw_pres : ∀ p, p < seenBase (I.limbWords.length + 1) I.n ∨
      (seenBase (I.limbWords.length + 1) I.n + I.n ≤ p ∧
        p < edgeBase (I.limbWords.length + 1) I.n +
          csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI)) ∨
      edgeBase (I.limbWords.length + 1) I.n +
        csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI) +
        ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
          unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)).length ≤ p →
      w1.mem p = z1.mem p) :
    let st := I.limbWords.length + 1
    let adj' := Algorithm.normalize I.adj I.terminals
    (∀ u' < z.regs rI + 1, w1.mem (offBase st I.n + u') = csrOffset adj' u') ∧
    (∀ u' (hu' : u' < I.n), u' < z.regs rI + 1 →
      ∀ j (hj : j < (adj'[u']'(by
        unfold adj' Algorithm.normalize; rw [List.length_mapIdx]; exact hu')).length),
      w1.mem (edgeBase st I.n + csrOffset adj' u' + j) =
        (adj'[u']'(by unfold adj' Algorithm.normalize; rw [List.length_mapIdx]; exact hu'))[j]) ∧
    (∀ p, p < st + hdrStamp ∨ (st + 16 ≤ p ∧ p < seenBase st I.n) ∨
      stateEnd st I.n I.m ≤ p → w1.mem p = mem0 p) := by
  intro st adj'; let u := z.regs rI
  have hadj'_len : adj'.length = I.n := by unfold adj' Algorithm.normalize; exact List.length_mapIdx
  have hin_succ : csrOffset I.adj (u + 1) = csrOffset I.adj u + I.adj[u].length := csrOffset_succ hu
  have hin_le_m : csrOffset I.adj (u + 1) ≤ I.m := by
    simpa only [WeightedInstance.m, Algorithm.numEdges] using
      csrOffset_le_numEdges (adj := I.adj) (u := u + 1)
        (by dsimp only [WeightedInstance.n] at hu; omega)
  refine ⟨fun u' hu' => ?_, fun u' hu' hu'' j hj => ?_, fun p hp => ?_⟩
  · rw [hw_pres _ (Or.inr (Or.inl ⟨by dsimp only [seenBase, offBase, st]; omega,
      by dsimp only [offBase, edgeBase, st]; omega⟩)), hz1_mem]
    by_cases huu : u' = u
    · subst huu; exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by dsimp only [offBase, st, u] at huu ⊢; omega)]
      exact hIz.off u' (by omega)
  · by_cases huu : u' = u
    · subst huu; simpa only [st, adj', u, Nat.add_assoc] using hwAcc.get j hj
    · have hlt_off : csrOffset adj' u' + j < csrOffset adj' u := by
        have h1 := csrOffset_succ (adj := adj') (u := u') (by omega)
        have h2 := csrOffset_mono (adj := adj') (u := u' + 1) (v := u) (by omega) (by omega)
        dsimp only [adj'] at h1 h2 hj ⊢; omega
      rw [hw_pres _ (Or.inr (Or.inl ⟨by dsimp only [seenBase, edgeBase, st]; omega,
        by dsimp only [st, adj', u] at hlt_off ⊢; omega⟩)), hz1_mem,
        Function.update_of_ne (by dsimp only [offBase, edgeBase, st]; omega)]
      exact hIz.edge u' hu' (by omega) j hj
  · rw [hw_pres p (by
      rcases hp with h1 | ⟨h2, h3⟩ | h4
      · exact Or.inl (by dsimp only [hdrStamp, seenBase] at h1 ⊢; omega)
      · exact Or.inl h3
      · refine Or.inr (Or.inr ?_); dsimp only [edgeBase, stateEnd] at h4 ⊢
        have hle1 : csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI) +
            ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
              unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)).length ≤ I.m := by
          dsimp only [adj', u] at hwOut hwIn hin_succ hin_le_m ⊢; omega
        omega), hz1_mem]
    dsimp only [hdrStamp, seenBase, offBase, stateEnd] at hp ⊢
    rcases hp with h1 | ⟨h2, h3⟩ | h4 <;>
      (rw [Function.update_of_ne (by omega)]; exact hIz.mem_frame p (by
        dsimp only [hdrStamp, seenBase, stateEnd]; omega))

/-- Helper: re-establish `InitNormInv` after `initNormInner` and `rI ← rI + rC1` in the
non-terminal branch of `initNormBody`. -/
private theorem initNormBody_nonterm_inv {I : WeightedInstance} {mem0 : ℕ → ℕ}
    {z z1 w1 : Data 24} (hIz : InitNormInv I mem0 z) (hu : z.regs rI < I.n)
    (hz1In : InputSlices I z1.mem)
    (hz1_mem : ∀ p, z1.mem p = Function.update z.mem
      (offBase (I.limbWords.length + 1) I.n + z.regs rI)
      (csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI)) p)
    (hwIn : w1.regs rInIdx = csrOffset I.adj (z.regs rI) + I.adj[z.regs rI].length)
    (hwOut : w1.regs rOutIdx = csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI) + 0 +
      ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
        unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)).length)
    (hwLe : w1.regs rOutIdx ≤ w1.regs rInIdx)
    (hwAcc : Block.HoldsList
      (edgeBase (I.limbWords.length + 1) I.n +
        csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI))
      ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
        unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)) w1.mem)
    (hwSeen : ∀ v < I.n, w1.mem (seenBase (I.limbWords.length + 1) I.n + v) ≤ z.regs rStamp + 1)
    (hw_pres : ∀ p, p < seenBase (I.limbWords.length + 1) I.n ∨
      (seenBase (I.limbWords.length + 1) I.n + I.n ≤ p ∧
        p < edgeBase (I.limbWords.length + 1) I.n +
          csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI)) ∨
      edgeBase (I.limbWords.length + 1) I.n +
        csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI) +
        ((Algorithm.normalize I.adj I.terminals)[z.regs rI]'(by
          unfold Algorithm.normalize; rw [List.length_mapIdx]; exact hu)).length ≤ p →
      w1.mem p = z1.mem p)
    (hw_r : ∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
      r ≠ rT3 → r ≠ rT4 → r ≠ rDeg → r ≠ rStamp → w1.regs r = z.regs r)
    (hw_stp : w1.regs rStamp = z.regs rStamp + 1) :
    InitNormInv I mem0 (w1.set rI (z.regs rI + 1)) := by
  let adj' := Algorithm.normalize I.adj I.terminals; let u := z.regs rI
  have hadj'_len : adj'.length = I.n := by unfold adj' Algorithm.normalize; exact List.length_mapIdx
  have hin_succ : csrOffset I.adj (u + 1) = csrOffset I.adj u + I.adj[u].length := csrOffset_succ hu
  have hoff'_succ : csrOffset adj' (u + 1) = csrOffset adj' u + (adj'[u]'(by omega)).length :=
    csrOffset_succ (by omega)
  obtain ⟨hoff', hedge', hfr'⟩ :=
    initNormBody_nonterm_mem_inv hIz hu hz1_mem hwIn hwOut hwLe hwAcc hw_pres
  refine ⟨hz1In.frame fun p hp => by
      wram_simp; exact hw_pres p (Or.inl (by dsimp only [seenBase]; omega)),
    by wram_simp; rw [hw_r rSt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rSt_eq],
    by wram_simp; rw [hw_r rFr (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rFr_eq],
    by wram_simp; rw [hw_r rN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rN_eq],
    by wram_simp; rw [hw_r rDegIn (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rDegIn_eq],
    by wram_simp; rw [hw_r rEdgeIn (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rEdgeIn_eq],
    by wram_simp; rw [hw_r rB1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rB1_eq],
    by wram_simp; rw [hw_r rB2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rB2_eq],
    by wram_simp; rw [hw_r rC0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rC0_eq],
    by wram_simp; rw [hw_r rC1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hIz.regs_rC1_eq],
    by wram_simp; omega, by wram_simp [hw_stp]; have := hIz.regs_rStamp_le; omega,
    by wram_simp [hwIn]; exact hin_succ.symm,
    by wram_simp [hwOut]; exact hoff'_succ.symm, by wram_simp; exact hwLe,
    fun u' hu' => by wram_simp at hu' ⊢; exact hoff' u' hu',
    fun u' hu' hu'' j hj => by wram_simp at hu'' ⊢; exact hedge' u' hu' hu'' j hj,
    fun v hv => by wram_simp [hw_stp]; exact hwSeen v hv,
    by wram_simp; rw [hw_pres _ (Or.inl (by dsimp only [hdrCapEdges, seenBase]; omega)), hz1_mem]
       rw [Function.update_of_ne (by dsimp only [hdrCapEdges, offBase]; omega)]
       exact hIz.hdr_cap_edges_eq,
    fun p hp => by wram_simp; exact hfr' p hp⟩

/-- Helper: run `initNormInner` and finish the non-terminal branch of `initNormBody`. -/
private theorem initNormBody_nonterm_tail {I : WeightedInstance} {w : ℕ} {mem0 : ℕ → ℕ}
    {z z1 : Data 24} (hIz : InitNormInv I mem0 z) (hu : z.regs rI < I.n)
    (huT : z.regs rI ∉ I.terminals)
    (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m))
    (hz1_mem : ∀ p, z1.mem p = Function.update z.mem
      (offBase (I.limbWords.length + 1) I.n + z.regs rI)
      (csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI)) p)
    (hz1_rN : z1.regs rN = I.n) (hz1_rI : z1.regs rI = z.regs rI)
    (hz1_rEI : z1.regs rEdgeIn = edgeInBase I)
    (hz1_rB1 : z1.regs rB1 = edgeBase (I.limbWords.length + 1) I.n)
    (hz1_rB2 : z1.regs rB2 = seenBase (I.limbWords.length + 1) I.n)
    (hz1_rDeg : z1.regs rDeg = I.adj[z.regs rI].length) (hz1_rJ : z1.regs rJ = 0)
    (hz1_rIn : z1.regs rInIdx = csrOffset I.adj (z.regs rI))
    (hz1_rOut : z1.regs rOutIdx = csrOffset (Algorithm.normalize I.adj I.terminals) (z.regs rI))
    (hz1_rStp : z1.regs rStamp = z.regs rStamp + 1) (hz1_rC1 : z1.regs rC1 = 1)
    (hz1_r : ∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
      r ≠ rT3 → r ≠ rT4 → r ≠ rDeg → r ≠ rStamp → z1.regs r = z.regs r) :
    ∃ y, ExecWithin w (initNormInner.seq (Code.op (Op.bin BinOp.add rI rI rC1))) z1 y
      (22 * I.adj[z.regs rI].length + 3) ∧
      InitNormInv I mem0 y ∧
      (22 + 22 * I.adj[z.regs rI].length) + 2 +
        (24 * (I.n - y.regs rI) + 22 * (I.m - y.regs rInIdx)) ≤
      24 * (I.n - z.regs rI) + 22 * (I.m - z.regs rInIdx) := by
  let st := I.limbWords.length + 1; let adj' := Algorithm.normalize I.adj I.terminals
  let u := z.regs rI
  have hadj'_len : adj'.length = I.n := by unfold adj' Algorithm.normalize; exact List.length_mapIdx
  have hres_eq : dedupKeep (fun _ => false) (I.adj[u].filter fun x => decide (x < I.n ∧ x ≠ u)) =
      adj'[u]'(by omega) := by
    have h := getElem_normalize (I := I) hu; simp only [huT, ↓reduceIte] at h; exact h.symm
  have hz1In : InputSlices I z1.mem := hIz.inputSlices.frame fun p hp => by
    rw [hz1_mem, Function.update_of_ne (by dsimp only [offBase]; omega)]
  have hz1Seen : ∀ v < I.n, z1.mem (seenBase st I.n + v) ≤ z.regs rStamp + 1 := fun v hv => by
    rw [hz1_mem, Function.update_of_ne (by dsimp only [seenBase, offBase]; omega)]
    exact Nat.le_trans (hIz.seen_le v hv) (Nat.le_succ _)
  have hz1SeenFn : ∀ v < I.n, false = decide (z1.mem (seenBase st I.n + v) = z.regs rStamp + 1) :=
    fun v hv => by
      rw [hz1_mem, Function.update_of_ne (by dsimp only [seenBase, offBase]; omega)]
      have hlt := hIz.seen_le v hv
      have hne : z.mem (seenBase (I.limbWords.length + 1) I.n + v) ≠ z.regs rStamp + 1 := by omega
      simp only [st, hne, decide_false]
  obtain ⟨w1, hwExec, hwIn, hwOut, hwLe, hwAcc, hwSeen, hwFr, hwRegs⟩ :=
    initNormInner_spec (out0 := csrOffset adj' u) hu hfit rfl rfl
      (by rw [← hIz.regs_rInIdx_eq, ← hIz.regs_rOutIdx_eq]; exact hIz.regs_rOutIdx_le)
      I.adj[u] 0 (fun _ => false) [] z1 (by simp only [zero_add]; rfl)
      (fun _ _ => by simp only [zero_add]; rfl) hz1In hz1_rN hz1_rI hz1_rEI hz1_rB1 hz1_rB2
      hz1_rDeg hz1_rJ hz1_rIn (by rw [hz1_rOut]; simp only [List.length_nil, Nat.add_zero]; rfl)
      (by simp only [List.length_nil, Nat.add_zero]
          rw [← hIz.regs_rInIdx_eq, ← hIz.regs_rOutIdx_eq]; exact hIz.regs_rOutIdx_le)
      hz1_rStp hz1_rC1 hz1Seen hz1SeenFn (Block.holdsList_nil _ _)
  have hw_r : ∀ r : Fin 24, r ≠ rJ → r ≠ rInIdx → r ≠ rOutIdx → r ≠ rT1 → r ≠ rT2 →
      r ≠ rT3 → r ≠ rT4 → r ≠ rDeg → r ≠ rStamp → w1.regs r = z.regs r :=
    fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      (hwRegs r h1 h2 h3 h4 h5 h6 h7).trans (hz1_r r h1 h2 h3 h4 h5 h6 h7 h8 h9)
  have hw_rI : w1.regs rI = u := hw_r rI (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw_r1 : w1.regs rC1 = 1 := (hw_r rC1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hIz.regs_rC1_eq
  have hw_stp : w1.regs rStamp = z.regs rStamp + 1 := (hwRegs rStamp (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz1_rStp
  have hf_u1 : Fits w (u + 1) := hfit.of_le (by dsimp only [stateEnd]; omega)
  have hin_succ := csrOffset_succ hu; have hin_le_m := csrOffset_succ_le_m hu
  have ⟨_, haddExec, hy_eq⟩ : ∃ y, ExecWithin w (Code.op (Op.bin BinOp.add rI rI rC1)) w1 y 1 ∧
      y = w1.set rI (z.regs rI + 1) := by
    refine WP.exists_execWithin ?_; wram_exec [hw_rI, hw_r1, hf_u1]; rfl
  subst hy_eq; dsimp only [adj', u] at hres_eq hwIn hwOut hwAcc hwFr
  exact ⟨w1.set rI (z.regs rI + 1), (hwExec.seq haddExec).mono (by dsimp only [u]; omega),
    initNormBody_nonterm_inv hIz hu hz1In hz1_mem hwIn
      (by simpa only [List.length_nil, hres_eq] using hwOut) hwLe
      (by simpa only [List.nil_append, hres_eq] using hwAcc) hwSeen
      (fun p hp => hwFr p (by simpa only [List.length_nil, Nat.add_zero, hres_eq] using hp))
      hw_r hw_stp,
    by wram_simp [hwIn]; rw [hIz.regs_rInIdx_eq, ← hin_succ]; omega⟩

/-- Helper: non-terminal-row branch of `initNormBody_step` (`u ∉ I.terminals`). -/
private theorem initNormBody_nonterm {I : WeightedInstance} {w : ℕ} {mem0 : ℕ → ℕ}
    {z : Data 24} (hIz : InitNormInv I mem0 z) (hu : z.regs rI < I.n)
    (huT : z.regs rI ∉ I.terminals)
    (hzOP : z.mem (I.limbWords.length + 1 + 11) = offBase (I.limbWords.length + 1) I.n)
    (hzITP : z.mem (I.limbWords.length + 1 + 7) = isTermBase (I.limbWords.length + 1) I.n)
    (hIT0 : z.mem (isTermBase (I.limbWords.length + 1) I.n + z.regs rI) = 0)
    (hdeg_read : z.mem (degInBase I + z.regs rI) = I.adj[z.regs rI].length)
    (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m)) :
    ∃ y, ExecWithin w initNormBody z y (22 + 22 * I.adj[z.regs rI].length) ∧
      InitNormInv I mem0 y ∧
      (22 + 22 * I.adj[z.regs rI].length) + 2 +
        (24 * (I.n - y.regs rI) + 22 * (I.m - y.regs rInIdx)) ≤
      24 * (I.n - z.regs rI) + 22 * (I.m - z.regs rInIdx) := by
  let st := I.limbWords.length + 1; let u := z.regs rI; have htot := limbWords_length_eq I
  have hf_se : ∀ v, v ≤ st + 17 + 9 * I.n + I.m → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hf11 : Fits w (st + 11) := hf_se _ (by omega)
  have hf_off : Fits w (offBase st I.n + u) := hf_se _ (by dsimp only [offBase]; omega)
  have hf_deg : Fits w (degInBase I + u) := hf_se _ (by dsimp only [edgeInBase] at htot; omega)
  have hf_it : Fits w (isTermBase st I.n + u) := hf_se _ (by dsimp only [isTermBase]; omega)
  have hf_stp : Fits w (z.regs rStamp + 1) := hf_se _ (by have := hIz.regs_rStamp_le; omega)
  have hne_itp : st + 7 ≠ offBase st I.n + u := by dsimp only [offBase]; omega
  have hne_it : isTermBase st I.n + u ≠ offBase st I.n + u := by
    dsimp only [isTermBase, offBase]; omega
  have hne_deg : degInBase I + u ≠ offBase st I.n + u := by
    dsimp only [offBase, edgeInBase] at htot ⊢; omega
  refine WP.exists_execWithin ?_; unfold initNormBody
  wram_exec [hIz.regs_rSt_eq, hIz.regs_rFr_eq, hIz.regs_rN_eq, hIz.regs_rDegIn_eq,
    hIz.regs_rEdgeIn_eq, hIz.regs_rB1_eq, hIz.regs_rB2_eq, hIz.regs_rC0_eq, hIz.regs_rC1_eq,
    hIz.regs_rInIdx_eq, hIz.regs_rOutIdx_eq, hzOP, hzITP, hIT0, hdeg_read, hne_itp, hne_it, hne_deg,
    hf11, hf_off, hf_deg, hf_it, hf_stp]
  refine WP.name fun z1 hz1 => ?_
  obtain ⟨y, hyExec, hIy, hpot⟩ := initNormBody_nonterm_tail (z1 := z1) hIz hu huT hfit
    (fun p => by rw [hz1]; simp only [Data.set, Data.write])
    (by rw [hz1]; wram_simp [hIz.regs_rN_eq]) (by rw [hz1]; wram_simp)
    (by rw [hz1]; wram_simp [hIz.regs_rEdgeIn_eq]) (by rw [hz1]; wram_simp [hIz.regs_rB1_eq])
    (by rw [hz1]; wram_simp [hIz.regs_rB2_eq]) (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp)
    (by rw [hz1]; wram_simp [hIz.regs_rInIdx_eq]) (by rw [hz1]; wram_simp [hIz.regs_rOutIdx_eq])
    (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp [hIz.regs_rC1_eq])
    (fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      rw [hz1]; wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9])
  obtain ⟨_, ht, hE⟩ := hyExec
  cases hE with
  | seq h1 h2 =>
    exact WP.of_execWithin h1.within (WP.of_execWithin h2.within ⟨by omega, hIy, hpot⟩)

/-- One iteration of `initNormBody` preserves `InitNormInv` and drops the potential. -/
private theorem initNormBody_step {I : WeightedInstance} {w : ℕ} {mem0 : ℕ → ℕ}
    (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m))
    (hITP : mem0 (I.limbWords.length + 1 + hdrIsTermPtr) =
      isTermBase (I.limbWords.length + 1) I.n)
    (hOP : mem0 (I.limbWords.length + 1 + hdrOffPtr) = offBase (I.limbWords.length + 1) I.n)
    (hIT : ∀ v < I.n, mem0 (isTermBase (I.limbWords.length + 1) I.n + v) =
      if v ∈ I.terminals then 1 else 0)
    {z : Data 24} (hIz : InitNormInv I mem0 z) (hc : (Cond.lt rI rN).Holds z) :
    ∃ y T, ExecWithin w initNormBody z y T ∧ InitNormInv I mem0 y ∧
      T + 2 + (24 * (I.n - y.regs rI) + 22 * (I.m - y.regs rInIdx)) ≤
      24 * (I.n - z.regs rI) + 22 * (I.m - z.regs rInIdx) := by
  have hu : z.regs rI < I.n := by simp only [Cond.Holds] at hc; rw [hIz.regs_rN_eq] at hc; exact hc
  have hzOP : z.mem (I.limbWords.length + 1 + 11) = offBase (I.limbWords.length + 1) I.n :=
    (hIz.mem_frame _ (Or.inl (by dsimp only [hdrStamp]; omega))).trans hOP
  have hzITP : z.mem (I.limbWords.length + 1 + 7) = isTermBase (I.limbWords.length + 1) I.n :=
    (hIz.mem_frame _ (Or.inl (by dsimp only [hdrStamp]; omega))).trans hITP
  have hzITu : z.mem (isTermBase (I.limbWords.length + 1) I.n + z.regs rI) =
      if z.regs rI ∈ I.terminals then 1 else 0 :=
    (hIz.mem_frame _ (Or.inr (Or.inl (by
      dsimp only [isTermBase, seenBase]; omega)))).trans (hIT _ hu)
  have hdeg_read : z.mem (degInBase I + z.regs rI) = I.adj[z.regs rI].length := by
    have h := hIz.inputSlices.degs.get (z.regs rI) (by simp only [List.length_map]; exact hu)
    simpa only [List.getElem_map] using h
  by_cases huT : z.regs rI ∈ I.terminals
  · obtain ⟨y, h1, h2, h3⟩ := initNormBody_term hIz hu huT hzOP hzITP
      (by rw [hzITu]; simp only [huT, ↓reduceIte]) hdeg_read hfit
    exact ⟨y, _, h1, h2, h3⟩
  · obtain ⟨y, h1, h2, h3⟩ := initNormBody_nonterm hIz hu huT hzOP hzITP
      (by rw [hzITu]; simp only [huT, ↓reduceIte]) hdeg_read hfit
    exact ⟨y, _, h1, h2, h3⟩

/-- Helper: initial `InitNormInv` after the preamble of `initNormCode`. -/
private theorem initNorm_init_inv {I : WeightedInstance} {s z0 : Data 24}
    (hIn : InputSlices I s.mem)
    (hSeen0 : ∀ v < I.n, s.mem (seenBase (I.limbWords.length + 1) I.n + v) = 0)
    (hz0_mem : z0.mem = Function.update s.mem (I.limbWords.length + 1 + hdrCapEdges) I.m)
    (hz0St : z0.regs rSt = I.limbWords.length + 1)
    (hz0Fr : z0.regs rFr = stateEnd (I.limbWords.length + 1) I.n I.m)
    (hz0N : z0.regs rN = I.n) (hz0DI : z0.regs rDegIn = degInBase I)
    (hz0EI : z0.regs rEdgeIn = edgeInBase I)
    (hz0B1 : z0.regs rB1 = edgeBase (I.limbWords.length + 1) I.n)
    (hz0B2 : z0.regs rB2 = seenBase (I.limbWords.length + 1) I.n)
    (hz00 : z0.regs rC0 = 0) (hz01 : z0.regs rC1 = 1) (hz0I : z0.regs rI = 0)
    (hz0Stp : z0.regs rStamp = 0) (hz0In : z0.regs rInIdx = 0) (hz0Out : z0.regs rOutIdx = 0) :
    InitNormInv I s.mem z0 :=
  ⟨hIn.frame fun p hp => by
      rw [hz0_mem, Function.update_of_ne (by dsimp only [hdrCapEdges]; omega)],
    hz0St, hz0Fr, hz0N, hz0DI, hz0EI, hz0B1, hz0B2, hz00, hz01, by rw [hz0I]; exact Nat.zero_le _,
    by rw [hz0Stp, hz0I], by rw [hz0In, hz0I]; exact (csrOffset_zero _).symm,
    by rw [hz0Out, hz0I]; exact (csrOffset_zero _).symm, by rw [hz0Out, hz0In],
    fun u hu => by omega, fun u _ hu => by omega,
    fun v hv => by
      rw [hz0_mem, hz0Stp, Function.update_of_ne (by dsimp only [hdrCapEdges, seenBase]; omega),
        hSeen0 v hv],
    by rw [hz0_mem, Function.update_self],
    fun p hp => by
      rw [hz0_mem]; dsimp only [hdrStamp, hdrCapEdges, seenBase, stateEnd] at hp ⊢
      rcases hp with h1 | ⟨h2, h3⟩ | h4 <;> rw [Function.update_of_ne (by omega)]⟩

/-- Postcondition of Phase 6 (`initNormCode`): sets `rSt` and `rFr`, writes `hdrCapEdges = I.m`,
populates CSR `(off, edge)` for `Algorithm.normalize I.adj I.terminals`, bounds `seen` entries by
the stamp, and preserves outside memory. -/
structure InitNormPost (I : WeightedInstance) (s y : Data 24) : Prop where
  /-- Register `rSt` equals `I.limbWords.length + 1`. -/
  regs_rSt_eq : y.regs rSt = I.limbWords.length + 1
  /-- Register `rFr` equals `stateEnd (I.limbWords.length + 1) I.n I.m`. -/
  regs_rFr_eq : y.regs rFr = stateEnd (I.limbWords.length + 1) I.n I.m
  /-- Header word `hdrCapEdges` equals `I.m`. -/
  hdr_cap_edges_eq : y.mem (I.limbWords.length + 1 + hdrCapEdges) = I.m
  /-- Memory holds the CSR representation of `Algorithm.normalize I.adj I.terminals`. -/
  holdsCSR : HoldsCSR y.mem (offBase (I.limbWords.length + 1) I.n)
    (edgeBase (I.limbWords.length + 1) I.n) (Algorithm.normalize I.adj I.terminals)
  /-- Every entry of `seen` is at most the current header stamp. -/
  seen_le_stamp : ∀ v < I.n,
    y.mem (seenBase (I.limbWords.length + 1) I.n + v) ≤
      y.mem (I.limbWords.length + 1 + hdrStamp)
  /-- Memory outside the stamp/capEdges words and `[seenBase, stateEnd)` is unchanged. -/
  mem_frame : ∀ p, p < I.limbWords.length + 1 + hdrStamp ∨
    (I.limbWords.length + 1 + 16 ≤ p ∧ p < seenBase (I.limbWords.length + 1) I.n) ∨
    stateEnd (I.limbWords.length + 1) I.n I.m ≤ p → y.mem p = s.mem p

/-- Phase 6 spec: `initNormCode` populates CSR `(off, edge)` for `normalize I.adj I.terminals`,
writes `hdrCapEdges = I.m` and `hdrStamp`, and sets `rFr = stateEnd st I.n I.m`. -/
theorem initNormCode_spec {I : WeightedInstance} {w : ℕ}
    (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m))
    {s : Data 24} (hIn : InputSlices I s.mem)
    (hrSt : s.regs rSt = I.limbWords.length + 1) (hrN : s.regs rN = I.n)
    (hrPtr : s.regs rPtr = degInBase I) (hr0 : s.regs rC0 = 0) (hr1 : s.regs rC1 = 1)
    (hITP : s.mem (I.limbWords.length + 1 + hdrIsTermPtr) =
      isTermBase (I.limbWords.length + 1) I.n)
    (hOP : s.mem (I.limbWords.length + 1 + hdrOffPtr) = offBase (I.limbWords.length + 1) I.n)
    (hEP : s.mem (I.limbWords.length + 1 + hdrEdgePtr) = edgeBase (I.limbWords.length + 1) I.n)
    (hSP : s.mem (I.limbWords.length + 1 + hdrSeenPtr) = seenBase (I.limbWords.length + 1) I.n)
    (hIT : ∀ v < I.n, s.mem (isTermBase (I.limbWords.length + 1) I.n + v) =
      if v ∈ I.terminals then 1 else 0)
    (hSeen0 : ∀ v < I.n, s.mem (seenBase (I.limbWords.length + 1) I.n + v) = 0) :
    ∃ y, ExecWithin w initNormCode s y (24 * I.n + 22 * I.m + 30) ∧
      InitNormPost I s y := by
  let st := I.limbWords.length + 1
  have hadj'_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have htot := limbWords_length_eq I
  have hCapE_eq : (I.limbWords.length + 1) - (degInBase I + I.n) = I.m := by
    dsimp only [edgeInBase] at htot; omega
  have hf_se : ∀ v, v ≤ st + 17 + 9 * I.n + I.m → Fits w v :=
    fun v hv => hfit.of_le (by dsimp only [stateEnd]; exact hv)
  have hf_st15 : Fits w (st + 15) := hf_se _ (by omega)
  have hf_edgeIn : Fits w (degInBase I + I.n) := hf_se _ (by dsimp only [edgeInBase] at htot; omega)
  have hf_fr : Fits w (edgeBase st I.n + I.m) := hf_se _ (by dsimp only [edgeBase]; omega)
  have hf_offN : Fits w (offBase st I.n + I.n) := hf_se _ (by dsimp only [offBase]; omega)
  refine WP.exists_execWithin ?_; unfold initNormCode
  wram_exec [hrSt, hrN, hrPtr, hr0, hr1, hITP, hOP, hEP, hSP, hCapE_eq,
    hf_st15, hf_edgeIn, hf_fr]
  refine WP.name fun z0 hz0 => ?_
  have hIz0 : InitNormInv I s.mem z0 :=
    initNorm_init_inv hIn hSeen0 (by rw [hz0]; rfl) (by rw [hz0]; wram_simp [hrSt])
      (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp [hrN]) (by rw [hz0]; wram_simp [hrPtr])
      (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp)
      (by rw [hz0]; wram_simp [hr0]) (by rw [hz0]; wram_simp [hr1]) (by rw [hz0]; wram_simp)
      (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp) (by rw [hz0]; wram_simp)
  obtain ⟨u, huExec, hIu, hnot⟩ :=
    ExecWithin.loop_potential (w := w) (cond := Cond.lt rI rN) (body := initNormBody)
      (I := InitNormInv I s.mem)
      (Φ := fun z => 24 * (I.n - z.regs rI) + 22 * (I.m - z.regs rInIdx))
      (fun z hIz hc => initNormBody_step hfit hITP hOP hIT hIz hc) hIz0
  have hPhi0 : 24 * (I.n - z0.regs rI) + 22 * (I.m - z0.regs rInIdx) = 24 * I.n + 22 * I.m := by
    rw [hz0]; wram_simp
  have huI : u.regs rI = I.n := by
    simp only [Cond.Holds] at hnot; rw [hIu.regs_rN_eq] at hnot; have := hIu.regs_rI_le; omega
  have huOP : u.mem (I.limbWords.length + 1 + 11) = offBase (I.limbWords.length + 1) I.n :=
    (hIu.mem_frame _ (Or.inl (by dsimp only [hdrStamp]; omega))).trans hOP
  refine WP.of_execWithin (huExec.mono (by rw [hPhi0])) ?_
  wram_exec [hIu.regs_rSt_eq, hIu.regs_rFr_eq, hIu.regs_rN_eq, hIu.regs_rOutIdx_eq, huOP, hf_st15,
    hf_offN]
  refine ⟨by wram_simp [hIu.regs_rSt_eq], by wram_simp [hIu.regs_rFr_eq],
    by dsimp only [hdrStamp, hdrCapEdges, offBase]; wram_simp; exact hIu.hdr_cap_edges_eq,
    ⟨fun v hv => by
        dsimp only [hdrStamp, offBase]; wram_simp; by_cases hvn : v = I.n
        · subst hvn; wram_simp; rw [huI]
        · wram_simp; exact hIu.off v (by omega),
      fun v hv j hj => by
        dsimp only [hdrStamp, offBase, edgeBase]; wram_simp
        exact hIu.edge v (by omega) (by omega) j hj⟩,
    fun v hv => by dsimp only [hdrStamp, seenBase, offBase]; wram_simp; exact hIu.seen_le v hv,
    fun p hp => by
      dsimp only [hdrStamp, seenBase, offBase, stateEnd] at hp ⊢
      rcases hp with h1 | ⟨h2, h3⟩ | h4 <;>
        (wram_simp; exact hIu.mem_frame p (by dsimp only [hdrStamp, seenBase, stateEnd]; omega))⟩

/-- Postcondition bundle for phases 1–3 of `initStateCode` (header, alive, terminals). -/
private structure InitPreCaps (I : WeightedInstance) (y3 : Data 24) : Prop where
  inputSlices : InputSlices I y3.mem
  regs_rSt_eq : y3.regs rSt = I.limbWords.length + 1
  regs_rN_eq : y3.regs rN = I.n
  regs_rK_eq : y3.regs rK = I.terminals.length
  regs_rPtr_eq : y3.regs rPtr = capInBase I
  regs_rC0_eq : y3.regs rC0 = 0
  regs_rC1_eq : y3.regs rC1 = 1
  regs_rC2_eq : y3.regs rC2 = 2
  hdr_eq : ∀ d < 14, y3.mem (I.limbWords.length + 1 + d) =
    match d with
    | 0 => I.n | 1 => I.limbWidth | 2 => I.n | 3 => aliveBase (I.limbWords.length + 1)
    | 4 => isAliveBase (I.limbWords.length + 1) I.n | 5 => I.terminals.length
    | 6 => termBase (I.limbWords.length + 1) I.n | 7 => isTermBase (I.limbWords.length + 1) I.n
    | 8 => capPtrBase (I.limbWords.length + 1) I.n | 9 => wtPtrBase (I.limbWords.length + 1) I.n
    | 10 => partBase (I.limbWords.length + 1) I.n | 11 => offBase (I.limbWords.length + 1) I.n
    | 12 => edgeBase (I.limbWords.length + 1) I.n | _ => seenBase (I.limbWords.length + 1) I.n
  alive : Block.HoldsList (aliveBase (I.limbWords.length + 1)) (List.range I.n) y3.mem
  is_alive : ∀ v < I.n, y3.mem (isAliveBase (I.limbWords.length + 1) I.n + v) = 1
  terms : Block.HoldsList (termBase (I.limbWords.length + 1) I.n) I.terminals y3.mem
  is_term : ∀ v < I.n, y3.mem (isTermBase (I.limbWords.length + 1) I.n + v) =
    if v ∈ I.terminals then 1 else 0
  zero_above : ∀ p, isTermBase (I.limbWords.length + 1) I.n + I.n ≤ p → y3.mem p = 0

/-- Postcondition bundle for phases 1–5 of `initStateCode` (before `initNormCode`). -/
private structure InitPreNorm (I : WeightedInstance) (y5 : Data 24) : Prop where
  inputSlices : InputSlices I y5.mem
  regs_rSt_eq : y5.regs rSt = I.limbWords.length + 1
  regs_rN_eq : y5.regs rN = I.n
  regs_rPtr_eq : y5.regs rPtr = degInBase I
  regs_rC0_eq : y5.regs rC0 = 0
  regs_rC1_eq : y5.regs rC1 = 1
  hdr_eq : ∀ d < 14, y5.mem (I.limbWords.length + 1 + d) =
    match d with
    | 0 => I.n | 1 => I.limbWidth | 2 => I.n | 3 => aliveBase (I.limbWords.length + 1)
    | 4 => isAliveBase (I.limbWords.length + 1) I.n | 5 => I.terminals.length
    | 6 => termBase (I.limbWords.length + 1) I.n | 7 => isTermBase (I.limbWords.length + 1) I.n
    | 8 => capPtrBase (I.limbWords.length + 1) I.n | 9 => wtPtrBase (I.limbWords.length + 1) I.n
    | 10 => partBase (I.limbWords.length + 1) I.n | 11 => offBase (I.limbWords.length + 1) I.n
    | 12 => edgeBase (I.limbWords.length + 1) I.n | _ => seenBase (I.limbWords.length + 1) I.n
  alive : Block.HoldsList (aliveBase (I.limbWords.length + 1)) (List.range I.n) y5.mem
  is_alive : ∀ v < I.n, y5.mem (isAliveBase (I.limbWords.length + 1) I.n + v) = 1
  terms : Block.HoldsList (termBase (I.limbWords.length + 1) I.n) I.terminals y5.mem
  is_term : ∀ v < I.n, y5.mem (isTermBase (I.limbWords.length + 1) I.n + v) =
    if v ∈ I.terminals then 1 else 0
  caps : ∀ i < I.capacities.length, y5.mem (capPtrBase (I.limbWords.length + 1) I.n + i) =
    capInBase I + encodedOff I.limbWidth I.capacities i
  wts : ∀ v < I.weights.length, y5.mem (wtPtrBase (I.limbWords.length + 1) I.n + v) =
    wtInBase I + encodedOff I.limbWidth I.weights v
  zero_above : ∀ p, wtPtrBase (I.limbWords.length + 1) I.n + I.n ≤ p → y5.mem p = 0

/-- Helper: assemble `InitPreCaps` from the postconditions of phases 1–3. -/
private theorem initState_build_preCaps {I : WeightedInstance} {y1 y2 y3 : Data 24}
    (h1 : InitHdrPost I y1) (h2 : InitAlivePost (I.limbWords.length + 1) I.n y1 y2)
    (h3 : InitTermsPost I (I.limbWords.length + 1) y2 y3) :
    InitPreCaps I y3 := by
  let st := I.limbWords.length + 1
  have h2In : InputSlices I y2.mem :=
    h1.inputSlices.frame fun p hp => h2.mem_frame p (Or.inl (by dsimp only [aliveBase]; omega))
  have h2_hdr : ∀ d < 16, y2.mem (st + d) = y1.mem (st + d) := fun d hd =>
    h2.mem_frame _ (Or.inl (by dsimp only [aliveBase]; omega))
  have h2_ge : ∀ p, isAliveBase st I.n + I.n ≤ p → y2.mem p = 0 := fun p hp =>
    (h2.mem_frame p (Or.inr hp)).trans (h1.zero_above p (by dsimp only [isAliveBase] at hp; omega))
  refine ⟨h2In.frame fun p hp => h3.mem_frame p (Or.inl (by dsimp only [termBase]; omega)),
    by rw [h3.reg_frame rSt (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h2.reg_frame rSt (by decide) (by decide) (by decide) (by decide)]
       exact h1.regs_rSt_eq,
    by rw [h3.reg_frame rN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h2.reg_frame rN (by decide) (by decide) (by decide) (by decide)]
       exact h1.regs_rN_eq,
    by rw [h3.reg_frame rK (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h2.reg_frame rK (by decide) (by decide) (by decide) (by decide)]
       exact h1.regs_rK_eq,
    h3.regs_rPtr_eq,
    by rw [h3.reg_frame rC0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h2.reg_frame rC0 (by decide) (by decide) (by decide) (by decide)]
       exact h1.regs_rC0_eq,
    by rw [h3.reg_frame rC1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h2.reg_frame rC1 (by decide) (by decide) (by decide) (by decide)]
       exact h1.regs_rC1_eq,
    by rw [h3.reg_frame rC2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h2.reg_frame rC2 (by decide) (by decide) (by decide) (by decide)]
       exact h1.regs_rC2_eq,
    fun d hd => by
      rw [(h3.mem_frame _ (Or.inl (by dsimp only [termBase]; omega))).trans (h2_hdr d (by omega))]
      match d with
      | 0 => exact h1.hdr_n_eq | 1 => exact h1.hdr_limb_width_eq
      | 2 => exact h1.hdr_alive_len_eq | 3 => exact h1.hdr_alive_ptr_eq
      | 4 => exact h1.hdr_is_alive_ptr_eq | 5 => exact h1.hdr_k_eq
      | 6 => exact h1.hdr_term_ptr_eq | 7 => exact h1.hdr_is_term_ptr_eq
      | 8 => exact h1.hdr_cap_ptr_eq | 9 => exact h1.hdr_wt_ptr_eq
      | 10 => exact h1.hdr_part_ptr_eq | 11 => exact h1.hdr_off_ptr_eq
      | 12 => exact h1.hdr_edge_ptr_eq | 13 => exact h1.hdr_seen_ptr_eq | _ + 14 => omega,
    h2.holdsAlive.frame fun p _ hp2 => by
      simp only [List.length_range] at hp2
      exact h3.mem_frame p (Or.inl (by dsimp only [aliveBase, termBase] at hp2 ⊢; omega)),
    fun v hv => by
      rw [h3.mem_frame _ (Or.inl (by dsimp only [isAliveBase, termBase]; omega))]
      exact h2.is_alive_eq v hv,
    h3.holdsTerms, h3.is_term_eq,
    fun p hp => (h3.mem_frame p (Or.inr hp)).trans
      (h2_ge p (by dsimp only [isAliveBase, isTermBase] at hp ⊢; omega))⟩

/-- Phases 1–3 of `initStateCode`: initialize header, alive/isAlive, and terms/isTerm. -/
private theorem initState_phases_1_to_3 {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m)) :
    ∃ y3, ExecWithin w (initHdrCode.seq (initAliveCode.seq initTermsCode))
      (Data.init I.limbWords) y3 (16 * I.n + 75) ∧ InitPreCaps I y3 := by
  let st := I.limbWords.length + 1
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  obtain ⟨y1, h1Exec, h1⟩ := initHdrCode_spec (I := I) hfit
  obtain ⟨y2, h2Exec, h2⟩ := initAliveCode_spec hfit h1.regs_rSt_eq h1.regs_rN_eq h1.regs_rC1_eq
    h1.hdr_alive_ptr_eq h1.hdr_is_alive_ptr_eq
  have h2In : InputSlices I y2.mem :=
    h1.inputSlices.frame fun p hp => h2.mem_frame p (Or.inl (by dsimp only [aliveBase]; omega))
  have h2_hdr : ∀ d < 16, y2.mem (st + d) = y1.mem (st + d) := fun d hd =>
    h2.mem_frame _ (Or.inl (by dsimp only [aliveBase]; omega))
  have h2_ge : ∀ p, isAliveBase st I.n + I.n ≤ p → y2.mem p = 0 := fun p hp =>
    (h2.mem_frame p (Or.inr hp)).trans (h1.zero_above p (by dsimp only [isAliveBase] at hp; omega))
  obtain ⟨y3, h3Exec, h3⟩ :=
    initTermsCode_spec hvalid hfit (le_refl _) h2In
      (by rw [h2.reg_frame rSt (by decide) (by decide) (by decide) (by decide)]
          exact h1.regs_rSt_eq)
      (by rw [h2.reg_frame rK (by decide) (by decide) (by decide) (by decide)]
          exact h1.regs_rK_eq)
      (by rw [h2.reg_frame rC1 (by decide) (by decide) (by decide) (by decide)]
          exact h1.regs_rC1_eq)
      ((h2_hdr _ (by decide)).trans h1.hdr_term_ptr_eq)
      ((h2_hdr _ (by decide)).trans h1.hdr_is_term_ptr_eq)
      (fun v hv => h2_ge _ (by dsimp only [isAliveBase, isTermBase]; omega))
  exact ⟨y3, (h1Exec.seq (h2Exec.seq h3Exec)).mono (by omega), initState_build_preCaps h1 h2 h3⟩

/-- Helper: assemble `InitPreNorm` from `InitPreCaps` and the postconditions of phases 4–5. -/
private theorem initState_build_preNorm {I : WeightedInstance} {y3 y4 y5 : Data 24}
    (hvalid : I.IsValid) (h3 : InitPreCaps I y3)
    (h4 : InitCapsPost I (I.limbWords.length + 1) y3 y4)
    (h5 : InitWtsPost I (I.limbWords.length + 1) y4 y5) :
    InitPreNorm I y5 := by
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  have h4In : InputSlices I y4.mem :=
    h3.inputSlices.frame fun p hp => h4.mem_frame p (Or.inl (by dsimp only [capPtrBase]; omega))
  refine ⟨h4In.frame fun p hp => h5.mem_frame p (Or.inl (by dsimp only [wtPtrBase]; omega)),
    by rw [h5.reg_frame rSt (by decide) (by decide) (by decide) (by decide) (by decide),
        h4.reg_frame rSt (by decide) (by decide) (by decide) (by decide) (by decide)]
       exact h3.regs_rSt_eq,
    by rw [h5.reg_frame rN (by decide) (by decide) (by decide) (by decide) (by decide),
        h4.reg_frame rN (by decide) (by decide) (by decide) (by decide) (by decide)]
       exact h3.regs_rN_eq,
    h5.regs_rPtr_eq,
    by rw [h5.reg_frame rC0 (by decide) (by decide) (by decide) (by decide) (by decide),
        h4.reg_frame rC0 (by decide) (by decide) (by decide) (by decide) (by decide)]
       exact h3.regs_rC0_eq,
    by rw [h5.reg_frame rC1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h4.reg_frame rC1 (by decide) (by decide) (by decide) (by decide) (by decide)]
       exact h3.regs_rC1_eq,
    fun d hd => (h5.mem_frame _ (Or.inl (by dsimp only [wtPtrBase]; omega))).trans
      ((h4.mem_frame _ (Or.inl (by dsimp only [capPtrBase]; omega))).trans (h3.hdr_eq d hd)),
    h3.alive.frame fun p _ hp2 => by
      simp only [List.length_range] at hp2
      rw [h5.mem_frame p (Or.inl (by dsimp only [aliveBase, wtPtrBase] at hp2 ⊢; omega)),
        h4.mem_frame p (Or.inl (by dsimp only [aliveBase, capPtrBase] at hp2 ⊢; omega))],
    fun v hv => by
      rw [h5.mem_frame _ (Or.inl (by dsimp only [isAliveBase, wtPtrBase]; omega)),
        h4.mem_frame _ (Or.inl (by dsimp only [isAliveBase, capPtrBase]; omega))]
      exact h3.is_alive v hv,
    h3.terms.frame fun p _ hp2 => by
      rw [h5.mem_frame p (Or.inl (by dsimp only [termBase, wtPtrBase] at hp2 ⊢; omega)),
        h4.mem_frame p (Or.inl (by dsimp only [termBase, capPtrBase] at hp2 ⊢; omega))],
    fun v hv => by
      rw [h5.mem_frame _ (Or.inl (by dsimp only [isTermBase, wtPtrBase]; omega)),
        h4.mem_frame _ (Or.inl (by dsimp only [isTermBase, capPtrBase]; omega))]
      exact h3.is_term v hv,
    fun i hi => by
      have : i < I.n := by have := hvalid.data.capacities_length; omega
      rw [h5.mem_frame _ (Or.inl (by dsimp only [capPtrBase, wtPtrBase]; omega))]
      exact h4.cap_ptrs_eq i hi,
    h5.wt_ptrs_eq,
    fun p hp => by
      rw [h5.mem_frame p (Or.inr hp),
        h4.mem_frame p (Or.inr (by dsimp only [capPtrBase, wtPtrBase] at hp ⊢; omega))]
      exact h3.zero_above p (by dsimp only [isTermBase, wtPtrBase] at hp ⊢; omega)⟩

/-- Phases 4–5 of `initStateCode`: scan capacity pointers (`initCapsCode`) and weight pointers
(`initWtsCode`). -/
private theorem initState_phases_4_to_5 {I : WeightedInstance} {w : ℕ} {y3 : Data 24}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m))
    (h3 : InitPreCaps I y3) :
    ∃ y5, ExecWithin w (initCapsCode.seq initWtsCode) y3 y5 (18 * I.n + 15) ∧
      InitPreNorm I y5 := by
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  obtain ⟨y4, h4Exec, h4⟩ :=
    initCapsCode_spec hvalid hfit (le_refl _) h3.inputSlices h3.regs_rSt_eq h3.regs_rK_eq
      h3.regs_rPtr_eq h3.regs_rC1_eq h3.regs_rC2_eq (h3.hdr_eq 8 (by decide))
  have h4In : InputSlices I y4.mem :=
    h3.inputSlices.frame fun p hp => h4.mem_frame p (Or.inl (by dsimp only [capPtrBase]; omega))
  obtain ⟨y5, h5Exec, h5⟩ :=
    initWtsCode_spec hvalid hfit (le_refl _) h4In
      (by rw [h4.reg_frame rSt (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact h3.regs_rSt_eq)
      (by rw [h4.reg_frame rN (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact h3.regs_rN_eq)
      h4.regs_rPtr_eq
      (by rw [h4.reg_frame rC1 (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact h3.regs_rC1_eq)
      (by rw [h4.reg_frame rC2 (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact h3.regs_rC2_eq)
      ((h4.mem_frame _ (Or.inl (by dsimp only [hdrWtPtr, capPtrBase]; omega))).trans
        (h3.hdr_eq 9 (by decide)))
  exact ⟨y5, (h4Exec.seq h5Exec).mono (by omega), initState_build_preNorm hvalid h3 h4 h5⟩

/-- Helper: build `HoldsHeader` for `Algorithm.initialWState I` from `InitPreNorm` and `h6Pres`. -/
private theorem initState_holdsHeader {I : WeightedInstance} {y5 y6 : Data 24}
    (h5 : InitPreNorm I y5)
    (h6CapE : y6.mem (I.limbWords.length + 1 + hdrCapEdges) = I.m)
    (h6_hdr : ∀ d < 14, y6.mem (I.limbWords.length + 1 + d) = y5.mem (I.limbWords.length + 1 + d)) :
    HoldsHeader y6.mem (I.limbWords.length + 1) I.limbWidth I.m (Algorithm.initialWState I) := by
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  have h : ∀ d < 14, y6.mem (I.limbWords.length + 1 + d) = _ :=
    fun d hd => (h6_hdr d hd).trans (h5.hdr_eq d hd)
  refine ⟨by simp only [Algorithm.initialWState, hnorm_len]; exact h 0 (by decide),
    h 1 (by decide),
    by simp only [Algorithm.initialWState, List.length_range]; exact h 2 (by decide),
    h 3 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 4 (by decide),
    h 5 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 6 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 7 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 8 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 9 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 10 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 11 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 12 (by decide),
    by simp only [Algorithm.initialWState, hnorm_len]; exact h 13 (by decide),
    h6CapE⟩

/-- Helper: verify the capacity and weight pointer invariants for `Algorithm.initialWState I`. -/
private theorem initState_holdsState_caps_wts {I : WeightedInstance} {y5 y6 : Data 24}
    (hvalid : I.IsValid) (h5 : InitPreNorm I y5)
    (h6In : InputSlices I y6.mem)
    (h6_mid : ∀ p, I.limbWords.length + 1 + 16 ≤ p →
      p < seenBase (I.limbWords.length + 1) I.n → y6.mem p = y5.mem p) :
    let st := I.limbWords.length + 1
    let S := Algorithm.initialWState I
    (∀ i (hi : i < S.capacities.length),
      let a := y6.mem (capPtrBase st S.adj.length + i)
      HoldsNum y6.mem a I.limbWidth S.capacities[i] ∧
        NumOutsideState a (encodeNum I.limbWidth S.capacities[i]).length st
          (stateEnd st S.adj.length I.m) (stateEnd st I.n I.m)) ∧
    (∀ v (hv : v < S.weights.length),
      let a := y6.mem (wtPtrBase st S.adj.length + v)
      HoldsNum y6.mem a I.limbWidth S.weights[v] ∧
        NumOutsideState a (encodeNum I.limbWidth S.weights[v]).length st
          (stateEnd st S.adj.length I.m) (stateEnd st I.n I.m)) := by
  have htot := limbWords_length_eq I
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  refine ⟨fun i hi => ?_, fun v hv => ?_⟩
  · simp only [Algorithm.initialWState, hnorm_len] at hi ⊢
    have hi_n : i < I.n := by have := hvalid.data.capacities_length; omega
    rw [h6_mid _ (by dsimp only [capPtrBase]; omega) (by dsimp only [capPtrBase, seenBase]; omega),
      h5.caps i hi]
    have hstep := encodedOff_succ (ℓ := I.limbWidth) hi
    have hle := encodedOff_le_sum I.limbWidth I.capacities (i + 1)
    exact ⟨holdsNum_of_flatMap h6In.caps hi,
      Or.inl (by dsimp only [edgeInBase, degInBase, wtInBase] at htot; omega)⟩
  · simp only [Algorithm.initialWState, hnorm_len] at hv ⊢
    have hv_n : v < I.n := by
      dsimp only [WeightedInstance.n]; rw [← hvalid.weights_length]; exact hv
    rw [h6_mid _ (by dsimp only [wtPtrBase]; omega) (by dsimp only [wtPtrBase, seenBase]; omega),
      h5.wts v hv]
    have hstep := encodedOff_succ (ℓ := I.limbWidth) hv
    have hle := encodedOff_le_sum I.limbWidth I.weights (v + 1)
    exact ⟨holdsNum_of_flatMap h6In.wts hv,
      Or.inl (by dsimp only [edgeInBase, degInBase] at htot; omega)⟩

/-- Helper: assemble `HoldsState` for `Algorithm.initialWState I` from `InitPreNorm` and the
postcondition of `initNormCode`. -/
private theorem initState_holdsState {I : WeightedInstance} {y5 y6 : Data 24}
    (hvalid : I.IsValid) (h5 : InitPreNorm I y5)
    (h6CapE : y6.mem (I.limbWords.length + 1 + hdrCapEdges) = I.m)
    (h6CSR : HoldsCSR y6.mem (offBase (I.limbWords.length + 1) I.n)
      (edgeBase (I.limbWords.length + 1) I.n) (Algorithm.normalize I.adj I.terminals))
    (h6Seen : ∀ v < I.n, y6.mem (seenBase (I.limbWords.length + 1) I.n + v) ≤
      y6.mem (I.limbWords.length + 1 + hdrStamp))
    (h6Pres : ∀ p, p < I.limbWords.length + 1 + hdrStamp ∨
      (I.limbWords.length + 1 + 16 ≤ p ∧ p < seenBase (I.limbWords.length + 1) I.n) ∨
      stateEnd (I.limbWords.length + 1) I.n I.m ≤ p → y6.mem p = y5.mem p) :
    HoldsState y6.mem (I.limbWords.length + 1) I.limbWidth I.m
      (stateEnd (I.limbWords.length + 1) I.n I.m) (Algorithm.initialWState I) := by
  let st := I.limbWords.length + 1
  have hk_le : I.terminals.length ≤ I.n :=
    length_le_of_nodup_lt hvalid.data.terminals_nodup hvalid.data.terminals_lt
  have h6In : InputSlices I y6.mem := h5.inputSlices.frame fun p hp =>
    h6Pres p (Or.inl (by dsimp only [hdrStamp]; omega))
  have h6_hdr : ∀ d < 14, y6.mem (st + d) = y5.mem (st + d) := fun d hd =>
    h6Pres _ (Or.inl (by dsimp only [hdrStamp]; omega))
  have h6_mid : ∀ p, st + 16 ≤ p → p < seenBase st I.n → y6.mem p = y5.mem p :=
    fun p h1 h2 => h6Pres p (Or.inr (Or.inl ⟨h1, h2⟩))
  have hnorm_len : (Algorithm.normalize I.adj I.terminals).length = I.n := by
    unfold Algorithm.normalize; exact List.length_mapIdx
  obtain ⟨hcaps, hwts⟩ := initState_holdsState_caps_wts hvalid h5 h6In h6_mid
  refine ⟨by unfold WeightedInstance.limbWidth; omega, numEdges_normalize_le I,
    by simp only [Algorithm.initialWState, hnorm_len]; exact le_refl _,
    initState_holdsHeader h5 h6CapE h6_hdr,
    h5.alive.frame fun p hp1 hp2 => by
      simp only [List.length_range] at hp2
      exact h6_mid p (by dsimp only [aliveBase] at hp1; omega)
        (by dsimp only [aliveBase, seenBase] at hp2 ⊢; omega),
    fun v hv => by
      simp only [Algorithm.initialWState, hnorm_len] at hv ⊢
      rw [h6_mid _ (by dsimp only [isAliveBase]; omega)
          (by dsimp only [isAliveBase, seenBase]; omega),
        h5.is_alive v hv]; simp only [List.mem_range, hv, ↓reduceIte],
    by simp only [Algorithm.initialWState, hnorm_len]
       exact h5.terms.frame fun p hp1 hp2 => h6_mid p (by dsimp only [termBase] at hp1; omega)
         (by dsimp only [termBase, seenBase] at hp2 ⊢; omega),
    fun v hv => by
      simp only [Algorithm.initialWState, hnorm_len] at hv ⊢
      rw [h6_mid _ (by dsimp only [isTermBase]; omega)
        (by dsimp only [isTermBase, seenBase]; omega)]
      exact h5.is_term v hv,
    hcaps, hwts,
    by simp only [Algorithm.initialWState, hnorm_len]; intro ⟨v, hv⟩; dsimp only [Block.read]
       have hv_n : v < I.n := by simp only [List.length_replicate] at hv; exact hv
       rw [h6_mid _ (by dsimp only [partBase]; omega) (by dsimp only [partBase, seenBase]; omega),
         h5.zero_above _ (by dsimp only [wtPtrBase, partBase]; omega)]
       exact (List.getElem_replicate (n := I.n) (a := 0) (i := v) (h := by
         simp only [List.length_replicate]; exact hv_n)).symm,
    by simpa only [Algorithm.initialWState, hnorm_len] using h6CSR,
    by simpa only [Algorithm.initialWState, hnorm_len] using h6Seen,
    fun p hp => (h6Pres p (Or.inr (Or.inr hp))).trans
      (h5.zero_above p (by dsimp only [wtPtrBase, stateEnd] at hp ⊢; omega))⟩

/-- Postcondition of `initStateCode`: records the state base address `rSt`, frontier `rFr`, and
`HoldsState` for `Algorithm.initialWState I`. -/
structure InitStatePost (I : WeightedInstance) (y : Data 24) : Prop where
  /-- Register `rSt` equals `I.limbWords.length + 1`. -/
  regs_rSt_eq : y.regs rSt = I.limbWords.length + 1
  /-- Register `rFr` equals `stateEnd (I.limbWords.length + 1) I.n I.m`. -/
  regs_rFr_eq : y.regs rFr = stateEnd (I.limbWords.length + 1) I.n I.m
  /-- Memory holds `Algorithm.initialWState I` at `I.limbWords.length + 1`. -/
  holdsState : HoldsState y.mem (I.limbWords.length + 1) I.limbWidth I.m
    (stateEnd (I.limbWords.length + 1) I.n I.m) (Algorithm.initialWState I)

/-- End-to-end specification of `initStateCode`: from `Data.init I.limbWords` on any valid
`WeightedInstance` `I` whose state block fits in `w`-bit words, builds `HoldsState` for
`Algorithm.initialWState I` in `58 * I.n + 22 * I.m + 120` instructions. -/
theorem initStateCode_spec {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hfit : Fits w (stateEnd (I.limbWords.length + 1) I.n I.m)) :
    ∃ y, ExecWithin w initStateCode (Data.init I.limbWords) y (58 * I.n + 22 * I.m + 120) ∧
      InitStatePost I y := by
  obtain ⟨y3, h13Exec, h3⟩ := initState_phases_1_to_3 hvalid hfit
  obtain ⟨y5, h45Exec, h5⟩ := initState_phases_4_to_5 hvalid hfit h3
  obtain ⟨y6, h6Exec, ⟨h6St, h6Fr, h6CapE, h6CSR, h6Seen, h6Pres⟩⟩ :=
    initNormCode_spec hfit h5.inputSlices h5.regs_rSt_eq h5.regs_rN_eq h5.regs_rPtr_eq
      h5.regs_rC0_eq h5.regs_rC1_eq
      (h5.hdr_eq 7 (by decide)) (h5.hdr_eq 11 (by decide))
      (h5.hdr_eq 12 (by decide)) (h5.hdr_eq 13 (by decide))
      h5.is_term (fun v hv => h5.zero_above _ (by dsimp only [wtPtrBase, seenBase]; omega))
  have hall : ExecWithin w initStateCode (Data.init I.limbWords) y6
      (58 * I.n + 22 * I.m + 120) := by
    obtain ⟨t13, ht13, h13⟩ := h13Exec
    obtain ⟨t45, ht45, h45⟩ := h45Exec
    cases h13 with | seq h1 h23 => cases h23 with | seq h2 h3e => cases h45 with
      | seq h4 h5e =>
        exact (h1.within.seq (h2.within.seq (h3e.within.seq (h4.within.seq
          (h5e.within.seq h6Exec))))).mono (by omega)
  exact ⟨y6, hall, ⟨h6St, h6Fr, initState_holdsState hvalid h5 h6CapE h6CSR h6Seen h6Pres⟩⟩

end Papers.arxiv_2608_30945.RAM.Weighted

end
