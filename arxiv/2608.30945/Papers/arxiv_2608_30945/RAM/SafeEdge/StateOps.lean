/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.Defs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Papers.arxiv_2608_30945.Flow.EssentialSpec

/-!
# Secondary-edge selection and safe-edge scanning on the word RAM

This file implements two flow-free subroutines for Algorithm 4, lines 15–21:

* `SecondaryEdges`: from a held state `HoldsState` and a held matching `HoldsPairs mBase M`,
  computes `Algorithm.secondaryEdges S.adj M`, writing the resulting pairs at the frontier
  (`rOk = 1`) or reporting failure (`rOk = 0`) in
  `O(|M| + ∑_{(p, t) ∈ M} deg(p) + 1)` instructions (`O(|M| + m + 1)` when the pre-terminals
  in `M` are distinct).
* `FindSafeEdge`: read-only two-level scan over `essG`, `essDel`, and `alphaPos` that finds
  the first secondary edge `e_i` not critical for any `(v, t)` with `α(v, t) > 0`, matching
  the `E.find?` step in `Algorithm.GLWState.removeSafeEdgeWith` in `O(|E| · nt · k + |E| + 1)`
  instructions.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## `SecondaryEdges`: Algorithm 4, line 15 (`Algorithm.secondaryEdges`) -/

namespace SecondaryEdges

/-- Input: header address `st` of `HoldsState` (preserved). -/
abbrev rSt : Fin 22 := 0
/-- Input: base address `mBase` of `HoldsPairs` for `M` (preserved). -/
abbrev rMBase : Fin 22 := 1
/-- Input: `M.length` (preserved). -/
abbrev rMLen : Fin 22 := 2
/-- Input/output frontier address `fr`. -/
abbrev rFr : Fin 22 := 3
/-- Output: `1` if `secondaryEdges` succeeds (`some E`), `0` if `none`. -/
abbrev rOk : Fin 22 := 4
/-- Output: base address `eBase = f₀` of `HoldsPairs` for `E` when `rOk = 1`. -/
abbrev rEBase : Fin 22 := 5
/-- Vertex count `n = S.adj.length`. -/
abbrev rN : Fin 22 := 6
/-- CSR `off` base pointer. -/
abbrev rOffPtr : Fin 22 := 7
/-- CSR `edge` base pointer. -/
abbrev rEdgePtr : Fin 22 := 8
/-- Outer loop counter `i`. -/
abbrev rI : Fin 22 := 9
/-- Pointer `mBase + 2 * i` into `M`. -/
abbrev rMPtr : Fin 22 := 10
/-- Pointer `eBase + 2 * i` into `E`. -/
abbrev rEPtr : Fin 22 := 11
/-- Constant `0`. -/
abbrev rZero : Fin 22 := 12
/-- Constant `1`. -/
abbrev rOne : Fin 22 := 13
/-- Constant `2`. -/
abbrev rTwo : Fin 22 := 14
/-- Current pre-terminal `p`. -/
abbrev rP : Fin 22 := 15
/-- Current matched terminal `t`. -/
abbrev rT : Fin 22 := 16
/-- Inner CSR edge index `q`. -/
abbrev rQ : Fin 22 := 17
/-- Inner CSR upper bound `hi`. -/
abbrev rHi : Fin 22 := 18
/-- Whether a secondary neighbour `w ≠ t` has been found (`0` or `1`). -/
abbrev rFound : Fin 22 := 19
/-- Chosen secondary neighbour `w`. -/
abbrev rChosen : Fin 22 := 20
/-- Scratch address / loaded neighbour register. -/
abbrev rAddr : Fin 22 := 21

/-- Inner loop body: record the first out-neighbour `w ≠ t` of `p`. -/
@[expose] def innerBody : Code .standard 22 := ram[
  if rFound = rZero then [
    rAddr ← rEdgePtr + rQ;
    rAddr ← *rAddr;
    if rAddr = rT then [
      rFound ← rFound
    ] else [
      rFound ← rOne;
      rChosen ← rAddr
    ]
  ] else [
    rFound ← rFound
  ];
  rQ ← rQ + rOne ]

/-- Outer loop body: for `M[i] = (p, t)`, find the first `w ∈ adj.getD p []` with `w ≠ t` and
write `(p, w)` to `ePtr`, or set `rOk ← 0` if none exists. -/
@[expose] def outerBody : Code .standard 22 := ram[
  if rOk = rOne then [
    rP ← *rMPtr;
    rAddr ← rMPtr + rOne;
    rT ← *rAddr;
    if rP < rN then [
      rAddr ← rOffPtr + rP;
      rQ ← *rAddr;
      rAddr ← rAddr + rOne;
      rHi ← *rAddr;
      rFound ← #0;
      rChosen ← #0;
      while rQ < rHi do [ ⟪innerBody⟫ ];
      if rFound = rOne then [
        *rEPtr ← rP;
        rAddr ← rEPtr + rOne;
        *rAddr ← rChosen
      ] else [
        rOk ← #0
      ]
    ] else [
      rOk ← #0
    ]
  ] else [
    rOk ← rOk
  ];
  rMPtr ← rMPtr + rTwo;
  rEPtr ← rEPtr + rTwo;
  rI ← rI + rOne ]

/-- Full routine `SecondaryEdgesCode.program`. -/
@[expose] def program : Code .standard 22 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rN ← *rSt;
  rAddr ← #11;
  rAddr ← rSt + rAddr;
  rOffPtr ← *rAddr;
  rAddr ← #12;
  rAddr ← rSt + rAddr;
  rEdgePtr ← *rAddr;
  rEBase ← rFr;
  rOk ← #1;
  rI ← #0;
  rMPtr ← rMBase;
  rEPtr ← rEBase;
  while rI < rMLen do [ ⟪outerBody⟫ ];
  rFr ← rEPtr ]

/-- `SecondaryEdgesCode.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Exact instruction bound for `SecondaryEdgesCode.program`. -/
@[expose] def timeBound (adj : List (List ℕ)) (M : List (ℕ × ℕ)) : ℕ :=
  16 * (M.map fun pt => (adj.getD pt.1 []).length).sum + 32 * M.length + 20

/-- When the first components of `M` are pairwise distinct, the sum of out-degrees of the vertices
in `M` is at most `Algorithm.numEdges adj`. -/
theorem sum_deg_le_numEdges {adj : List (List ℕ)} {M : List (ℕ × ℕ)}
    (hnd : (M.map Prod.fst).Nodup) :
    (M.map fun pt => (adj.getD pt.1 []).length).sum ≤ Algorithm.numEdges adj := by
  have h1 : (M.map fun pt => (adj.getD pt.1 []).length).sum =
      ((M.map Prod.fst).map fun u => (adj.getD u []).length).sum := by
    rw [List.map_map]; rfl
  rw [h1]
  have hsub : ∀ xs : List ℕ, xs.Nodup →
      (xs.map fun u => (adj.getD u []).length).sum ≤ Algorithm.numEdges adj := by
    intro xs hxs
    have hfilt : (xs.map fun u => (adj.getD u []).length).sum =
        ((xs.filter (· < adj.length)).map fun u => (adj.getD u []).length).sum := by
      clear hxs
      induction xs with
      | nil => simp only [List.filter_nil, List.map_nil, List.sum_nil]
      | cons u rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hu : u < adj.length
        · simp only [decide_eq_true hu, ↓reduceIte, List.map_cons, List.sum_cons, ih]
        · have hget : adj.getD u [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte, hget, List.length_nil,
            Nat.zero_add, ih]
    rw [hfilt]
    have hnd' : (xs.filter (· < adj.length)).Nodup := hxs.filter _
    have hfin : (xs.filter (· < adj.length)).toFinset ⊆ (List.range adj.length).toFinset := by
      intro u hu
      rw [List.mem_toFinset, List.mem_range]
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hu)).right
    have hsum1 : ((xs.filter (· < adj.length)).map fun u => (adj.getD u []).length).sum =
        ∑ u ∈ (xs.filter (· < adj.length)).toFinset, (adj.getD u []).length := by
      rw [← List.sum_toFinset _ hnd']
    have hsum2 : ∑ u ∈ (List.range adj.length).toFinset, (adj.getD u []).length =
        Algorithm.numEdges adj := by
      rw [List.sum_toFinset _ List.nodup_range]
      unfold Algorithm.numEdges
      congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hsum1, ← hsum2]
    exact Finset.sum_le_sum_of_subset hfin
  exact hsub (M.map Prod.fst) hnd

/-- Postcondition of `SecondaryEdgesCode.program`. -/
structure Spec (x y : Data 22) (S : Algorithm.GLWState) (M : List (ℕ × ℕ)) : Prop where
  /-- `rSt` is preserved. -/
  st_eq : y.regs rSt = x.regs rSt
  /-- `rMBase` is preserved. -/
  mBase_eq : y.regs rMBase = x.regs rMBase
  /-- `rMLen` is preserved. -/
  mLen_eq : y.regs rMLen = M.length
  /-- `rEBase` equals the initial frontier `f₀`. -/
  eBase_eq : y.regs rEBase = x.regs rFr
  /-- Frontier advances by `2 * M.length`. -/
  fr_eq : y.regs rFr = x.regs rFr + 2 * M.length
  /-- Memory outside `[f₀, f₀ + 2 * M.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs rFr) (y.regs rFr)
  /-- Memory at or above the new frontier is zero. -/
  zero : ZeroAbove y.mem (y.regs rFr)
  /-- Exact refinement of `Algorithm.secondaryEdges S.adj M`. -/
  result : (Algorithm.secondaryEdges S.adj M = none ∧ y.regs rOk = 0) ∨
    (∃ E, Algorithm.secondaryEdges S.adj M = some E ∧ y.regs rOk = 1 ∧
      E.length = M.length ∧ HoldsPairs y.mem (y.regs rEBase) E)

/-- Inner-loop invariant for scanning CSR neighbours of `p` to find an outgoing edge other than
`(p, t)`. -/
private structure InnerInv (st p t : ℕ) (S : Algorithm.GLWState) (m₀ : ℕ → ℕ)
    (k : ℕ) (s : Data 22) : Prop where
  mem_eq : s.mem = m₀
  edgePtr_eq : s.regs rEdgePtr = edgeBase st S.adj.length
  t_eq : s.regs rT = t
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  q_eq : s.regs rQ = csrOffset S.adj p + k
  hi_eq : s.regs rHi = csrOffset S.adj p + (S.adj.getD p []).length
  found_spec :
    (((S.adj.getD p []).take k).find? (· ≠ t) = none ∧ s.regs rFound = 0) ∨
    (∃ w, ((S.adj.getD p []).take k).find? (· ≠ t) = some w ∧
      s.regs rFound = 1 ∧ s.regs rChosen = w)

/-- Helper: executes `innerBody` when no secondary neighbour has been found yet (`rFound = 0`). -/
private theorem inner_step_unfound {w st capE p t : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hCapE : Algorithm.numEdges S.adj ≤ capE) (hp : p < S.adj.length)
    (hfit_se : Fits w (stateEnd st S.adj.length capE))
    {s : Data 22} {k : ℕ} (hs : InnerInv st p t S m₀ k s) (hk : k < (S.adj.getD p []).length)
    (hnone : ((S.adj.getD p []).take k).find? (· ≠ t) = none) (hf0 : s.regs rFound = 0) :
    ∃ z, ExecWithin w innerBody s z 14 ∧ InnerInv st p t S m₀ (k + 1) z ∧
      ∀ r : Fin 22, r ≠ rFound → r ≠ rChosen → r ≠ rAddr → r ≠ rQ → z.regs r = s.regs r := by
  have hrow : S.adj.getD p [] = S.adj[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hk' : k < S.adj[p].length := hrow ▸ hk
  set wv := S.adj[p][k]'hk' with hwv_def
  have hcsr_lt : csrOffset S.adj p + k < Algorithm.numEdges S.adj := by
    have h1 := csrOffset_succ hp
    have h2 := csrOffset_le_numEdges (adj := S.adj) (u := p + 1) (by omega)
    omega
  have hread_w : s.mem (edgeBase st S.adj.length + (csrOffset S.adj p + k)) = wv := by
    rw [hs.mem_eq, show edgeBase st S.adj.length + (csrOffset S.adj p + k) =
      edgeBase st S.adj.length + csrOffset S.adj p + k by omega]
    exact hCSR.edge p hp k (hrow ▸ hk)
  have htake : (S.adj.getD p []).take (k + 1) = (S.adj.getD p []).take k ++ [wv] := by
    rw [List.take_succ_eq_append_getElem hk]; simp only [hrow, hwv_def]
  refine WP.exists_execWithin ?_; unfold innerBody
  wram_exec [hf0, hs.zero_eq, hs.edgePtr_eq, hs.q_eq, hs.t_eq, hs.one_eq, hread_w,
    hfit_se.of_le (u := edgeBase st S.adj.length + (csrOffset S.adj p + k))
      (by unfold edgeBase stateEnd at *; omega),
    hfit_se.of_le (u := csrOffset S.adj p + k + 1) (by unfold stateEnd at *; omega)]
  · have heq : wv = t := ‹_›
    refine ⟨⟨by wram_simp [hs.mem_eq], by wram_simp [hs.edgePtr_eq], by wram_simp [hs.t_eq],
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp; omega,
      by wram_simp [hs.hi_eq], Or.inl ⟨?_, by wram_simp⟩⟩,
      fun r h1 _ h3 h4 => by simp only [Data.set, Function.update_of_ne h4,
        Function.update_of_ne h1, Function.update_of_ne h3]⟩
    rw [htake, List.find?_append, hnone, Option.none_or, List.find?_cons]
    simp only [heq, ne_eq, not_true_eq_false, decide_false, List.find?_nil]
  · have hne : wv ≠ t := ‹_›
    refine ⟨⟨by wram_simp [hs.mem_eq], by wram_simp [hs.edgePtr_eq], by wram_simp [hs.t_eq],
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp; omega,
      by wram_simp [hs.hi_eq], Or.inr ⟨wv, ?_, by wram_simp, by wram_simp⟩⟩,
      fun r h1 h2 h3 h4 => by simp only [Data.set, Function.update_of_ne h4,
        Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h3]⟩
    rw [htake, List.find?_append, hnone, Option.none_or, List.find?_cons]
    simp only [decide_eq_true hne]

/-- One iteration of the secondary-edge inner scan checks whether edge `q` has target `≠ t`. -/
private theorem inner_step {w st capE p t : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hCapE : Algorithm.numEdges S.adj ≤ capE)
    (hp : p < S.adj.length)
    (hfit_se : Fits w (stateEnd st S.adj.length capE))
    {s : Data 22} {k : ℕ}
    (hs : InnerInv st p t S m₀ k s) (hk : k < (S.adj.getD p []).length) :
    ∃ z, ExecWithin w innerBody s z 14 ∧ InnerInv st p t S m₀ (k + 1) z ∧
      ∀ r : Fin 22, r ≠ rFound → r ≠ rChosen → r ≠ rAddr → r ≠ rQ → z.regs r = s.regs r := by
  rcases hs.found_spec with ⟨hnone, hf0⟩ | ⟨w₀, hsome, hf1, hch⟩
  · exact inner_step_unfound hCSR hCapE hp hfit_se hs hk hnone hf0
  · have hrow : S.adj.getD p [] = S.adj[p] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    have hk' : k < S.adj[p].length := hrow ▸ hk
    have hcsr_lt : csrOffset S.adj p + k < Algorithm.numEdges S.adj := by
      have h1 := csrOffset_succ hp
      have h2 := csrOffset_le_numEdges (adj := S.adj) (u := p + 1) (by omega)
      omega
    have htake : (S.adj.getD p []).take (k + 1) =
        (S.adj.getD p []).take k ++ [(S.adj.getD p [])[k]] := List.take_succ_eq_append_getElem hk
    refine WP.exists_execWithin ?_; unfold innerBody
    wram_exec [hf1, hs.zero_eq, hs.q_eq, hs.one_eq,
      hfit_se.of_le (u := csrOffset S.adj p + k + 1) (by unfold stateEnd at *; omega)]
    refine ⟨⟨by wram_simp [hs.mem_eq], by wram_simp [hs.edgePtr_eq], by wram_simp [hs.t_eq],
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp; omega,
      by wram_simp [hs.hi_eq], Or.inr ⟨w₀, ?_, by wram_simp, by wram_simp [hch]⟩⟩,
      fun r h1 _ _ h4 => by simp only [Data.set, Function.update_of_ne h4,
        Function.update_of_ne h1]⟩
    rw [htake, List.find?_append, hsome, Option.some_or]

/-- Inner-loop specification: finds the first outgoing neighbour of `p` other than `t`, if any. -/
private theorem innerLoop_exec {w st capE p t : ℕ} {S : Algorithm.GLWState} {m₀ : ℕ → ℕ}
    (hCSR : HoldsCSR m₀ (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj)
    (hCapE : Algorithm.numEdges S.adj ≤ capE)
    (hp : p < S.adj.length)
    (hfit_se : Fits w (stateEnd st S.adj.length capE))
    {s : Data 22} (hs : InnerInv st p t S m₀ 0 s) :
    ∃ z, ExecWithin w (.loop (.lt rQ rHi) innerBody) s z (16 * (S.adj.getD p []).length + 2) ∧
      InnerInv st p t S m₀ (S.adj.getD p []).length z ∧
      ∀ r : Fin 22, r ≠ rFound → r ≠ rChosen → r ≠ rAddr → r ≠ rQ → z.regs r = s.regs r := by
  let I (u : Data 22) : Prop :=
    ∃ k ≤ (S.adj.getD p []).length, InnerInv st p t S m₀ k u ∧
      ∀ r : Fin 22, r ≠ rFound → r ≠ rChosen → r ≠ rAddr → r ≠ rQ → u.regs r = s.regs r
  have hstep : ∀ u, I u → (Cond.lt rQ rHi).Holds u →
      ∃ z, ExecWithin w innerBody u z 14 ∧ I z ∧
        (S.adj.getD p []).length - (z.regs rQ - csrOffset S.adj p) <
          (S.adj.getD p []).length - (u.regs rQ - csrOffset S.adj p) := by
    intro u ⟨k, hkle, hinv, hreg⟩ hc
    have hklt : k < (S.adj.getD p []).length := by
      have hlt : u.regs rQ < u.regs rHi := Cond.holds_lt.mp hc
      rw [hinv.q_eq, hinv.hi_eq] at hlt; omega
    obtain ⟨z, hz, hinv', hreg'⟩ := inner_step hCSR hCapE hp hfit_se hinv hklt
    exact ⟨z, hz, ⟨k + 1, by omega, hinv',
      fun r h1 h2 h3 h4 => (hreg' r h1 h2 h3 h4).trans (hreg r h1 h2 h3 h4)⟩,
      by rw [hinv.q_eq, hinv'.q_eq]; omega⟩
  obtain ⟨z, hz, ⟨k, hkle, hinv, hreg⟩, hstop⟩ :=
    ExecWithin.loop_invariant (T := 14) I
      (fun u => (S.adj.getD p []).length - (u.regs rQ - csrOffset S.adj p))
      hstep ⟨0, Nat.zero_le _, hs, fun _ _ _ _ _ => rfl⟩
  have hkeq : k = (S.adj.getD p []).length := by
    have hge : ¬ z.regs rQ < z.regs rHi := fun h => hstop (Cond.holds_lt.mpr h)
    rw [hinv.q_eq, hinv.hi_eq] at hge; omega
  subst hkeq
  refine ⟨z, hz.mono ?_, hinv, hreg⟩
  rw [hs.q_eq]; omega

/-- Outer-loop invariant for collecting `secondaryEdges S.adj M` across matched pairs `0..i`. -/
private structure OuterInv (st mBase f₀ : ℕ) (S : Algorithm.GLWState) (M : List (ℕ × ℕ))
    (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 22) : Prop where
  st_eq : s.regs rSt = st
  mBase_eq : s.regs rMBase = mBase
  mLen_eq : s.regs rMLen = M.length
  eBase_eq : s.regs rEBase = f₀
  n_eq : s.regs rN = S.adj.length
  offPtr_eq : s.regs rOffPtr = offBase st S.adj.length
  edgePtr_eq : s.regs rEdgePtr = edgeBase st S.adj.length
  i_eq : s.regs rI = i
  mPtr_eq : s.regs rMPtr = mBase + 2 * i
  ePtr_eq : s.regs rEPtr = f₀ + 2 * i
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  two_eq : s.regs rTwo = 2
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 2 * i)
  res : (Algorithm.secondaryEdges S.adj (M.take i) = none ∧ s.regs rOk = 0) ∨
    (∃ E, Algorithm.secondaryEdges S.adj (M.take i) = some E ∧ s.regs rOk = 1 ∧
      E.length = i ∧ HoldsPairs s.mem f₀ E)

/-- Extending the prefix of `M` by `(p, t)` appends its secondary edge (if one exists) to
`secondaryEdges`. -/
private theorem secondaryEdges_take_succ {adj : List (List ℕ)} {M : List (ℕ × ℕ)} {i : ℕ}
    (hi : i < M.length) :
    Algorithm.secondaryEdges adj (M.take (i + 1)) =
      (Algorithm.secondaryEdges adj (M.take i)).bind fun E =>
        ((adj.getD M[i].1 []).find? (· ≠ M[i].2)).map fun w => E ++ [(M[i].1, w)] := by
  unfold Algorithm.secondaryEdges
  rw [List.take_succ_eq_append_getElem hi, List.mapM_append]
  cases h1 : (M.take i).mapM (fun pt => ((adj.getD pt.1 []).find? (· ≠ pt.2)).map (pt.1, ·)) with
  | none => rfl
  | some E =>
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    cases h2 : (adj.getD M[i].1 []).find? (· ≠ M[i].2) with
    | none => rfl
    | some w => rfl

/-- Helper: extends `HoldsPairs` at `f₀` from `E` (of length `i`) to `E ++ [(p, w₀)]` after writing
`p` at `f₀ + 2 * i` and `w₀` at `f₀ + 2 * i + 1`. -/
private theorem holdsPairs_append_pair {f₀ i p w₀ : ℕ} {E : List (ℕ × ℕ)} {mem₀ mem : ℕ → ℕ}
    (hElen : E.length = i) (hEholds : HoldsPairs mem₀ f₀ E) (hmem : mem = mem₀) :
    HoldsPairs (Function.update (Function.update mem (f₀ + 2 * i) p) (f₀ + 2 * i + 1) w₀)
      f₀ (E ++ [(p, w₀)]) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_singleton, hElen] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_of_ne (by omega : f₀ + 2 * j ≠ f₀ + 2 * j + 1),
        Function.update_self, List.getElem_append_right (by omega)]
      simp only [hElen, Nat.sub_self, List.getElem_cons_zero]
    · rw [Function.update_of_ne (by omega : f₀ + 2 * j ≠ f₀ + 2 * i + 1),
        Function.update_of_ne (by omega : f₀ + 2 * j ≠ f₀ + 2 * i), hmem,
        List.getElem_append_left (by omega)]
      exact hEholds.fst j (by omega)
  · simp only [List.length_append, List.length_singleton, hElen] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, List.getElem_append_right (by omega)]
      simp only [hElen, Nat.sub_self, List.getElem_cons_zero]
    · rw [Function.update_of_ne (by omega : f₀ + 2 * j + 1 ≠ f₀ + 2 * i + 1),
        Function.update_of_ne (by omega : f₀ + 2 * j + 1 ≠ f₀ + 2 * i), hmem,
        List.getElem_append_left (by omega)]
      exact hEholds.snd j (by omega)

/-- Helper: tail of `outer_step_inBounds` after `innerLoop_exec` finishes on state `b`. -/
private theorem outer_step_inBounds_tail {w st mBase f₀ i : ℕ} {S : Algorithm.GLWState}
    {M E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {s b : Data 22}
    (hM_le : mBase + 2 * M.length ≤ f₀) (hfit : Fits w (f₀ + 2 * M.length))
    (hs : OuterInv st mBase f₀ S M m₀ i s) (hi : i < M.length)
    (hsome : Algorithm.secondaryEdges S.adj (M.take i) = some E) (hok1 : s.regs rOk = 1)
    (hElen : E.length = i) (hEholds : HoldsPairs s.mem f₀ E)
    (hb_inv : InnerInv st M[i].1 M[i].2 S s.mem (S.adj.getD M[i].1 []).length b)
    (hb_p : b.regs rP = M[i].1)
    (hb_low : ∀ r : Fin 22, r.val < 15 → b.regs r = s.regs r) :
    WP w (Code.branch (.eq rFound rOne)
        (Code.seq (.op (.store rEPtr rP))
          (Code.seq (.op (.bin .add rAddr rEPtr rOne)) (.op (.store rAddr rChosen))))
        (.op (.const rOk 0))) b fun z₁ t₁ =>
      WP w (Code.seq (.op (.bin .add rMPtr rMPtr rTwo))
        (Code.seq (.op (.bin .add rEPtr rEPtr rTwo)) (.op (.bin .add rI rI rOne)))) z₁ fun z t₂ =>
        t₂ + t₁ ≤ 10 ∧ OuterInv st mBase f₀ S M m₀ (i + 1) z := by
  have hsucc := secondaryEdges_take_succ (adj := S.adj) hi
  have hb_ep : b.regs rEPtr = f₀ + 2 * i := (hb_low _ (by decide)).trans hs.ePtr_eq
  have hb_mp : b.regs rMPtr = mBase + 2 * i := (hb_low _ (by decide)).trans hs.mPtr_eq
  have hb_i : b.regs rI = i := (hb_low _ (by decide)).trans hs.i_eq
  have hb_one : b.regs rOne = 1 := (hb_low _ (by decide)).trans hs.one_eq
  have hb_two : b.regs rTwo = 2 := (hb_low _ (by decide)).trans hs.two_eq
  have hb_ok : b.regs rOk = 1 := (hb_low _ (by decide)).trans hok1
  rcases hb_inv.found_spec with ⟨hfind_none, hf0⟩ | ⟨w₀, hfind_some, hf1, hch⟩
  · rw [List.take_length] at hfind_none
    wram_exec [hf0, hb_one, hb_mp, hb_ep, hb_two, hb_i,
      hfit.of_le (u := mBase + 2 * i + 2) (by omega),
      hfit.of_le (u := f₀ + 2 * i + 2) (by omega), hfit.of_le (u := i + 1) (by omega)]
    exact ⟨by wram_simp [hb_low rSt (by decide), hs.st_eq],
      by wram_simp [hb_low rMBase (by decide), hs.mBase_eq],
      by wram_simp [hb_low rMLen (by decide), hs.mLen_eq],
      by wram_simp [hb_low rEBase (by decide), hs.eBase_eq],
      by wram_simp [hb_low rN (by decide), hs.n_eq],
      by wram_simp [hb_low rOffPtr (by decide), hs.offPtr_eq],
      by wram_simp [hb_inv.edgePtr_eq], by wram_simp, by wram_simp; omega, by wram_simp; omega,
      by wram_simp [hb_inv.zero_eq], by wram_simp [hb_one], by wram_simp [hb_two],
      by wram_simp [hb_inv.mem_eq]; exact hs.frame.mono le_rfl (by omega),
      Or.inl ⟨by rw [hsucc, hsome, Option.bind_some, hfind_none]; rfl, by wram_simp⟩⟩
  · rw [List.take_length] at hfind_some
    wram_exec [hf1, hb_one, hb_ep, hb_p, hch, hb_mp, hb_two, hb_i,
      hfit.of_le (u := f₀ + 2 * i + 1) (by omega), hfit.of_le (u := mBase + 2 * i + 2) (by omega),
      hfit.of_le (u := f₀ + 2 * i + 2) (by omega), hfit.of_le (u := i + 1) (by omega)]
    exact ⟨by wram_simp [hb_low rSt (by decide), hs.st_eq],
      by wram_simp [hb_low rMBase (by decide), hs.mBase_eq],
      by wram_simp [hb_low rMLen (by decide), hs.mLen_eq],
      by wram_simp [hb_low rEBase (by decide), hs.eBase_eq],
      by wram_simp [hb_low rN (by decide), hs.n_eq],
      by wram_simp [hb_low rOffPtr (by decide), hs.offPtr_eq],
      by wram_simp [hb_inv.edgePtr_eq], by wram_simp, by wram_simp; omega, by wram_simp; omega,
      by wram_simp [hb_inv.zero_eq], by wram_simp [hb_one], by wram_simp [hb_two],
      by wram_simp [Data.write, hb_inv.mem_eq]
         exact ((hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)).update
           (by omega) (by omega),
      Or.inr ⟨E ++ [(M[i].1, w₀)], by rw [hsucc, hsome, Option.bind_some, hfind_some]; rfl,
        by wram_simp [hb_ok], by simp only [List.length_append, List.length_singleton, hElen],
        by simp only [Data.set, Data.write]
           exact holdsPairs_append_pair hElen hEholds hb_inv.mem_eq⟩⟩

/-- Helper: executes `outerBody` when `rOk = 1`, `M[i] = (p, t)`, and `p < S.adj.length`. -/
private theorem outer_step_inBounds {w st ℓ capE mBase f₀ i : ℕ} {S : Algorithm.GLWState}
    {M E : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {s : Data 22}
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hM : HoldsPairs m₀ mBase M)
    (hM_le : mBase + 2 * M.length ≤ f₀) (hfit : Fits w (f₀ + 2 * M.length))
    (hs : OuterInv st mBase f₀ S M m₀ i s) (hi : i < M.length)
    (hsome : Algorithm.secondaryEdges S.adj (M.take i) = some E) (hok1 : s.regs rOk = 1)
    (hElen : E.length = i) (hEholds : HoldsPairs s.mem f₀ E)
    (hp_lt : M[i].1 < S.adj.length) :
    ∃ z, ExecWithin w outerBody s z (16 * (S.adj.getD M[i].1 []).length + 30) ∧
      OuterInv st mBase f₀ S M m₀ (i + 1) z := by
  set p := M[i].1; set t := M[i].2
  have hse : stateEnd st S.adj.length capE ≤ f₀ := hS.state_end_le
  have hfit_se : Fits w (stateEnd st S.adj.length capE) := hfit.of_le (by omega)
  have hread_p : s.mem (mBase + 2 * i) = p := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hM.fst i hi
  have hread_t : s.mem (mBase + 2 * i + 1) = t := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hM.snd i hi
  have hread_lo : s.mem (offBase st S.adj.length + p) = csrOffset S.adj p := by
    rw [hs.frame.eq_of_lt (by unfold offBase stateEnd at *; omega)]
    exact hS.csr.off p (le_of_lt hp_lt)
  have hread_hi : s.mem (offBase st S.adj.length + p + 1) =
      csrOffset S.adj p + (S.adj.getD p []).length := by
    rw [hs.frame.eq_of_lt (by unfold offBase stateEnd at *; omega),
      show offBase st S.adj.length + p + 1 = offBase st S.adj.length + (p + 1) by omega,
      hS.csr.off (p + 1) (by omega), csrOffset_succ hp_lt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
  refine WP.exists_execWithin ?_; unfold outerBody
  wram_exec [hok1, hs.one_eq, hs.mPtr_eq, hs.n_eq, hs.offPtr_eq, hread_p, hread_t,
    hread_lo, hread_hi, hfit.of_le (u := mBase + 2 * i + 1) (by omega),
    hfit_se.of_le (u := offBase st S.adj.length + p) (by unfold offBase stateEnd at *; omega),
    hfit_se.of_le (u := offBase st S.adj.length + p + 1) (by unfold offBase stateEnd at *; omega),
    hp_lt]
  refine WP.name fun a ha => ?_
  have ha_mem : a.mem = s.mem := by rw [ha]; wram_simp
  have ha_CSR : HoldsCSR a.mem (offBase st S.adj.length) (edgeBase st S.adj.length) S.adj :=
    ha_mem ▸ hS.csr.frame
      (fun u hu => hs.frame.eq_of_lt (by unfold offBase stateEnd at *; omega))
      (fun q hq => hs.frame.eq_of_lt (by
        unfold edgeBase stateEnd at *; have := hS.edges_le_cap; omega))
  have ha_I0 : InnerInv st p t S a.mem 0 a := by
    rw [ha]; exact ⟨rfl, by wram_simp [hs.edgePtr_eq], by wram_simp, by wram_simp [hs.zero_eq],
      by wram_simp [hs.one_eq], by wram_simp, by wram_simp,
      Or.inl ⟨by simp only [List.take_zero, List.find?_nil], by wram_simp⟩⟩
  refine WP.of_spec (innerLoop_exec ha_CSR hS.edges_le_cap hp_lt hfit_se ha_I0)
    fun b ⟨hb_inv, hb_reg⟩ => ?_
  have hb_r : ∀ r : Fin 22, r.val < 17 → b.regs r = a.regs r := fun r hr =>
    hb_reg r (by intro h; have := congrArg Fin.val h; simp only [rFound] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp only [rChosen] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp only [rAddr] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp only [rQ] at this; omega)
  have hb_low : ∀ r : Fin 22, r.val < 15 → b.regs r = s.regs r := fun r hr => by
    rw [hb_r r (by omega), ha]
    have hne : ∀ q : Fin 22, 15 ≤ q.val → r ≠ q := fun q hq heq => by
      have := congrArg Fin.val heq; omega
    repeat rw [Data.set_regs, Function.update_of_ne (hne _ (by decide))]
  exact (outer_step_inBounds_tail hM_le hfit hs hi hsome hok1 hElen hEholds
    (ha_mem ▸ hb_inv) ((hb_r _ (by decide)).trans (by rw [ha]; wram_simp; rfl)) hb_low).mono
    fun z₁ t₁ h₁ => h₁.mono fun z t₂ ⟨ht, hinv⟩ => ⟨by omega, hinv⟩

/-- One outer iteration of `SecondaryEdgesCode.outerBody` for matching pair `M[i]`. -/
private theorem outer_step {w st ℓ capE mBase f₀ : ℕ} {S : Algorithm.GLWState}
    {M : List (ℕ × ℕ)} {m₀ : ℕ → ℕ}
    (hS : HoldsState m₀ st ℓ capE f₀ S)
    (hM : HoldsPairs m₀ mBase M) (hM_le : mBase + 2 * M.length ≤ f₀)
    (hfit : Fits w (f₀ + 2 * M.length))
    {s : Data 22} {i : ℕ} (hs : OuterInv st mBase f₀ S M m₀ i s) (hi : i < M.length) :
    ∃ z, ExecWithin w outerBody s z (16 * (S.adj.getD M[i].1 []).length + 30) ∧
      OuterInv st mBase f₀ S M m₀ (i + 1) z := by
  have hsucc := secondaryEdges_take_succ (adj := S.adj) hi
  rcases hs.res with ⟨hnone, hok0⟩ | ⟨E, hsome, hok1, hElen, hEholds⟩
  · refine WP.exists_execWithin ?_; unfold outerBody
    wram_exec [hok0, hs.one_eq, hs.mPtr_eq, hs.ePtr_eq, hs.two_eq, hs.i_eq,
      hfit.of_le (u := mBase + 2 * i + 2) (by omega),
      hfit.of_le (u := f₀ + 2 * i + 2) (by omega), hfit.of_le (u := i + 1) (by omega)]
    exact ⟨by wram_simp [hs.st_eq], by wram_simp [hs.mBase_eq], by wram_simp [hs.mLen_eq],
      by wram_simp [hs.eBase_eq], by wram_simp [hs.n_eq], by wram_simp [hs.offPtr_eq],
      by wram_simp [hs.edgePtr_eq], by wram_simp, by wram_simp; omega, by wram_simp; omega,
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp [hs.two_eq],
      by wram_simp; exact hs.frame.mono le_rfl (by omega),
      Or.inl ⟨by rw [hsucc, hnone]; rfl, by wram_simp⟩⟩
  · by_cases hp_lt : M[i].1 < S.adj.length
    · exact outer_step_inBounds hS hM hM_le hfit hs hi hsome hok1 hElen hEholds hp_lt
    · have hread_p : s.mem (mBase + 2 * i) = M[i].1 := by
        rw [hs.frame.eq_of_lt (by omega)]; exact hM.fst i hi
      have hread_t : s.mem (mBase + 2 * i + 1) = M[i].2 := by
        rw [hs.frame.eq_of_lt (by omega)]; exact hM.snd i hi
      have hget_nil : S.adj.getD M[i].1 [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      refine WP.exists_execWithin ?_; unfold outerBody
      wram_exec [hok1, hs.one_eq, hs.mPtr_eq, hs.n_eq, hs.ePtr_eq, hs.two_eq, hs.i_eq,
        hread_p, hread_t, hfit.of_le (u := mBase + 2 * i + 1) (by omega),
        hfit.of_le (u := mBase + 2 * i + 2) (by omega),
        hfit.of_le (u := f₀ + 2 * i + 2) (by omega), hfit.of_le (u := i + 1) (by omega), hp_lt]
      exact ⟨by wram_simp [hs.st_eq], by wram_simp [hs.mBase_eq], by wram_simp [hs.mLen_eq],
        by wram_simp [hs.eBase_eq], by wram_simp [hs.n_eq], by wram_simp [hs.offPtr_eq],
        by wram_simp [hs.edgePtr_eq], by wram_simp, by wram_simp; omega, by wram_simp; omega,
        by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp [hs.two_eq],
        by wram_simp; exact hs.frame.mono le_rfl (by omega),
        Or.inl ⟨by rw [hsucc, hsome, Option.bind_some, hget_nil, List.find?_nil]; rfl,
          by wram_simp⟩⟩

/-- Helper: expands the linear potential sum over a list of matched pairs. -/
private theorem pot_sum_eq (adj : List (List ℕ)) (l : List (ℕ × ℕ)) :
    (l.map fun pt => 16 * (adj.getD pt.1 []).length + 32).sum =
      16 * (l.map fun pt => (adj.getD pt.1 []).length).sum + 32 * l.length := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

/-- Helper: executes the outer loop of `SecondaryEdges.program` from the initialized state `a`. -/
private theorem outer_loop_exec {w st ℓ capE mBase f₀ : ℕ} {S : Algorithm.GLWState}
    {M : List (ℕ × ℕ)} {m₀ : ℕ → ℕ} {a : Data 22}
    (hS : HoldsState m₀ st ℓ capE f₀ S) (hM : HoldsPairs m₀ mBase M)
    (hM_le : mBase + 2 * M.length ≤ f₀) (hfit : Fits w (f₀ + 2 * M.length))
    (ha_inv : OuterInv st mBase f₀ S M m₀ 0 a) :
    ∃ z, ExecWithin w (.loop (.lt rI rMLen) outerBody) a z
        (16 * (M.map fun pt => (S.adj.getD pt.1 []).length).sum + 32 * M.length + 2) ∧
      OuterInv st mBase f₀ S M m₀ M.length z := by
  let I (t : Data 22) : Prop := ∃ i ≤ M.length, OuterInv st mBase f₀ S M m₀ i t
  let pot (t : Data 22) : ℕ :=
    ((M.drop (t.regs rI)).map fun pt => 16 * (S.adj.getD pt.1 []).length + 32).sum
  have hstep : ∀ t, I t → (Cond.lt rI rMLen).Holds t →
      ∃ z T, ExecWithin w outerBody t z T ∧ I z ∧ T + 2 + pot z ≤ pot t := by
    intro t ⟨i, _, hinv⟩ hc
    have hilt : i < M.length := by
      have hlt : t.regs rI < t.regs rMLen := Cond.holds_lt.mp hc
      rw [hinv.i_eq, hinv.mLen_eq] at hlt; exact hlt
    obtain ⟨z, hz, hinv'⟩ := outer_step hS hM hM_le hfit hinv hilt
    refine ⟨z, _, hz, ⟨i + 1, by omega, hinv'⟩, ?_⟩
    dsimp only [pot]
    rw [hinv.i_eq, hinv'.i_eq, List.drop_eq_getElem_cons hilt, List.map_cons, List.sum_cons]
  obtain ⟨z, hz, ⟨i, _, hinv⟩, hstop⟩ :=
    ExecWithin.loop_potential I pot hstep ⟨0, Nat.zero_le _, ha_inv⟩
  have hieq : i = M.length := by
    have hge : ¬ z.regs rI < z.regs rMLen := fun h => hstop (Cond.holds_lt.mpr h)
    rw [hinv.i_eq, hinv.mLen_eq] at hge; omega
  subst hieq
  refine ⟨z, hz.mono ?_, hinv⟩
  dsimp only [pot]; rw [ha_inv.i_eq, List.drop_zero, pot_sum_eq]

/-- Execution specification of `SecondaryEdgesCode.program`. -/
theorem exec {w st ℓ capE mBase : ℕ} {S : Algorithm.GLWState} {M : List (ℕ × ℕ)} (x : Data 22)
    (hS : HoldsState x.mem st ℓ capE (x.regs rFr) S)
    (hM : HoldsPairs x.mem mBase M) (hM_le : mBase + 2 * M.length ≤ x.regs rFr)
    (hst : x.regs rSt = st) (hmBase : x.regs rMBase = mBase) (hmLen : x.regs rMLen = M.length)
    (hfit : Fits w (x.regs rFr + 2 * M.length)) :
    ∃ y, ExecWithin w program x y (timeBound S.adj M) ∧ Spec x y S M := by
  set f₀ := x.regs rFr with hf₀_def
  have hse : stateEnd st S.adj.length capE ≤ f₀ := hS.state_end_le
  have hf12 : Fits w (st + 12) := hfit.of_le (by unfold stateEnd at hse; omega)
  have hf12' : Fits w 12 := hfit.of_le (by unfold stateEnd at hse; omega)
  have hN : x.mem st = S.adj.length := hS.header.n_eq
  have hOp : x.mem (st + 11) = offBase st S.adj.length := hS.header.off_ptr_eq
  have hEp : x.mem (st + 12) = edgeBase st S.adj.length := hS.header.edge_ptr_eq
  refine WP.exists_execWithin ?_; unfold program
  wram_exec [hst, hmBase, ← hf₀_def, hf12, hf12', hN, hOp, hEp]
  refine WP.name fun a ha => ?_
  have ha_inv : OuterInv st mBase f₀ S M x.mem 0 a := by
    rw [ha]
    refine ⟨by wram_simp [hst], by wram_simp [hmBase], by wram_simp [hmLen],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      MemUnchangedOutside.refl x.mem f₀ f₀,
      Or.inr ⟨[], rfl, by wram_simp, rfl,
        ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩⟩
  refine WP.of_spec (outer_loop_exec hS hM hM_le hfit ha_inv) fun z hz => ?_
  wram_exec [hz.ePtr_eq]
  refine ⟨by unfold timeBound; omega,
    ⟨by wram_simp [hz.st_eq, hst], by wram_simp [hz.mBase_eq, hmBase], by wram_simp [hz.mLen_eq],
      by wram_simp [hz.eBase_eq]; rfl, by wram_simp; rfl, by wram_simp; exact hz.frame,
      fun q hq => by
        wram_simp at hq ⊢; rw [hz.frame.eq_of_ge hq]; exact hS.zero_above q (by omega),
      by have hres := hz.res; rw [List.take_length] at hres
         rcases hres with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
         · exact Or.inl ⟨h1, by wram_simp [h2]⟩
         · exact Or.inr ⟨E, h1, by wram_simp [h2], h3, by wram_simp [hz.eBase_eq]; exact h4⟩⟩⟩

end SecondaryEdges

/-! ## `FindSafeEdge`: scan for the first safe secondary edge -/

namespace FindSafeEdge

/-- Input: `E.length` (preserved). -/
abbrev rELen : Fin 16 := 0
/-- Input: `cells = ntLen * k` (preserved). -/
abbrev rCells : Fin 16 := 1
/-- Input: `essG` base address (preserved). -/
abbrev rEssG : Fin 16 := 2
/-- Input: `essDel` base address (preserved). -/
abbrev rEssDel : Fin 16 := 3
/-- Input: `alphaPos` base address (preserved). -/
abbrev rAlphaPos : Fin 16 := 4
/-- Output: `1` if a safe secondary edge exists, `0` otherwise. -/
abbrev rFound : Fin 16 := 5
/-- Output: index `i < E.length` of the first safe secondary edge when `rFound = 1`. -/
abbrev rSafeIdx : Fin 16 := 6
/-- Outer loop counter `i`. -/
abbrev rI : Fin 16 := 7
/-- Current slice pointer `essDel + i * cells`. -/
abbrev rSlicePtr : Fin 16 := 8
/-- Inner loop counter `c`. -/
abbrev rC : Fin 16 := 9
/-- Whether the current edge `E[i]` is critical for some `(v, t)` with `α(v, t) > 0`. -/
abbrev rBad : Fin 16 := 10
/-- Constant `0`. -/
abbrev rZero : Fin 16 := 11
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 12
/-- Scratch address register. -/
abbrev rAddr : Fin 16 := 13
/-- Scratch value register 1. -/
abbrev rVal1 : Fin 16 := 14
/-- Scratch value register 2. -/
abbrev rVal2 : Fin 16 := 15

/-- Boolean predicate tested on each edge `e ∈ E` in `Algorithm.GLWState.removeSafeEdgeWith`. -/
@[expose] def isSafeEdge (S : Algorithm.GLWState) (α : List (List ℕ)) (e : ℕ × ℕ) : Bool :=
  S.nonterminals.all fun v => S.terminals.all fun t =>
    !(0 < MaxFlow.entry α v t && Algorithm.isCritical S.adj S.terminals e v t)

/-- Inner loop body: set `rBad ← 1` if `alphaPos[c] > 0 ∧ essG[c] > 0 ∧ essDel[i, c] = 0`. -/
@[expose] def innerBody : Code .standard 16 := ram[
  rAddr ← rAlphaPos + rC;
  rVal1 ← *rAddr;
  if rVal1 = rZero then [
    rBad ← rBad
  ] else [
    rAddr ← rEssG + rC;
    rVal1 ← *rAddr;
    if rVal1 = rZero then [
      rBad ← rBad
    ] else [
      rAddr ← rSlicePtr + rC;
      rVal2 ← *rAddr;
      if rVal2 = rZero then [
        rBad ← rOne
      ] else [
        rBad ← rBad
      ]
    ]
  ];
  rC ← rC + rOne ]

/-- Outer loop body: test `E[i]` if no safe edge has been found yet. -/
@[expose] def outerBody : Code .standard 16 := ram[
  if rFound = rZero then [
    rBad ← #0;
    rC ← #0;
    while rC < rCells do [ ⟪innerBody⟫ ];
    if rBad = rZero then [
      rFound ← rOne;
      rSafeIdx ← rI
    ] else [
      rFound ← rFound
    ]
  ] else [
    rFound ← rFound
  ];
  rSlicePtr ← rSlicePtr + rCells;
  rI ← rI + rOne ]

/-- Full routine `FindSafeEdge.program`. -/
@[expose] def program : Code .standard 16 := ram[
  rZero ← #0;
  rOne ← #1;
  rFound ← #0;
  rSafeIdx ← #0;
  rI ← #0;
  rSlicePtr ← rEssDel;
  while rI < rELen do [ ⟪outerBody⟫ ] ]

/-- `FindSafeEdge.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `FindSafeEdge.program`. -/
structure Spec (x y : Data 16) (S : Algorithm.GLWState) (E : List (ℕ × ℕ))
    (α : List (List ℕ)) : Prop where
  /-- Memory is completely untouched. -/
  mem_eq : y.mem = x.mem
  /-- Exact refinement of `E.find? (isSafeEdge S α)`. -/
  result : (E.find? (isSafeEdge S α) = none ∧ y.regs rFound = 0) ∨
    (∃ e, E.find? (isSafeEdge S α) = some e ∧ y.regs rFound = 1 ∧
      ∃ hlt : y.regs rSafeIdx < E.length, E[y.regs rSafeIdx]'hlt = e)

/-- Inner-loop invariant for testing whether secondary edge `E[i]` violates safety at any `(v, t)`
with `α[v, t] > 0`. -/
private structure InnerInv (essG essDel alphaPos i : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (α : List (List ℕ)) (m₀ : ℕ → ℕ) (c : ℕ) (s : Data 16) : Prop where
  mem_eq : s.mem = m₀
  eLen_eq : s.regs rELen = E.length
  cells_eq : s.regs rCells = S.nonterminals.length * S.terminals.length
  essG_eq : s.regs rEssG = essG
  essDel_eq : s.regs rEssDel = essDel
  alphaPos_eq : s.regs rAlphaPos = alphaPos
  found_eq : s.regs rFound = 0
  safeIdx_eq : s.regs rSafeIdx = 0
  i_eq : s.regs rI = i
  slice_eq : s.regs rSlicePtr = essDel + i * (S.nonterminals.length * S.terminals.length)
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  bad_iff : s.regs rBad = 0 ↔
    ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
      vi * S.terminals.length + ti < c →
      (!(0 < MaxFlow.entry α S.nonterminals[vi] S.terminals[ti] &&
        Algorithm.isCritical S.adj S.terminals (E.getD i (0, 0))
          S.nonterminals[vi] S.terminals[ti])) = true

/-- Helper: advances `InnerInv.bad_iff` from `c` to `c + 1` when cell `c` is safe (so `rBad` is
unchanged). -/
private theorem safe_cell_step {essG essDel alphaPos i c : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {m₀ : ℕ → ℕ} {s : Data 16}
    (hi : i < E.length) (hc : c < S.nonterminals.length * S.terminals.length)
    (hs : InnerInv essG essDel alphaPos i S E α m₀ c s)
    (hsafe : (!(0 < MaxFlow.entry α
        (S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left))
        (S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)) &&
      Algorithm.isCritical S.adj S.terminals E[i]
        (S.nonterminals[c / S.terminals.length]'((cell_div_mod hc).left))
        (S.terminals[c % S.terminals.length]'((cell_div_mod hc).right.left)))) = true) :
    s.regs rBad = 0 ↔
      ∀ vi' (hvi' : vi' < S.nonterminals.length) ti' (hti' : ti' < S.terminals.length),
        vi' * S.terminals.length + ti' < c + 1 →
        (!(0 < MaxFlow.entry α S.nonterminals[vi'] S.terminals[ti'] &&
          Algorithm.isCritical S.adj S.terminals (E.getD i (0, 0))
            S.nonterminals[vi'] S.terminals[ti'])) = true := by
  have hEi : E.getD i (0, 0) = E[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hs.bad_iff]
  refine ⟨fun h vi' hvi' ti' hti' hlt => ?_, fun h vi' hvi' ti' hti' hlt =>
    h vi' hvi' ti' hti' (by omega)⟩
  by_cases hme : vi' * S.terminals.length + ti' = c
  · have hvi_e : vi' = c / S.terminals.length := by
      have h1 := congrArg (· / S.terminals.length) hme
      rw [Nat.mul_comm vi' S.terminals.length, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hti', Nat.add_zero] at h1; exact h1
    have hti_e : ti' = c % S.terminals.length := by
      have h1 := congrArg (· % S.terminals.length) hme
      rw [Nat.mul_comm vi' S.terminals.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hti'] at h1
      exact h1
    subst hvi_e hti_e; rw [hEi]; exact hsafe
  · exact h vi' hvi' ti' hti' (by omega)

/-- Helper: `(if b then 1 else 0) = 0` implies `b = false`. -/
private theorem bool_eq_false_of_ite_zero {b : Bool} (h : (if b then 1 else 0) = 0) :
    b = false := by
  cases b
  · rfl
  · exact absurd h one_ne_zero

/-- Helper: `(if b then 1 else 0) ≠ 0` implies `b = true`. -/
private theorem bool_eq_true_of_ite_ne_zero {b : Bool} (h : (if b then 1 else 0) ≠ 0) :
    b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- Helper: lifts `InnerInv` across one inner step when memory and all fixed registers are
preserved. -/
private theorem innerInv_of_regs {essG essDel alphaPos i c : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {m₀ : ℕ → ℕ} {s z : Data 16}
    (hs : InnerInv essG essDel alphaPos i S E α m₀ c s)
    (hmem : z.mem = s.mem)
    (hregs : ∀ r : Fin 16, r ≠ rC → r ≠ rBad → r ≠ rAddr → r ≠ rVal1 → r ≠ rVal2 →
      z.regs r = s.regs r)
    (hbad : z.regs rBad = 0 ↔
      ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
        vi * S.terminals.length + ti < c + 1 →
        (!(0 < MaxFlow.entry α S.nonterminals[vi] S.terminals[ti] &&
          Algorithm.isCritical S.adj S.terminals (E.getD i (0, 0))
            S.nonterminals[vi] S.terminals[ti])) = true) :
    InnerInv essG essDel alphaPos i S E α m₀ (c + 1) z where
  mem_eq := hmem.trans hs.mem_eq
  eLen_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.eLen_eq
  cells_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.cells_eq
  essG_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.essG_eq
  essDel_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.essDel_eq
  alphaPos_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.alphaPos_eq
  found_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.found_eq
  safeIdx_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.safeIdx_eq
  i_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.i_eq
  slice_eq :=
    (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.slice_eq
  zero_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.zero_eq
  one_eq := (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.one_eq
  bad_iff := hbad

/-- Helper: memory reads and slice-address bound at cell `c` during `FindSafeEdge.innerBody`. -/
private theorem inner_reads {essG essDel alphaPos i c : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {m₀ : ℕ → ℕ} {s : Data 16}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hi : i < E.length) (hc : c < S.nonterminals.length * S.terminals.length)
    (hs : InnerInv essG essDel alphaPos i S E α m₀ c s) :
    let vi := c / S.terminals.length; let ti := c % S.terminals.length
    let v := S.nonterminals[vi]'((cell_div_mod hc).left)
    let t := S.terminals[ti]'((cell_div_mod hc).right.left)
    essDel + i * (S.nonterminals.length * S.terminals.length) + c ≤
      essDel + E.length * (S.nonterminals.length * S.terminals.length) ∧
    s.mem (alphaPos + c) = m₀ (alphaPos + vi * S.terminals.length + ti) ∧
    s.mem (essG + c) = (if Algorithm.isEssential S.adj S.terminals t v then 1 else 0) ∧
    s.mem (essDel + i * (S.nonterminals.length * S.terminals.length) + c) =
      (if Algorithm.isEssential (Algorithm.deleteArc S.adj E[i].1 E[i].2) S.terminals t v
        then 1 else 0) := by
  obtain ⟨hvi, hti, hcmul⟩ := cell_div_mod hc
  have hadd : ∀ b, b + c = b + c / S.terminals.length * S.terminals.length +
      c % S.terminals.length := fun b => by omega
  refine ⟨?_, by rw [hs.mem_eq, hadd], by rw [hs.mem_eq, hadd]; exact hEssG.entry _ hvi _ hti,
    by rw [hs.mem_eq, hadd]; exact (hEssDel.slice i hi).entry _ hvi _ hti⟩
  have h1 : (i + 1) * (S.nonterminals.length * S.terminals.length) ≤
      E.length * (S.nonterminals.length * S.terminals.length) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-- One inner iteration of `FindSafeEdge.innerBody`: tests whether edge `E[i]` is critical for a
positive-assignment pair `(v, t)` at cell `c`. -/
private theorem inner_step {w essG essDel alphaPos i : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {m₀ : ℕ → ℕ}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hPos : HoldsPosTable m₀ alphaPos S.nonterminals S.terminals α)
    (hi : i < E.length)
    (hfit_g : Fits w (essG + S.nonterminals.length * S.terminals.length))
    (hfit_d : Fits w (essDel + E.length * (S.nonterminals.length * S.terminals.length)))
    (hfit_a : Fits w (alphaPos + S.nonterminals.length * S.terminals.length))
    {s : Data 16} (hs : InnerInv essG essDel alphaPos i S E α m₀ (s.regs rC) s)
    (hc_lt : s.regs rC < S.nonterminals.length * S.terminals.length) :
    ∃ z, ExecWithin w innerBody s z 20 ∧
      InnerInv essG essDel alphaPos i S E α m₀ (s.regs rC + 1) z ∧
      z.regs rC = s.regs rC + 1 := by
  set c := s.regs rC with hc_def
  obtain ⟨hlt_d, hread_a, hread_g, hread_d⟩ := inner_reads hEssG hEssDel hi hc_lt hs
  obtain ⟨hvi, hti, hcmul⟩ := cell_div_mod hc_lt
  set v := S.nonterminals[c / S.terminals.length]'hvi
  set t := S.terminals[c % S.terminals.length]'hti
  have hpos_iff := hPos.pos_iff _ hvi _ hti
  refine WP.exists_execWithin ?_; unfold innerBody
  wram_exec [← hc_def, hs.alphaPos_eq, hs.zero_eq, hs.essG_eq, hs.slice_eq, hs.one_eq,
    hread_a, hread_g, hread_d, hfit_a.of_le (u := alphaPos + c) (by omega),
    hfit_g.of_le (u := essG + c) (by omega),
    hfit_d.of_le (u := essDel + i * (S.nonterminals.length * S.terminals.length) + c) hlt_d,
    hfit_a.of_le (u := c + 1) (by omega)]
  · have hna : ¬ 0 < MaxFlow.entry α v t := fun h => by
      have h0 : m₀ (alphaPos + c / S.terminals.length * S.terminals.length +
          c % S.terminals.length) = 0 := ‹_›
      have := hpos_iff.mpr h; omega
    exact ⟨innerInv_of_regs hs (by wram_simp) (fun r h1 h2 h3 h4 _ => by
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h4, Function.update_of_ne h3])
      (by wram_simp; exact safe_cell_step hi hc_lt hs (by
        simp only [v, t] at hna
        simp only [decide_eq_false hna, Bool.false_and, Bool.not_false])), by wram_simp⟩
  · have hnf := bool_eq_false_of_ite_zero ‹_›
    exact ⟨innerInv_of_regs hs (by wram_simp) (fun r h1 h2 h3 h4 _ => by
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h4, Function.update_of_ne h3])
      (by wram_simp; exact safe_cell_step hi hc_lt hs (by
        simp only [Algorithm.isCritical]
        rw [hnf, Bool.false_and, Bool.and_false, Bool.not_false])), by wram_simp⟩
  · have hpa : 0 < MaxFlow.entry α v t := hpos_iff.mp (by
      have ha1 : m₀ (alphaPos + c / S.terminals.length * S.terminals.length +
          c % S.terminals.length) ≠ 0 := ‹_›; omega)
    have hgt := bool_eq_true_of_ite_ne_zero ‹_›; have hdf := bool_eq_false_of_ite_zero ‹_›
    have hEi : E.getD i (0, 0) = E[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨innerInv_of_regs hs (by wram_simp) (fun r h1 h2 h3 h4 h5 => by
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3])
      (by wram_simp; refine ⟨False.elim, fun hall => ?_⟩
          have h1 := hall _ hvi _ hti (by omega); rw [hEi] at h1
          simp only [Algorithm.isCritical, hpa, hgt, hdf, decide_true, Bool.not_false,
            Bool.and_self, Bool.not_true, Bool.false_eq_true, v, t] at h1), by wram_simp⟩
  · have hdt := bool_eq_true_of_ite_ne_zero ‹_›
    exact ⟨innerInv_of_regs hs (by wram_simp) (fun r h1 h2 h3 h4 h5 => by
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3])
      (by wram_simp; exact safe_cell_step hi hc_lt hs (by
        simp only [Algorithm.isCritical]; rw [hdt, Bool.not_true, Bool.and_false, Bool.and_false,
          Bool.not_false])), by wram_simp⟩

/-- Characterizes `isSafeEdge` as universal preservation of essentiality across all `(v, t)` with
`α[v, t] > 0`. -/
private theorem isSafeEdge_iff_forall {S : Algorithm.GLWState} {α : List (List ℕ)} {e : ℕ × ℕ} :
    isSafeEdge S α e = true ↔
      ∀ vi (hvi : vi < S.nonterminals.length) ti (hti : ti < S.terminals.length),
        (!(0 < MaxFlow.entry α S.nonterminals[vi] S.terminals[ti] &&
          Algorithm.isCritical S.adj S.terminals e S.nonterminals[vi] S.terminals[ti])) = true := by
  unfold isSafeEdge
  simp only [List.all_eq_true]
  refine ⟨fun h vi hvi ti hti => h _ (List.getElem_mem hvi) _ (List.getElem_mem hti),
    fun h v hv t ht => ?_⟩
  obtain ⟨vi, hvi, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem ht
  exact h vi hvi ti hti

/-- Outer-loop invariant for finding the first safe secondary edge in `E`. -/
private structure OuterInv (essG essDel alphaPos : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (α : List (List ℕ)) (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 16) : Prop where
  mem_eq : s.mem = m₀
  eLen_eq : s.regs rELen = E.length
  cells_eq : s.regs rCells = S.nonterminals.length * S.terminals.length
  essG_eq : s.regs rEssG = essG
  essDel_eq : s.regs rEssDel = essDel
  alphaPos_eq : s.regs rAlphaPos = alphaPos
  slice_eq : s.regs rSlicePtr = essDel + i * (S.nonterminals.length * S.terminals.length)
  zero_eq : s.regs rZero = 0
  one_eq : s.regs rOne = 1
  res : ((E.take i).find? (isSafeEdge S α) = none ∧ s.regs rFound = 0 ∧ s.regs rSafeIdx = 0) ∨
    (∃ e, (E.take i).find? (isSafeEdge S α) = some e ∧ s.regs rFound = 1 ∧
      ∃ hlt : s.regs rSafeIdx < E.length, E[s.regs rSafeIdx]'hlt = e)

/-- Helper: executes `outerBody` when no safe edge has been found yet (`rFound = 0`). -/
private theorem outer_step_search {w essG essDel alphaPos : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {m₀ : ℕ → ℕ}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hPos : HoldsPosTable m₀ alphaPos S.nonterminals S.terminals α)
    (hfit_g : Fits w (essG + S.nonterminals.length * S.terminals.length))
    (hfit_d : Fits w (essDel + E.length * (S.nonterminals.length * S.terminals.length)))
    (hfit_a : Fits w (alphaPos + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length)
    {s : Data 16} (hs : OuterInv essG essDel alphaPos S E α m₀ (s.regs rI) s)
    (hi : s.regs rI < E.length)
    (hnone : (E.take (s.regs rI)).find? (isSafeEdge S α) = none)
    (hf0 : s.regs rFound = 0) (hsi0 : s.regs rSafeIdx = 0) :
    ∃ z, ExecWithin w outerBody s z
        (22 * (S.nonterminals.length * S.terminals.length) + 12) ∧
      OuterInv essG essDel alphaPos S E α m₀ (s.regs rI + 1) z ∧
      z.regs rI = s.regs rI + 1 := by
  set i := s.regs rI with hi_def
  set cells := S.nonterminals.length * S.terminals.length
  have hf_sl : Fits w (essDel + i * cells + cells) := hfit_d.of_le (by
    have h1 : (i + 1) * cells ≤ E.length * cells := Nat.mul_le_mul_right cells hi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega)
  have htake : E.take (i + 1) = E.take i ++ [E[i]] := List.take_succ_eq_append_getElem hi
  have hEi : E.getD i (0, 0) = E[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine WP.exists_execWithin ?_; unfold outerBody
  wram_exec [hf0, hs.zero_eq]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := cells) (T := 20)
    (index := rC) (limit := rCells) (body := innerBody)
    (InnerInv essG essDel alphaPos i S E α m₀) (fun _ h => h.cells_eq)
    (fun _ h hc => inner_step hEssG hEssDel hPos hi hfit_g hfit_d hfit_a h hc)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hs.mem_eq], by wram_simp [hs.eLen_eq], by wram_simp [hs.cells_eq],
      by wram_simp [hs.essG_eq], by wram_simp [hs.essDel_eq], by wram_simp [hs.alphaPos_eq],
      by wram_simp [hf0], by wram_simp [hsi0], by wram_simp [← hi_def],
      by wram_simp [hs.slice_eq], by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq],
      by wram_simp; exact ⟨fun _ _ _ _ _ hlt => hlt.elim, fun _ => trivial⟩⟩)
    fun u ⟨hu, _⟩ => ?_
  have hbad_safe : u.regs rBad = 0 ↔ isSafeEdge S α E[i] = true := by
    rw [hu.bad_iff, isSafeEdge_iff_forall]
    refine ⟨fun h vi hvi ti hti => ?_, fun h vi hvi ti hti _ => ?_⟩
    · have hlt : vi * S.terminals.length + ti < cells := by
        have h1 : (vi + 1) * S.terminals.length ≤ cells := Nat.mul_le_mul_right _ hvi
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      simpa only [hEi] using h vi hvi ti hti hlt
    · simpa only [hEi] using h vi hvi ti hti
  wram_exec [hu.zero_eq, hu.one_eq, hu.i_eq, hu.found_eq, hu.slice_eq, hu.cells_eq, hf_sl,
    hfit_e.of_le (u := i + 1) (by omega)]
  · have hsafe : isSafeEdge S α E[i] = true := hbad_safe.mp ‹_›
    refine ⟨⟨by wram_simp [hu.mem_eq], by wram_simp [hu.eLen_eq], by wram_simp [hu.cells_eq],
      by wram_simp [hu.essG_eq], by wram_simp [hu.essDel_eq], by wram_simp [hu.alphaPos_eq],
      by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
      by wram_simp [hu.zero_eq], by wram_simp [hu.one_eq],
      Or.inr ⟨E[i], by rw [htake, List.find?_append, hnone, Option.none_or, List.find?_cons,
        hsafe], by wram_simp, by wram_simp; exact hi, by wram_simp⟩⟩, by wram_simp⟩
  · have hb1 : u.regs rBad ≠ 0 := ‹_›
    have hnsafe : isSafeEdge S α E[i] = false :=
      Bool.eq_false_iff.mpr fun h => hb1 (hbad_safe.mpr h)
    refine ⟨⟨by wram_simp [hu.mem_eq], by wram_simp [hu.eLen_eq], by wram_simp [hu.cells_eq],
      by wram_simp [hu.essG_eq], by wram_simp [hu.essDel_eq], by wram_simp [hu.alphaPos_eq],
      by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
      by wram_simp [hu.zero_eq], by wram_simp [hu.one_eq],
      Or.inl ⟨by rw [htake, List.find?_append, hnone, Option.none_or, List.find?_cons,
        hnsafe, List.find?_nil], by wram_simp, by wram_simp [hu.safeIdx_eq]⟩⟩, by wram_simp⟩

/-- One outer iteration tests edge `E[i]` for safety and records its index if safe. -/
private theorem outer_step {w essG essDel alphaPos : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} {m₀ : ℕ → ℕ}
    (hEssG : HoldsEssTable m₀ essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable m₀ essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hPos : HoldsPosTable m₀ alphaPos S.nonterminals S.terminals α)
    (hfit_g : Fits w (essG + S.nonterminals.length * S.terminals.length))
    (hfit_d : Fits w (essDel + E.length * (S.nonterminals.length * S.terminals.length)))
    (hfit_a : Fits w (alphaPos + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length)
    {s : Data 16} (hs : OuterInv essG essDel alphaPos S E α m₀ (s.regs rI) s)
    (hi : s.regs rI < E.length) :
    ∃ z, ExecWithin w outerBody s z
        (22 * (S.nonterminals.length * S.terminals.length) + 12) ∧
      OuterInv essG essDel alphaPos S E α m₀ (s.regs rI + 1) z ∧
      z.regs rI = s.regs rI + 1 := by
  rcases hs.res with ⟨hnone, hf0, hsi0⟩ | ⟨e₀, hsome, hf1, hlt0, he0⟩
  · exact outer_step_search hEssG hEssDel hPos hfit_g hfit_d hfit_a hfit_e hs hi hnone hf0 hsi0
  · set i := s.regs rI with hi_def
    set cells := S.nonterminals.length * S.terminals.length
    have hf_sl : Fits w (essDel + i * cells + cells) := hfit_d.of_le (by
      have h1 : (i + 1) * cells ≤ E.length * cells := Nat.mul_le_mul_right cells hi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega)
    have htake : E.take (i + 1) = E.take i ++ [E[i]] := List.take_succ_eq_append_getElem hi
    refine WP.exists_execWithin ?_; unfold outerBody
    wram_exec [hf1, hs.zero_eq, hs.slice_eq, hs.cells_eq, ← hi_def, hs.one_eq, hf_sl,
      hfit_e.of_le (u := i + 1) (by omega)]
    refine ⟨⟨by wram_simp [hs.mem_eq], by wram_simp [hs.eLen_eq], by wram_simp [hs.cells_eq],
      by wram_simp [hs.essG_eq], by wram_simp [hs.essDel_eq], by wram_simp [hs.alphaPos_eq],
      by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq],
      Or.inr ⟨e₀, by rw [htake, List.find?_append, hsome, Option.some_or],
        by wram_simp, by wram_simp; exact hlt0, by wram_simp [he0]⟩⟩, by wram_simp⟩

/-- Execution specification of `FindSafeEdge.program`. -/
theorem exec {w essG essDel alphaPos : ℕ} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} {α : List (List ℕ)} (x : Data 16)
    (hEssG : HoldsEssTable x.mem essG S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v))
    (hEssDel : HoldsEssDelTable x.mem essDel E S.nonterminals S.terminals
      (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v))
    (hPos : HoldsPosTable x.mem alphaPos S.nonterminals S.terminals α)
    (he_r : x.regs rELen = E.length)
    (hc_r : x.regs rCells = S.nonterminals.length * S.terminals.length)
    (hg_r : x.regs rEssG = essG) (hd_r : x.regs rEssDel = essDel)
    (ha_r : x.regs rAlphaPos = alphaPos)
    (hfit_g : Fits w (essG + S.nonterminals.length * S.terminals.length))
    (hfit_d : Fits w (essDel + E.length * (S.nonterminals.length * S.terminals.length)))
    (hfit_a : Fits w (alphaPos + S.nonterminals.length * S.terminals.length))
    (hfit_e : Fits w E.length) (hfit_1 : Fits w 1) :
    ∃ y, ExecWithin w program x y
        ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) ∧
      Spec x y S E α := by
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hd_r, hfit_1]
  refine WP.of_spec (ExecWithin.loop_count (w := w) (N := E.length)
    (T := 22 * (S.nonterminals.length * S.terminals.length) + 12)
    (index := rI) (limit := rELen) (body := outerBody)
    (OuterInv essG essDel alphaPos S E α x.mem)
    (fun _ h => h.eLen_eq)
    (fun _ h hi => outer_step hEssG hEssDel hPos hfit_g hfit_d hfit_a hfit_e h hi)
    (by wram_simp; exact Nat.zero_le _)
    ⟨rfl, by wram_simp [he_r], by wram_simp [hc_r], by wram_simp [hg_r], by wram_simp [hd_r],
      by wram_simp [ha_r], by wram_simp [Nat.zero_mul, Nat.add_zero], by wram_simp, by wram_simp,
      Or.inl ⟨rfl, by wram_simp, by wram_simp⟩⟩)
    fun z ⟨hz, _⟩ => ?_
  refine ⟨by wram_simp [Nat.mul_comm]; exact le_rfl,
    ⟨hz.mem_eq, by
      have hres := hz.res; rw [List.take_length] at hres
      rcases hres with ⟨h1, h2, _⟩ | ⟨e, h1, h2, h3, h4⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨e, h1, h2, h3, h4⟩⟩⟩

end FindSafeEdge

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
