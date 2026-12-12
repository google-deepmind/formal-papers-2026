/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.EncodePass1
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.SplitCost.DecodeCosts

/-!
# Building `HoldsInstance` for `splitCostFlowInstance` on the word RAM

This file implements `BuildSplitInstance`: from held vertex/terminal/essential-CSR arrays, weight
pointers (`HoldsWtPtrs`), clamped capacity pointers (`HoldsCapPtrs` for `caps.map (min · W)`),
multiword essential-cost pointers (`HoldsMultiCosts`), and held `W` and `-W` in base `2 ^ ℓ`, it
materializes `RAM.Lib.HoldsInstance` and `RAM.Lib.InstanceBelow` for
`splitCostFlowInstance n ps ts caps weight crt ess` at the frontier in
`5 * n + (21 * k + 32) * ps.length + 18 * k + 30` instructions (`O(n + k + n * k)`), advancing
the frontier by `n + 4 + 5 * I.m`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## Pure helpers for `splitCostFlowInstance` edges and demands -/

/-- The `i`-th edge of `splitCostFlowInstance` in the source block (`i < ps.length`). -/
private theorem splitCost_src_edge_at {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {i : ℕ} (hi : i < ps.length)
    (he : i < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length) :
    (splitCostFlowInstance n ps ts caps weight crt ess).edges[i]'he =
      arc n ps[i] (weight ps[i]) 0 := by
  dsimp only [splitCostFlowInstance] at he ⊢
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
    List.getElem_append_left (by simp only [List.length_map]; exact hi), List.getElem_map]

/-- The `i`-th edge of `splitCostFlowInstance` in the sink block (`i < ts.length`). -/
private theorem splitCost_sink_edge_at {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} (hcaps : caps.length = ts.length) {i : ℕ}
    (hi : i < ts.length)
    (he : ps.length + essTotal ps ess + i <
      (splitCostFlowInstance n ps ts caps weight crt ess).edges.length) :
    (splitCostFlowInstance n ps ts caps weight crt ess).edges[ps.length + essTotal ps ess + i]'he =
      arc ts[i] (n + 1) (min (caps[i]'(hcaps.symm ▸ hi)) (ps.map weight).sum) 0 := by
  dsimp only [splitCostFlowInstance] at he ⊢
  have hpm : (ps.map (fun v => arc n v (weight v) 0) ++
      ps.flatMap (fun v => (ess v).map fun t => arc v t (weight v) (crt v t))).length =
      ps.length + essTotal ps ess := by
    simp only [List.length_append, List.length_map, List.length_flatMap, essTotal]
  rw [List.getElem_append_right (by omega)]
  simp only [hpm, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_zip]

/-- Helper: writing a 5-word edge record `[a, b, lo, hi, c]` at `base` establishes `HoldsEdge`
and `EdgeBelow` when all pointed numbers lie below `base`. -/
private theorem holdsEdge_after_five_writes {mem : ℕ → ℕ} {base ℓ bound a b pLo pHi pC : ℕ}
    {e : MinCostFlow.Edge}
    (htail : a = e.tail) (hhead : b = e.head)
    (hlo : HoldsInt mem pLo ℓ e.lower) (hlo_le : pLo + 2 + intDigits ℓ e.lower ≤ base)
    (hhi : HoldsInt mem pHi ℓ e.upper) (hhi_le : pHi + 2 + intDigits ℓ e.upper ≤ base)
    (hc : HoldsInt mem pC ℓ e.cost) (hc_le : pC + 2 + intDigits ℓ e.cost ≤ base)
    (hbd : base + 5 ≤ bound) :
    let m₁ := Function.update mem base a
    let m₂ := Function.update m₁ (base + 1) b
    let m₃ := Function.update m₂ (base + 2) pLo
    let m₄ := Function.update m₃ (base + 3) pHi
    let m₅ := Function.update m₄ (base + 4) pC
    HoldsEdge m₅ base ℓ e ∧ EdgeBelow m₅ base ℓ bound e := by
  intro m₁ m₂ m₃ m₄ m₅
  have hfr : MemUnchangedOutside mem m₅ base (base + 5) :=
    (((((MemUnchangedOutside.refl mem base (base + 5)).update (by omega) (by omega)).update
      (by omega) (by omega)).update (by omega) (by omega)).update (by omega) (by omega)).update
      (by omega) (by omega)
  have hm0 : m₅ base = a := by
    simp only [m₅, m₄, m₃, m₂, m₁, Function.update_of_ne (show base ≠ base + 4 by omega),
      Function.update_of_ne (show base ≠ base + 3 by omega),
      Function.update_of_ne (show base ≠ base + 2 by omega),
      Function.update_of_ne (show base ≠ base + 1 by omega), Function.update_self]
  have hm1 : m₅ (base + 1) = b := by
    simp only [m₅, m₄, m₃, m₂, Function.update_of_ne (show base + 1 ≠ base + 4 by omega),
      Function.update_of_ne (show base + 1 ≠ base + 3 by omega),
      Function.update_of_ne (show base + 1 ≠ base + 2 by omega), Function.update_self]
  have hm2 : m₅ (base + 2) = pLo := by
    simp only [m₅, m₄, m₃, Function.update_of_ne (show base + 2 ≠ base + 4 by omega),
      Function.update_of_ne (show base + 2 ≠ base + 3 by omega), Function.update_self]
  have hm3 : m₅ (base + 3) = pHi := by
    simp only [m₅, m₄, Function.update_of_ne (show base + 3 ≠ base + 4 by omega),
      Function.update_self]
  have hm4 : m₅ (base + 4) = pC := Function.update_self _ _ _
  refine ⟨⟨hm0.trans htail, hm1.trans hhead, hm2 ▸ hlo.of_memUnchangedOutside_left hfr hlo_le,
    hm3 ▸ hhi.of_memUnchangedOutside_left hfr hhi_le,
    hm4 ▸ hc.of_memUnchangedOutside_left hfr hc_le⟩,
    ⟨hbd, by rw [hm2]; omega, by rw [hm3]; omega, by rw [hm4]; omega⟩⟩

/-- Framing `HoldsEdge` and `EdgeBelow` when memory below `lo` is unchanged and `bound` grows. -/
private theorem holdsEdge_frame {mem₀ mem : ℕ → ℕ} {base ℓ lo hi bound : ℕ}
    {e : MinCostFlow.Edge}
    (he : HoldsEdge mem₀ base ℓ e) (hb : EdgeBelow mem₀ base ℓ lo e)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hlo : lo ≤ bound) :
    HoldsEdge mem base ℓ e ∧ EdgeBelow mem base ℓ bound e := by
  have h0 : mem base = mem₀ base := hf.eq_of_lt (by have := hb.rec_below; omega)
  have h1 : mem (base + 1) = mem₀ (base + 1) := hf.eq_of_lt (by have := hb.rec_below; omega)
  have h2 : mem (base + 2) = mem₀ (base + 2) := hf.eq_of_lt (by have := hb.rec_below; omega)
  have h3 : mem (base + 3) = mem₀ (base + 3) := hf.eq_of_lt (by have := hb.rec_below; omega)
  have h4 : mem (base + 4) = mem₀ (base + 4) := hf.eq_of_lt (by have := hb.rec_below; omega)
  refine ⟨⟨h0.trans he.tail_eq, h1.trans he.head_eq,
    h2 ▸ he.lower_holds.of_memUnchangedOutside_left hf hb.lower_below,
    h3 ▸ he.upper_holds.of_memUnchangedOutside_left hf hb.upper_below,
    h4 ▸ he.cost_holds.of_memUnchangedOutside_left hf hb.cost_below⟩,
    ⟨by have := hb.rec_below; omega, by rw [h2]; have := hb.lower_below; omega,
     by rw [h3]; have := hb.upper_below; omega, by rw [h4]; have := hb.cost_below; omega⟩⟩

/-! ## `BuildSplitInstance`: materialize `HoldsInstance` for `splitCostFlowInstance` -/

namespace BuildSplitInstance

/-- Number of vertices `n` (preserved). -/
abbrev nReg : Fin 29 := 0
/-- Number of terminals `k` (preserved). -/
abbrev kReg : Fin 29 := 1
/-- Number of non-terminals `|ps|` (preserved). -/
abbrev psLen : Fin 29 := 2
/-- Base address of `ps` (preserved). -/
abbrev psAddr : Fin 29 := 3
/-- Base address of `ts` (preserved). -/
abbrev tsAddr : Fin 29 := 4
/-- CSR offset array for `ess` (preserved). -/
abbrev essOff : Fin 29 := 5
/-- CSR target array for `ess` (preserved). -/
abbrev essTgt : Fin 29 := 6
/-- Terminal index table `termIdx` (preserved). -/
abbrev termIdx : Fin 29 := 7
/-- Weight pointer array `wtPtr` (preserved). -/
abbrev wtPtr : Fin 29 := 8
/-- Clamped capacity pointer array `minCapPtr` (preserved). -/
abbrev minCapPtr : Fin 29 := 9
/-- Multiword cost pointer table `costPtr` (preserved). -/
abbrev costPtr : Fin 29 := 10
/-- Address holding `W` (preserved). -/
abbrev wAddr : Fin 29 := 11
/-- Address holding `-W` (preserved). -/
abbrev negWAddr : Fin 29 := 12
/-- Frontier address (advanced by `n + 4 + 5 * I.m`). -/
abbrev fr : Fin 29 := 13
/-- Output: demand pointer array base (`f₀ + 2`). -/
abbrev demBase : Fin 29 := 14
/-- Output: edge record array base (`f₀ + n + 4`). -/
abbrev edgeBase : Fin 29 := 15
/-- Output: `I.n = n + 2`. -/
abbrev numNodes : Fin 29 := 16
/-- Output: `I.m`. -/
abbrev numEdges : Fin 29 := 17
/-- Address holding `0` (`f₀`). -/
abbrev zeroAddr : Fin 29 := 18
/-- Constant `0`. -/
abbrev zero : Fin 29 := 19
/-- Constant `1`. -/
abbrev one : Fin 29 := 20
/-- Outer loop index. -/
abbrev iReg : Fin 29 := 21
/-- Current vertex register. -/
abbrev vReg : Fin 29 := 22
/-- Row offset `v * k`. -/
abbrev vkReg : Fin 29 := 23
/-- Current weight/capacity pointer register. -/
abbrev wReg : Fin 29 := 24
/-- Inner loop index. -/
abbrev eReg : Fin 29 := 25
/-- Inner loop limit. -/
abbrev eEnd : Fin 29 := 26
/-- Scratch register 1. -/
abbrev tmp1 : Fin 29 := 27
/-- Scratch register 2. -/
abbrev tmp2 : Fin 29 := 28

/-- Phase 1: write `[0, 0]` at `f₀` and the `n + 2` demand pointers `[0, …, 0, W, -W]`. -/
@[expose] def demPhase : Code .standard 29 := ram[
  zero ← #0;
  one ← #1;
  zeroAddr ← fr;
  *fr ← zero;
  fr ← fr + one;
  *fr ← zero;
  fr ← fr + one;
  demBase ← fr;
  iReg ← #0;
  while iReg < nReg do [
    *fr ← zeroAddr;
    fr ← fr + one;
    iReg ← iReg + one
  ];
  *fr ← wAddr;
  fr ← fr + one;
  *fr ← negWAddr;
  fr ← fr + one;
  numNodes ← nReg + one;
  numNodes ← numNodes + one;
  edgeBase ← fr;
  numEdges ← #0 ]

/-- Source-arc loop body: emit `[n, ps[i], zeroAddr, wtPtr[ps[i]], zeroAddr]`. -/
@[expose] def srcBody : Code .standard 29 := ram[
  tmp1 ← psAddr + iReg;
  vReg ← *tmp1;
  tmp1 ← wtPtr + vReg;
  wReg ← *tmp1;
  *fr ← nReg;
  fr ← fr + one;
  *fr ← vReg;
  fr ← fr + one;
  *fr ← zeroAddr;
  fr ← fr + one;
  *fr ← wReg;
  fr ← fr + one;
  *fr ← zeroAddr;
  fr ← fr + one;
  numEdges ← numEdges + one;
  iReg ← iReg + one ]

/-- Phase 2: emit all `|ps|` source arcs `(n, v)`. -/
@[expose] def srcPhase : Code .standard 29 := ram[
  iReg ← #0;
  while iReg < psLen do [ ⟪srcBody⟫ ] ]

/-- Middle-arc inner body: emit `[v, t, zeroAddr, wReg, costPtr[v * k + ti]]`. -/
@[expose] def midInner : Code .standard 29 := ram[
  tmp1 ← essTgt + eReg;
  tmp1 ← *tmp1;
  tmp2 ← termIdx + tmp1;
  tmp2 ← *tmp2;
  tmp2 ← vkReg + tmp2;
  tmp2 ← costPtr + tmp2;
  tmp2 ← *tmp2;
  *fr ← vReg;
  fr ← fr + one;
  *fr ← tmp1;
  fr ← fr + one;
  *fr ← zeroAddr;
  fr ← fr + one;
  *fr ← wReg;
  fr ← fr + one;
  *fr ← tmp2;
  fr ← fr + one;
  numEdges ← numEdges + one;
  eReg ← eReg + one ]

/-- Middle-arc outer body: emit all `(v, t)` arcs for `v = ps[i]`, `t ∈ ess v`. -/
@[expose] def midOuter : Code .standard 29 := ram[
  ⟪ram[ tmp1 ← psAddr + iReg; vReg ← *tmp1; vkReg ← vReg * kReg;
        tmp1 ← wtPtr + vReg; wReg ← *tmp1;
        tmp1 ← essOff + iReg; eReg ← *tmp1; tmp1 ← tmp1 + one; eEnd ← *tmp1 ]⟫;
  while eReg < eEnd do [ ⟪midInner⟫ ];
  iReg ← iReg + one ]

/-- Phase 3: emit all `essTotal ps ess` middle arcs `(v, t)`. -/
@[expose] def midPhase : Code .standard 29 := ram[
  iReg ← #0;
  while iReg < psLen do [ ⟪midOuter⟫ ] ]

/-- Sink-arc loop body: emit `[ts[i], n + 1, zeroAddr, minCapPtr[i], zeroAddr]`. -/
@[expose] def sinkBody : Code .standard 29 := ram[
  tmp1 ← tsAddr + iReg;
  vReg ← *tmp1;
  tmp1 ← minCapPtr + iReg;
  wReg ← *tmp1;
  *fr ← vReg;
  fr ← fr + one;
  *fr ← tmp2;
  fr ← fr + one;
  *fr ← zeroAddr;
  fr ← fr + one;
  *fr ← wReg;
  fr ← fr + one;
  *fr ← zeroAddr;
  fr ← fr + one;
  numEdges ← numEdges + one;
  iReg ← iReg + one ]

/-- Phase 4: emit all `k` sink arcs `(t, n + 1)`. -/
@[expose] def sinkPhase : Code .standard 29 := ram[
  tmp2 ← nReg + one;
  iReg ← #0;
  while iReg < kReg do [ ⟪sinkBody⟫ ] ]

/-- Complete `BuildSplitInstance` program. -/
@[expose] def program : Code .standard 29 := ram[
  ⟪demPhase⟫;
  ⟪srcPhase⟫;
  ⟪midPhase⟫;
  ⟪sinkPhase⟫ ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `BuildSplitInstance.program`. -/
structure Spec (x y : Data 29) (n ℓ : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) : Prop where
  /-- `demBase` holds `x.regs fr + 2`. -/
  demBase_eq : y.regs demBase = x.regs fr + 2
  /-- `edgeBase` holds `x.regs fr + n + 4`. -/
  edgeBase_eq : y.regs edgeBase = x.regs fr + n + 4
  /-- `numNodes` holds `n + 2 = I.n`. -/
  numNodes_eq : y.regs numNodes = (splitCostFlowInstance n ps ts caps weight crt ess).n
  /-- `numEdges` holds `I.m`. -/
  numEdges_eq : y.regs numEdges = (splitCostFlowInstance n ps ts caps weight crt ess).m
  /-- Frontier advances by `n + 4 + 5 * I.m`. -/
  fr_eq : y.regs fr = x.regs fr + n + 4 +
    5 * (splitCostFlowInstance n ps ts caps weight crt ess).m
  /-- Memory holds `splitCostFlowInstance` at `(edgeBase, demBase)` in base `2 ^ ℓ`. -/
  holds : HoldsInstance y.mem (y.regs edgeBase) (y.regs demBase) ℓ
    (splitCostFlowInstance n ps ts caps weight crt ess)
  /-- All arrays and pointed numbers of `splitCostFlowInstance` lie below `y.regs fr`. -/
  below : InstanceBelow y.mem (y.regs edgeBase) (y.regs demBase) ℓ (y.regs fr)
    (splitCostFlowInstance n ps ts caps weight crt ess)
  /-- Memory outside `[x.regs fr, y.regs fr)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (y.regs fr)

/-- Fixed caller registers shared across all phases after `demPhase`. -/
private structure Fixed (n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ)
    (ps : List ℕ) (s : Data 29) : Prop where
  n_eq : s.regs nReg = n
  k_eq : s.regs kReg = k
  psLen_eq : s.regs psLen = ps.length
  psAddr_eq : s.regs psAddr = pAddr
  tsAddr_eq : s.regs tsAddr = tAddr
  essOff_eq : s.regs essOff = eOff
  essTgt_eq : s.regs essTgt = eTgt
  termIdx_eq : s.regs termIdx = tIdx
  wtPtr_eq : s.regs wtPtr = wPtr
  minCapPtr_eq : s.regs minCapPtr = mcPtr
  costPtr_eq : s.regs costPtr = cPtr
  wAddr_eq : s.regs wAddr = wa
  negWAddr_eq : s.regs negWAddr = nwa
  demBase_eq : s.regs demBase = f₀ + 2
  edgeBase_eq : s.regs edgeBase = f₀ + n + 4
  numNodes_eq : s.regs numNodes = n + 2
  zeroAddr_eq : s.regs zeroAddr = f₀
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1

/-- Helper: `Fixed` is preserved by setting `fr`, `numEdges`, or any scratch register `r ≥ 21`. -/
private theorem Fixed.of_set {n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps : List ℕ} {s : Data 29}
    (h : Fixed n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps s)
    {r : Fin 29} {v : ℕ} (hr : r = fr ∨ r = numEdges ∨ 21 ≤ r.1) :
    Fixed n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps (s.set r v) :=
  have hne : ∀ q : Fin 29, q.1 < 21 → q ≠ fr → q ≠ numEdges → q ≠ r := fun q h1 h2 h3 heq => by
    subst heq
    rcases hr with rfl | rfl | h4
    · exact h2 rfl
    · exact h3 rfl
    · omega
  ⟨by rw [Data.set_regs, Function.update_of_ne (hne nReg (by decide) (by decide) (by decide))]
      exact h.n_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne kReg (by decide) (by decide) (by decide))]
      exact h.k_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne psLen (by decide) (by decide) (by decide))]
      exact h.psLen_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne psAddr (by decide) (by decide) (by decide))]
      exact h.psAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne tsAddr (by decide) (by decide) (by decide))]
      exact h.tsAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne essOff (by decide) (by decide) (by decide))]
      exact h.essOff_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne essTgt (by decide) (by decide) (by decide))]
      exact h.essTgt_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne termIdx (by decide) (by decide) (by decide))]
      exact h.termIdx_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne wtPtr (by decide) (by decide) (by decide))]
      exact h.wtPtr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne minCapPtr (by decide) (by decide) (by decide))]
      exact h.minCapPtr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne costPtr (by decide) (by decide) (by decide))]
      exact h.costPtr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne wAddr (by decide) (by decide) (by decide))]
      exact h.wAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne negWAddr (by decide) (by decide) (by decide))]
      exact h.negWAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne demBase (by decide) (by decide) (by decide))]
      exact h.demBase_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne edgeBase (by decide) (by decide) (by decide))]
      exact h.edgeBase_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne numNodes (by decide) (by decide) (by decide))]
      exact h.numNodes_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne zeroAddr (by decide) (by decide) (by decide))]
      exact h.zeroAddr_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne zero (by decide) (by decide) (by decide))]
      exact h.zero_eq,
   by rw [Data.set_regs, Function.update_of_ne (hne one (by decide) (by decide) (by decide))]
      exact h.one_eq⟩

/-- Helper: `Fixed` is preserved by writing to memory. -/
private theorem Fixed.of_write {n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps : List ℕ} {s : Data 29}
    (h : Fixed n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps s) (a v : ℕ) :
    Fixed n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps (s.write a v) :=
  ⟨by rw [Data.write_regs]; exact h.n_eq, by rw [Data.write_regs]; exact h.k_eq,
   by rw [Data.write_regs]; exact h.psLen_eq, by rw [Data.write_regs]; exact h.psAddr_eq,
   by rw [Data.write_regs]; exact h.tsAddr_eq, by rw [Data.write_regs]; exact h.essOff_eq,
   by rw [Data.write_regs]; exact h.essTgt_eq, by rw [Data.write_regs]; exact h.termIdx_eq,
   by rw [Data.write_regs]; exact h.wtPtr_eq, by rw [Data.write_regs]; exact h.minCapPtr_eq,
   by rw [Data.write_regs]; exact h.costPtr_eq, by rw [Data.write_regs]; exact h.wAddr_eq,
   by rw [Data.write_regs]; exact h.negWAddr_eq, by rw [Data.write_regs]; exact h.demBase_eq,
   by rw [Data.write_regs]; exact h.edgeBase_eq, by rw [Data.write_regs]; exact h.numNodes_eq,
   by rw [Data.write_regs]; exact h.zeroAddr_eq, by rw [Data.write_regs]; exact h.zero_eq,
   by rw [Data.write_regs]; exact h.one_eq⟩

/-- Invariant during the edge-writing phases (Phases 2–4) when `cnt` edges have been written. -/
private structure EdgeInv (n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ)
    (ps ts caps : List ℕ) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ)
    (m₀ : ℕ → ℕ) (cnt : ℕ) (s : Data 29) : Prop where
  fixed : Fixed n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps s
  numEdges_eq : s.regs numEdges = cnt
  fr_eq : s.regs fr = f₀ + n + 4 + 5 * cnt
  zero_holds : HoldsInt s.mem f₀ ℓ 0
  demands_holds : ∀ v (hv : v < (splitCostFlowInstance n ps ts caps weight crt ess).demand.length),
    HoldsInt s.mem (s.mem (f₀ + 2 + v)) ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).demand[v]'hv)
  demands_below : ∀ v (hv : v < (splitCostFlowInstance n ps ts caps weight crt ess).demand.length),
    s.mem (f₀ + 2 + v) + 2 +
      intDigits ℓ ((splitCostFlowInstance n ps ts caps weight crt ess).demand[v]'hv) ≤ f₀ + 2
  edges_written : ∀ q, q < cnt →
    ∀ (hq : q < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length),
      HoldsEdge s.mem (f₀ + n + 4 + 5 * q) ℓ
        ((splitCostFlowInstance n ps ts caps weight crt ess).edges[q]'hq) ∧
      EdgeBelow s.mem (f₀ + n + 4 + 5 * q) ℓ (f₀ + n + 4 + 5 * cnt)
        ((splitCostFlowInstance n ps ts caps weight crt ess).edges[q]'hq)
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + n + 4 + 5 * cnt)

/-- Loop invariant for the zero-demand loop inside `demPhase`. -/
private structure DemInv (n k ℓ : ℕ) (ps : List ℕ) (x : Data 29) (j : ℕ) (t : Data 29) : Prop where
  n_eq : t.regs nReg = n
  k_eq : t.regs kReg = k
  psLen_eq : t.regs psLen = ps.length
  psAddr_eq : t.regs psAddr = x.regs psAddr
  tsAddr_eq : t.regs tsAddr = x.regs tsAddr
  essOff_eq : t.regs essOff = x.regs essOff
  essTgt_eq : t.regs essTgt = x.regs essTgt
  termIdx_eq : t.regs termIdx = x.regs termIdx
  wtPtr_eq : t.regs wtPtr = x.regs wtPtr
  minCapPtr_eq : t.regs minCapPtr = x.regs minCapPtr
  costPtr_eq : t.regs costPtr = x.regs costPtr
  wAddr_eq : t.regs wAddr = x.regs wAddr
  negWAddr_eq : t.regs negWAddr = x.regs negWAddr
  demBase_eq : t.regs demBase = x.regs fr + 2
  zeroAddr_eq : t.regs zeroAddr = x.regs fr
  zero_eq : t.regs zero = 0
  one_eq : t.regs one = 1
  fr_eq : t.regs fr = x.regs fr + 2 + j
  zero_holds : HoldsInt t.mem (x.regs fr) ℓ 0
  dem_zero : ∀ v < j, t.mem (x.regs fr + 2 + v) = x.regs fr
  frame : MemUnchangedOutside x.mem t.mem (x.regs fr) (x.regs fr + 2 + j)

/-- Helper: one iteration of the demand-zeroing loop in `demPhase`. -/
private theorem demLoop_step {w n k ℓ : ℕ} {ps : List ℕ} {x t : Data 29}
    (hfit : Fits w (x.regs fr + n + 4)) (ht : DemInv n k ℓ ps x (t.regs iReg) t)
    (hlt : t.regs iReg < n) :
    ∃ z, ExecWithin w (ram[ *fr ← zeroAddr; fr ← fr + one; iReg ← iReg + one ] : Code .standard 29)
        t z 3 ∧ DemInv n k ℓ ps x (t.regs iReg + 1) z ∧ z.regs iReg = t.regs iReg + 1 := by
  have hfa : Fits w (x.regs fr + 2 + t.regs iReg + 1) := hfit.of_le (by omega)
  have hfi : Fits w (t.regs iReg + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [ht.fr_eq, ht.zeroAddr_eq, ht.one_eq, hfa, hfi]
  refine ⟨⟨by wram_simp [ht.n_eq], by wram_simp [ht.k_eq], by wram_simp [ht.psLen_eq],
    by wram_simp [ht.psAddr_eq], by wram_simp [ht.tsAddr_eq], by wram_simp [ht.essOff_eq],
    by wram_simp [ht.essTgt_eq], by wram_simp [ht.termIdx_eq], by wram_simp [ht.wtPtr_eq],
    by wram_simp [ht.minCapPtr_eq], by wram_simp [ht.costPtr_eq], by wram_simp [ht.wAddr_eq],
    by wram_simp [ht.negWAddr_eq], by wram_simp [ht.demBase_eq], by wram_simp [ht.zeroAddr_eq],
    by wram_simp [ht.zero_eq], by wram_simp [ht.one_eq], by wram_simp [ht.fr_eq]; omega,
    ?_, ?_, ?_⟩, by wram_simp⟩
  · have hupd : MemUnchangedOutside t.mem (Function.update t.mem (x.regs fr + 2 + t.regs iReg)
        (x.regs fr)) (x.regs fr + 2) (x.regs fr + 2 + t.regs iReg + 1) :=
      (MemUnchangedOutside.refl t.mem _ _).update (by omega) (by omega)
    simpa only [Data.set_mem, Data.write_mem] using
      ht.zero_holds.of_memUnchangedOutside_left hupd (by rw [intDigits_zero])
  · intro v hv; simp only [Data.set_mem, Data.write_mem]
    by_cases hveq : v = t.regs iReg
    · subst hveq; exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]; exact ht.dem_zero v (by omega)
  · wram_simp; exact (ht.frame.mono le_rfl (by omega)).update (by omega) (by omega)

/-- Helper: demand array invariants after writing the source and sink demands at `f₀ + 2 + n` and
`f₀ + 2 + n + 1`. -/
private theorem demPhase_demands {n ℓ : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {x s₁ : Data 29}
    (hW : HoldsNum x.mem (x.regs wAddr) ℓ (ps.map weight).sum)
    (hW_le : x.regs wAddr + (encodeNum ℓ (ps.map weight).sum).length ≤ x.regs fr)
    (hnegW : HoldsInt x.mem (x.regs negWAddr) ℓ (-((ps.map weight).sum : ℤ)))
    (hnegW_le : x.regs negWAddr +
      (MinCostFlow.encodeInt ℓ (-((ps.map weight).sum : ℤ))).length ≤ x.regs fr)
    (h_dem : ∀ v < n, s₁.mem (x.regs fr + 2 + v) = x.regs fr)
    (hz_fin : HoldsInt (Function.update (Function.update s₁.mem (x.regs fr + 2 + n) (x.regs wAddr))
      (x.regs fr + 2 + n + 1) (x.regs negWAddr)) (x.regs fr) ℓ 0)
    (hfrm_fin : MemUnchangedOutside x.mem
      (Function.update (Function.update s₁.mem (x.regs fr + 2 + n) (x.regs wAddr))
        (x.regs fr + 2 + n + 1) (x.regs negWAddr)) (x.regs fr) (x.regs fr + n + 4)) :
    let m' := Function.update (Function.update s₁.mem (x.regs fr + 2 + n) (x.regs wAddr))
      (x.regs fr + 2 + n + 1) (x.regs negWAddr)
    (∀ v (hv : v < (splitCostFlowInstance n ps ts caps weight crt ess).demand.length),
      HoldsInt m' (m' (x.regs fr + 2 + v)) ℓ
        ((splitCostFlowInstance n ps ts caps weight crt ess).demand[v]'hv)) ∧
    (∀ v (hv : v < (splitCostFlowInstance n ps ts caps weight crt ess).demand.length),
      m' (x.regs fr + 2 + v) + 2 +
        intDigits ℓ ((splitCostFlowInstance n ps ts caps weight crt ess).demand[v]'hv) ≤
        x.regs fr + 2) := by
  intro m'
  have hget : ∀ v (hv : v < (splitCostFlowInstance n ps ts caps weight crt ess).demand.length),
      (splitCostFlowInstance n ps ts caps weight crt ess).demand[v]'hv =
        if v = n then ((ps.map weight).sum : ℤ)
        else if v = n + 1 then -((ps.map weight).sum : ℤ) else 0 := fun v hv => by
    simp only [splitCostFlowInstance, List.getElem_map, List.getElem_range]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hvlt : v < n + 2 := by
      simpa only [splitCostFlowInstance, List.length_map, List.length_range] using hv
    rw [hget v hv]
    by_cases hvn : v = n
    · subst hvn
      simp only [↓reduceIte, m', Function.update_of_ne (show x.regs fr + 2 + v ≠
        x.regs fr + 2 + v + 1 by omega), Function.update_self]
      exact ((holdsNum_iff_holdsInt _ _ _ _).mp hW).of_memUnchangedOutside_left hfrm_fin
        (by rw [encodeNum_length] at hW_le; rw [intDigits_natCast]; omega)
    · by_cases hvn1 : v = n + 1
      · subst hvn1
        simp only [hvn, ↓reduceIte, m',
          show x.regs fr + 2 + (n + 1) = x.regs fr + 2 + n + 1 by omega, Function.update_self]
        exact hnegW.of_memUnchangedOutside_left hfrm_fin
          (by rw [encodeInt_length] at hnegW_le; omega)
      · simp only [hvn, hvn1, ↓reduceIte, m']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h_dem v (by omega)]
        exact hz_fin
  · have hvlt : v < n + 2 := by
      simpa only [splitCostFlowInstance, List.length_map, List.length_range] using hv
    rw [hget v hv]
    by_cases hvn : v = n
    · subst hvn
      simp only [↓reduceIte, m', Function.update_of_ne (show x.regs fr + 2 + v ≠
        x.regs fr + 2 + v + 1 by omega), Function.update_self]
      rw [encodeNum_length] at hW_le; rw [intDigits_natCast]; omega
    · by_cases hvn1 : v = n + 1
      · subst hvn1
        simp only [hvn, ↓reduceIte, m',
          show x.regs fr + 2 + (n + 1) = x.regs fr + 2 + n + 1 by omega, Function.update_self]
        rw [encodeInt_length] at hnegW_le; omega
      · simp only [hvn, hvn1, ↓reduceIte, intDigits_zero, m']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h_dem v (by omega)]

/-- Helper: initial `DemInv 0` after the setup prefix of `demPhase`. -/
private theorem demPhase_init_inv {n k ℓ : ℕ} {ps : List ℕ} {x s₀ : Data 29}
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hpsLen : x.regs psLen = ps.length)
    (hs₀ : s₀ = (((((x.set zero 0).set one 1).set zeroAddr (x.regs fr)).write (x.regs fr) 0).set
      fr (x.regs fr + 1) |>.write (x.regs fr + 1) 0 |>.set fr (x.regs fr + 1 + 1) |>.set
      demBase (x.regs fr + 1 + 1) |>.set iReg 0)) :
    DemInv n k ℓ ps x 0 s₀ := by
  rw [hs₀]
  refine ⟨by wram_simp [hn], by wram_simp [hk], by wram_simp [hpsLen], by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, ?_, fun _ hv => by wram_simp at hv, ?_⟩
  · rw [holdsInt_iff]
    refine ⟨by wram_simp [Function.update_of_ne (show x.regs fr ≠ x.regs fr + 1 by omega),
      Function.update_self]; rfl, by wram_simp [intDigits_zero, Function.update_self],
      fun _ hi => by rw [intDigits_zero] at hi; omega⟩
  · wram_simp
    exact ((MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 2)).update
      (by omega) (by omega)).update (by omega) (by omega)

/-- Helper: execute `demPhase` in `5 * n + 20` instructions, establishing `EdgeInv 0`. -/
private theorem demPhase_spec {w n k ℓ : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ}
    {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ} {x : Data 29}
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hpsLen : x.regs psLen = ps.length)
    (hW : HoldsNum x.mem (x.regs wAddr) ℓ (ps.map weight).sum)
    (hW_le : x.regs wAddr + (encodeNum ℓ (ps.map weight).sum).length ≤ x.regs fr)
    (hnegW : HoldsInt x.mem (x.regs negWAddr) ℓ (-((ps.map weight).sum : ℤ)))
    (hnegW_le : x.regs negWAddr +
      (MinCostFlow.encodeInt ℓ (-((ps.map weight).sum : ℤ))).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + n + 4)) :
    ∃ s, ExecWithin w demPhase x s (5 * n + 20) ∧
      EdgeInv n k ℓ (x.regs psAddr) (x.regs tsAddr) (x.regs essOff) (x.regs essTgt)
        (x.regs termIdx) (x.regs wtPtr) (x.regs minCapPtr) (x.regs costPtr)
        (x.regs wAddr) (x.regs negWAddr) (x.regs fr) ps ts caps weight crt ess x.mem 0 s := by
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf_f1 : Fits w (x.regs fr + 1) := hfit.of_le (by omega)
  have hf_f2 : Fits w (x.regs fr + 1 + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold demPhase
  wram_exec [hf1, hf_f1, hf_f2]
  refine WP.name fun s₀ hs₀ => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := n) (T := 3) (x := s₀) (index := iReg)
    (limit := nReg) (body := ram[ *fr ← zeroAddr; fr ← fr + one; iReg ← iReg + one ])
    (DemInv n k ℓ ps x) (fun _ ht => ht.n_eq) (fun _ ht hlt => demLoop_step hfit ht hlt)
    (by rw [hs₀]; wram_simp; exact Nat.zero_le _)
    (by have hi0 : s₀.regs iReg = 0 := by rw [hs₀]; wram_simp
        rw [hi0]; exact demPhase_init_inv hn hk hpsLen hs₀)
  refine WP.of_spec hloop fun s₁ ⟨hs₁, _⟩ => ?_
  have hf_n1 : Fits w (x.regs fr + 2 + n + 1) := hfit.of_le (by omega)
  have hf_n2 : Fits w (x.regs fr + 2 + n + 1 + 1) := hfit.of_le (by omega)
  have hf_nn1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hf_nn2 : Fits w (n + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hs₁.fr_eq, hs₁.wAddr_eq, hs₁.negWAddr_eq, hs₁.n_eq, hs₁.one_eq, hf_n1, hf_n2,
    hf_nn1, hf_nn2]
  have hfrm_fin : MemUnchangedOutside x.mem
      (Function.update (Function.update s₁.mem (x.regs fr + 2 + n) (x.regs wAddr))
        (x.regs fr + 2 + n + 1) (x.regs negWAddr)) (x.regs fr) (x.regs fr + n + 4) :=
    ((hs₁.frame.mono le_rfl (by omega)).update (by omega) (by omega)).update (by omega) (by omega)
  have hfrm_s1 : MemUnchangedOutside s₁.mem
      (Function.update (Function.update s₁.mem (x.regs fr + 2 + n) (x.regs wAddr))
        (x.regs fr + 2 + n + 1) (x.regs negWAddr)) (x.regs fr + 2) (x.regs fr + n + 4) :=
    ((MemUnchangedOutside.refl s₁.mem _ _).update (by omega) (by omega)).update
      (by omega) (by omega)
  have hz_fin := hs₁.zero_holds.of_memUnchangedOutside_left hfrm_s1 (by rw [intDigits_zero])
  obtain ⟨hd_holds, hd_below⟩ := demPhase_demands (ts := ts) (caps := caps) (crt := crt)
    (ess := ess) hW hW_le hnegW hnegW_le hs₁.dem_zero hz_fin hfrm_fin
  exact ⟨⟨by wram_simp [hs₁.n_eq], by wram_simp [hs₁.k_eq], by wram_simp [hs₁.psLen_eq],
      by wram_simp [hs₁.psAddr_eq], by wram_simp [hs₁.tsAddr_eq], by wram_simp [hs₁.essOff_eq],
      by wram_simp [hs₁.essTgt_eq], by wram_simp [hs₁.termIdx_eq], by wram_simp [hs₁.wtPtr_eq],
      by wram_simp [hs₁.minCapPtr_eq], by wram_simp [hs₁.costPtr_eq], by wram_simp [hs₁.wAddr_eq],
      by wram_simp [hs₁.negWAddr_eq], by wram_simp [hs₁.demBase_eq],
      by wram_simp [hs₁.fr_eq]; omega,
      by wram_simp, by wram_simp [hs₁.zeroAddr_eq], by wram_simp [hs₁.zero_eq],
      by wram_simp [hs₁.one_eq]⟩,
    by wram_simp, by wram_simp [hs₁.fr_eq]; omega,
    by simpa only [Data.set_mem, Data.write_mem] using hz_fin,
    fun v hv => by simpa only [Data.set_mem, Data.write_mem] using hd_holds v hv,
    fun v hv => by simpa only [Data.set_mem, Data.write_mem] using hd_below v hv,
    fun _ hq => by omega, by simpa only [Data.set_mem, Data.write_mem] using hfrm_fin⟩

/-- Helper: advance `EdgeInv` by one edge written as 5 consecutive words at `f₀ + n + 4 + 5 * cnt`.
-/
private theorem edgeInv_append {n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ cnt : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s s' : Data 29} {a b pLo pHi pC : ℕ}
    (hs : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ cnt s)
    (hcnt : cnt < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length)
    (hmem : s'.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update s.mem (f₀ + n + 4 + 5 * cnt) a) (f₀ + n + 4 + 5 * cnt + 1) b)
      (f₀ + n + 4 + 5 * cnt + 2) pLo) (f₀ + n + 4 + 5 * cnt + 3) pHi)
      (f₀ + n + 4 + 5 * cnt + 4) pC)
    (hfix : Fixed n k pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps s')
    (hne : s'.regs numEdges = cnt + 1)
    (hfr : s'.regs fr = f₀ + n + 4 + 5 * (cnt + 1))
    (htail : a = ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).tail)
    (hhead : b = ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).head)
    (hlo : HoldsInt s.mem pLo ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).lower)
    (hlo_le : pLo + 2 + intDigits ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).lower ≤
      f₀ + n + 4 + 5 * cnt)
    (hhi : HoldsInt s.mem pHi ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).upper)
    (hhi_le : pHi + 2 + intDigits ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).upper ≤
      f₀ + n + 4 + 5 * cnt)
    (hc : HoldsInt s.mem pC ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).cost)
    (hc_le : pC + 2 + intDigits ℓ
      ((splitCostFlowInstance n ps ts caps weight crt ess).edges[cnt]'hcnt).cost ≤
      f₀ + n + 4 + 5 * cnt) :
    EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (cnt + 1) s' := by
  have hstep : MemUnchangedOutside s.mem s'.mem (f₀ + n + 4 + 5 * cnt)
      (f₀ + n + 4 + 5 * (cnt + 1)) := by
    rw [hmem]
    exact (((((MemUnchangedOutside.refl s.mem _ _).update (by omega) (by omega)).update
      (by omega) (by omega)).update (by omega) (by omega)).update (by omega) (by omega)).update
      (by omega) (by omega)
  have hnew := holdsEdge_after_five_writes (bound := f₀ + n + 4 + 5 * (cnt + 1))
    htail hhead hlo hlo_le hhi hhi_le hc hc_le (by omega)
  refine ⟨hfix, hne, hfr,
    hs.zero_holds.of_memUnchangedOutside_left hstep (by rw [intDigits_zero]; omega),
    fun v hv => ?_, fun v hv => ?_, fun q hq hqlen => ?_,
    hs.frame.trans_adj hstep (by omega) (by omega)⟩
  · have hvlt : v < n + 2 := by
      simpa only [splitCostFlowInstance, List.length_map, List.length_range] using hv
    rw [hstep.eq_of_lt (by omega)]
    exact (hs.demands_holds v hv).of_memUnchangedOutside_left hstep
      (le_trans (hs.demands_below v hv) (by omega))
  · have hvlt : v < n + 2 := by
      simpa only [splitCostFlowInstance, List.length_map, List.length_range] using hv
    rw [hstep.eq_of_lt (by omega)]; exact hs.demands_below v hv
  · by_cases hqc : q = cnt
    · subst hqc; exact hmem ▸ hnew
    · obtain ⟨he, hb⟩ := hs.edges_written q (by omega) hqlen
      exact holdsEdge_frame he hb hstep (by omega)

/-- One iteration of `srcBody`: write source arc `(n, ps[i], weight ps[i], 0)` in `16` steps. -/
private theorem srcBody_step {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {t : Data 29} (hvalid : SplitCostNetValid n ps ts caps ess)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hps_le : pAddr + ps.length ≤ f₀)
    (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    (ht : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (t.regs iReg) t)
    (hlt : t.regs iReg < ps.length) :
    ∃ z, ExecWithin w srcBody t z 16 ∧
      EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ (t.regs iReg + 1) z ∧ z.regs iReg = t.regs iReg + 1 := by
  have hm_eq := splitCostFlowInstance_m (n := n) (ps := ps) (ts := ts) (caps := caps)
    (weight := weight) (crt := crt) (ess := ess) hvalid.caps_length
  have hv_lt : ps[t.regs iReg] < n := hvalid.ps_lt _ (List.getElem_mem hlt)
  have hwt_v := hwt.at_mem ps[t.regs iReg] (List.getElem_mem hlt) hv_lt
  have hp_rd : t.mem (pAddr + t.regs iReg) = ps[t.regs iReg] := by
    rw [ht.frame.eq_of_lt (by omega)]; exact hess.ps_holds.get _ hlt
  have hw_rd : t.mem (wPtr + ps[t.regs iReg]) = m₀ (wPtr + ps[t.regs iReg]) :=
    ht.frame.eq_of_lt (lt_of_lt_of_le (by omega) hwt.arr_le)
  have he_lt : t.regs iReg < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length := by
    dsimp only [MinCostFlow.Instance.m] at hm_eq; omega
  have hEdge := splitCost_src_edge_at (n := n) (ts := ts) (caps := caps) (weight := weight)
    (crt := crt) (ess := ess) hlt he_lt
  have hwt_t : HoldsInt t.mem (m₀ (wPtr + ps[t.regs iReg])) ℓ (weight ps[t.regs iReg] : ℤ) :=
    ((holdsNum_iff_holdsInt _ _ _ _).mp hwt_v.left).of_memUnchangedOutside_left ht.frame
      (by have := hwt_v.right; rw [encodeNum_length] at this; rw [intDigits_natCast]; omega)
  have hf1 : Fits w (pAddr + t.regs iReg) := hfit.of_le (by omega)
  have hf2 : Fits w (wPtr + ps[t.regs iReg]) := hfit.of_le (by have := hwt.arr_le; omega)
  have hfb1 : Fits w (f₀ + n + 4 + 5 * t.regs iReg + 1) := hfit.of_le (by omega)
  have hfb2 : Fits w (f₀ + n + 4 + 5 * t.regs iReg + 1 + 1) := hfit.of_le (by omega)
  have hfb3 : Fits w (f₀ + n + 4 + 5 * t.regs iReg + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfb4 : Fits w (f₀ + n + 4 + 5 * t.regs iReg + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfb5 : Fits w (f₀ + n + 4 + 5 * t.regs iReg + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfi1 : Fits w (t.regs iReg + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold srcBody
  wram_exec [ht.fixed.psAddr_eq, ht.fixed.wtPtr_eq, ht.fixed.n_eq, ht.fixed.zeroAddr_eq,
    ht.fixed.one_eq, ht.fr_eq, ht.numEdges_eq, hp_rd, hw_rd,
    hf1, hf2, hfb1, hfb2, hfb3, hfb4, hfb5, hfi1]
  refine ⟨edgeInv_append ht he_lt (by simp only [Data.set_mem, Data.write_mem]; rfl)
    (by repeat (first | exact ht.fixed | refine Fixed.of_set ?_ (by decide) |
        refine Fixed.of_write ?_ _ _))
    (by wram_simp) (by wram_simp; omega) (by rw [hEdge]; rfl) (by rw [hEdge]; rfl)
    (by rw [hEdge]; exact ht.zero_holds)
    (by rw [hEdge]; dsimp only [arc]; rw [intDigits_zero]; omega)
    (by rw [hEdge]; exact hwt_t)
    (by rw [hEdge]; dsimp only [arc]; have := hwt_v.right; rw [encodeNum_length] at this
        rw [intDigits_natCast]; omega)
    (by rw [hEdge]; exact ht.zero_holds)
    (by rw [hEdge]; dsimp only [arc]; rw [intDigits_zero]; omega), by wram_simp⟩

/-- Phase 2 (`srcPhase`) writes all `ps.length` source arcs in `18 * ps.length + 3` steps. -/
private theorem srcPhase_spec {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s : Data 29}
    (hvalid : SplitCostNetValid n ps ts caps ess)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hps_le : pAddr + ps.length ≤ f₀)
    (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    (hs : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ 0 s) :
    ∃ z, ExecWithin w srcPhase s z (18 * ps.length + 3) ∧
      EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ ps.length z := by
  refine WP.exists_execWithin ?_
  unfold srcPhase
  wram_exec
  refine WP.name fun s₀ hs₀ => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := ps.length) (T := 16) (x := s₀)
    (index := iReg) (limit := psLen) (body := srcBody)
    (EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀) (fun _ ht => ht.fixed.psLen_eq)
    (fun _ ht hlt => srcBody_step hvalid hess hps_le hwt hfit ht hlt)
    (by rw [hs₀]; wram_simp; exact Nat.zero_le _)
    (by rw [hs₀]; exact ⟨hs.fixed.of_set (by decide), by wram_simp [hs.numEdges_eq],
        by wram_simp [hs.fr_eq], hs.zero_holds, hs.demands_holds, hs.demands_below,
        hs.edges_written, hs.frame⟩)
  refine WP.of_spec hloop fun z ⟨hz, _⟩ => ?_
  have hs0_i : s₀.regs iReg = 0 := by rw [hs₀]; wram_simp
  exact ⟨by rw [hs0_i, Nat.sub_zero]; omega, hz⟩

/-- Inner loop invariant for `midPhase` at outer index `i` and CSR edge index `e`. -/
private structure MidInnerInv (n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i : ℕ)
    (ps ts caps : List ℕ) (hi : i < ps.length) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ)
    (ess : ℕ → List ℕ) (m₀ : ℕ → ℕ) (e : ℕ) (s : Data 29) : Prop where
  edge : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
    weight crt ess m₀ (ps.length + e) s
  i_eq : s.regs iReg = i
  v_eq : s.regs vReg = ps[i]'hi
  vk_eq : s.regs vkReg = ps[i]'hi * k
  w_eq : s.regs wReg = m₀ (wPtr + ps[i]'hi)
  eEnd_eq : s.regs eEnd = essOffset ps ess (i + 1)
  e_ge : essOffset ps ess i ≤ e

/-- Bundled reads and `HoldsInt` facts for one iteration of `midInner`. -/
private structure MidLookup (n k ℓ eTgt tIdx wPtr cPtr f₀ i e : ℕ)
    (ps ts caps : List ℕ) (hi : i < ps.length) (weight : ℕ → ℕ) (crt : ℕ → ℕ → ℕ)
    (ess : ℕ → List ℕ) (m₀ : ℕ → ℕ) (s : Data 29) : Prop where
  r_lt : e - essOffset ps ess i < (ess ps[i]).length
  e_lt_tot : e < essTotal ps ess
  e_lt_m : ps.length + e < (splitCostFlowInstance n ps ts caps weight crt ess).edges.length
  t_lt : (ess ps[i])[e - essOffset ps ess i]'r_lt < n
  vk_lt : ps[i] * k + ts.idxOf ((ess ps[i])[e - essOffset ps ess i]'r_lt) < n * k
  edge_eq : (splitCostFlowInstance n ps ts caps weight crt ess).edges[ps.length + e]'e_lt_m =
    arc ps[i] ((ess ps[i])[e - essOffset ps ess i]'r_lt) (weight ps[i])
      (crt ps[i] ((ess ps[i])[e - essOffset ps ess i]'r_lt))
  t_rd : s.mem (eTgt + e) = (ess ps[i])[e - essOffset ps ess i]'r_lt
  ti_rd : s.mem (tIdx + (ess ps[i])[e - essOffset ps ess i]'r_lt) =
    ts.idxOf ((ess ps[i])[e - essOffset ps ess i]'r_lt)
  cp_rd : s.mem (cPtr + (ps[i] * k + ts.idxOf ((ess ps[i])[e - essOffset ps ess i]'r_lt))) =
    m₀ (cPtr + ps[i] * k + ts.idxOf ((ess ps[i])[e - essOffset ps ess i]'r_lt))
  wt_holds : HoldsInt s.mem (m₀ (wPtr + ps[i])) ℓ (weight ps[i] : ℤ)
  wt_end_le : m₀ (wPtr + ps[i]) + (encodeNum ℓ (weight ps[i])).length ≤ f₀
  cost_holds : HoldsInt s.mem
    (m₀ (cPtr + ps[i] * k + ts.idxOf ((ess ps[i])[e - essOffset ps ess i]'r_lt))) ℓ
    (crt ps[i] ((ess ps[i])[e - essOffset ps ess i]'r_lt) : ℤ)
  cost_end_le : m₀ (cPtr + ps[i] * k + ts.idxOf ((ess ps[i])[e - essOffset ps ess i]'r_lt)) +
    (encodeNum ℓ (crt ps[i] ((ess ps[i])[e - essOffset ps ess i]'r_lt))).length ≤ f₀

/-- Helper: derive `MidLookup` from `MidInnerInv`. -/
private theorem mk_midLookup {n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i : ℕ}
    {ps ts caps : List ℕ} {hi : i < ps.length} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {m₀ : ℕ → ℕ} {s : Data 29}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hcosts : HoldsMultiCosts m₀ cPtr n k ℓ f₀ ps ts ess crt)
    (hs : MidInnerInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i ps ts caps hi
      weight crt ess m₀ (s.regs eReg) s)
    (hlt : s.regs eReg < essOffset ps ess (i + 1)) :
    MidLookup n k ℓ eTgt tIdx wPtr cPtr f₀ i (s.regs eReg) ps ts caps hi weight crt ess m₀ s := by
  have hsucc := essOffset_succ (ess := ess) hi
  have hr : s.regs eReg - essOffset ps ess i < (ess ps[i]).length := by have := hs.e_ge; omega
  have he_eq : s.regs eReg = essOffset ps ess i + (s.regs eReg - essOffset ps ess i) := by
    have := hs.e_ge; omega
  have he_tot : s.regs eReg < essTotal ps ess :=
    lt_of_lt_of_le hlt (essOffset_le_essTotal ps ess (i + 1))
  have hm_eq := splitCostFlowInstance_m (n := n) (ps := ps) (ts := ts) (caps := caps)
    (weight := weight) (crt := crt) (ess := ess) hvalid.caps_length
  have he_m : ps.length + s.regs eReg <
      (splitCostFlowInstance n ps ts caps weight crt ess).edges.length := by
    dsimp only [MinCostFlow.Instance.m] at hm_eq
    have : essTotal ps ess = (ps.map fun v => (ess v).length).sum := rfl; omega
  have hv_mem : ps[i] ∈ ps := List.getElem_mem hi
  have hv_lt : ps[i] < n := hvalid.ps_lt ps[i] hv_mem
  have ht_ess : (ess ps[i])[s.regs eReg - essOffset ps ess i]'hr ∈ ess ps[i] := List.getElem_mem hr
  have ht_ts : (ess ps[i])[s.regs eReg - essOffset ps ess i]'hr ∈ ts :=
    hvalid.ess_subset ps[i] hv_mem _ ht_ess
  have ht_lt : (ess ps[i])[s.regs eReg - essOffset ps ess i]'hr < n := hvalid.ts_lt _ ht_ts
  have hti_lt_ts : ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'hr) < ts.length :=
    List.idxOf_lt_length_of_mem ht_ts
  have hti_lt : ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'hr) < k :=
    hk_eq ▸ hti_lt_ts
  have hts_ti : ts[ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'hr)]'hti_lt_ts =
      (ess ps[i])[s.regs eReg - essOffset ps ess i]'hr := List.getElem_idxOf hti_lt_ts
  have hvk_lt : ps[i] * k + ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'hr) < n * k :=
    mul_add_lt_mul hv_lt hti_lt
  have hwt_v := hwt.at_mem ps[i] hv_mem hv_lt
  have hcost_v := hcosts.at_ess ps[i] hv_mem hv_lt _ hti_lt_ts hti_lt (hts_ti.symm ▸ ht_ess)
  rw [hts_ti] at hcost_v
  refine ⟨hr, he_tot, he_m, ht_lt, hvk_lt, ?_, ?_, ?_, ?_,
    ((holdsNum_iff_holdsInt _ _ _ _).mp hwt_v.left).of_memUnchangedOutside_left hs.edge.frame
      (by have := hwt_v.right; rw [encodeNum_length] at this; rw [intDigits_natCast]; omega),
    hwt_v.right,
    ((holdsNum_iff_holdsInt _ _ _ _).mp hcost_v.left).of_memUnchangedOutside_left hs.edge.frame
      (by have := hcost_v.right; rw [encodeNum_length] at this; rw [intDigits_natCast]; omega),
    hcost_v.right⟩
  · have h1 := (splitCost_middle_edge_at (n := n) (ts := ts) (caps := caps) (weight := weight)
      (crt := crt) (ess := ess) hi hr).right
    have hidx : ps.length + essOffset ps ess i + (s.regs eReg - essOffset ps ess i) =
        ps.length + s.regs eReg := by omega
    simpa only [hidx] using h1 (by omega)
  · rw [hs.edge.frame.eq_of_lt (by omega)]; conv_lhs => rw [he_eq]; exact hess.target_at hi hr
  · rw [hs.edge.frame.eq_of_lt (by omega)]; exact htidx.at_mem hvalid.ts_lt ht_ts
  · have ha := hcosts.arr_le; rw [← Nat.add_assoc, hs.edge.frame.eq_of_lt (by omega)]

/-- One iteration of `midInner` takes `19` instructions. -/
private theorem midInner_spec {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i : ℕ}
    {ps ts caps : List ℕ} {hi : i < ps.length} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} {m₀ : ℕ → ℕ}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hcosts : HoldsMultiCosts m₀ cPtr n k ℓ f₀ ps ts ess crt)
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    {s : Data 29}
    (hs : MidInnerInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i ps ts caps hi
      weight crt ess m₀ (s.regs eReg) s)
    (hlt : s.regs eReg < essOffset ps ess (i + 1)) :
    ∃ z, ExecWithin w midInner s z 19 ∧
      MidInnerInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i ps ts caps hi
        weight crt ess m₀ (s.regs eReg + 1) z ∧
      z.regs eReg = s.regs eReg + 1 := by
  have lk := mk_midLookup hvalid hk_eq hess hess_tgt_le htidx htidx_le hwt hcosts hs hlt
  have he_m' : ps.length + s.regs eReg < (splitCostFlowInstance n ps ts caps weight crt ess).m :=
    lk.e_lt_m
  have hf1 : Fits w (eTgt + s.regs eReg) := hfit.of_le (by have := lk.e_lt_tot; omega)
  have hf2 : Fits w (tIdx + (ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt) :=
    hfit.of_le (by have := lk.t_lt; omega)
  have hf3 : Fits w (ps[i] * k +
      ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt)) :=
    hfit.of_le (by have := hcosts.arr_le; have := lk.vk_lt; omega)
  have hf4 : Fits w (cPtr + (ps[i] * k +
      ts.idxOf ((ess ps[i])[s.regs eReg - essOffset ps ess i]'lk.r_lt))) :=
    hfit.of_le (by have := hcosts.arr_le; have := lk.vk_lt; omega)
  have hfb1 : Fits w (f₀ + n + 4 + 5 * (ps.length + s.regs eReg) + 1) := hfit.of_le (by omega)
  have hfb2 : Fits w (f₀ + n + 4 + 5 * (ps.length + s.regs eReg) + 1 + 1) := hfit.of_le (by omega)
  have hfb3 : Fits w (f₀ + n + 4 + 5 * (ps.length + s.regs eReg) + 1 + 1 + 1) :=
    hfit.of_le (by omega)
  have hfb4 : Fits w (f₀ + n + 4 + 5 * (ps.length + s.regs eReg) + 1 + 1 + 1 + 1) :=
    hfit.of_le (by omega)
  have hfb5 : Fits w (f₀ + n + 4 + 5 * (ps.length + s.regs eReg) + 1 + 1 + 1 + 1 + 1) :=
    hfit.of_le (by omega)
  have hfne : Fits w (ps.length + s.regs eReg + 1) := hfit.of_le (by omega)
  have hfe1 : Fits w (s.regs eReg + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold midInner
  wram_exec [hs.edge.fixed.essTgt_eq, hs.edge.fixed.termIdx_eq, hs.edge.fixed.zeroAddr_eq,
    hs.edge.fixed.costPtr_eq, hs.edge.fixed.one_eq, hs.edge.fr_eq, hs.edge.numEdges_eq,
    hs.v_eq, hs.vk_eq, hs.w_eq, lk.t_rd, lk.ti_rd, lk.cp_rd,
    hf1, hf2, hf3, hf4, hfb1, hfb2, hfb3, hfb4, hfb5, hfne, hfe1]
  refine ⟨⟨?_, by wram_simp [hs.i_eq], by wram_simp [hs.v_eq], by wram_simp [hs.vk_eq],
    by wram_simp [hs.w_eq], by wram_simp [hs.eEnd_eq], by have := hs.e_ge; omega⟩, by wram_simp⟩
  rw [← Nat.add_assoc]
  exact edgeInv_append hs.edge lk.e_lt_m (by simp only [Data.set_mem, Data.write_mem]; rfl)
    (by repeat (first | exact hs.edge.fixed | refine Fixed.of_set ?_ (by decide) |
        refine Fixed.of_write ?_ _ _))
    (by wram_simp) (by wram_simp; omega) (by rw [lk.edge_eq]; rfl) (by rw [lk.edge_eq]; rfl)
    (by rw [lk.edge_eq]; exact hs.edge.zero_holds)
    (by rw [lk.edge_eq]; dsimp only [arc]; rw [intDigits_zero]; omega)
    (by rw [lk.edge_eq]; exact lk.wt_holds)
    (by rw [lk.edge_eq]; dsimp only [arc]; have := lk.wt_end_le; rw [encodeNum_length] at this
        rw [intDigits_natCast]; omega)
    (by rw [lk.edge_eq]; exact lk.cost_holds)
    (by rw [lk.edge_eq]; dsimp only [arc]; have := lk.cost_end_le; rw [encodeNum_length] at this
        rw [intDigits_natCast]; omega)

/-- Setup step of `midOuter`: load `v`, `vk`, `w`, `e`, and `eEnd` and enter `MidInnerInv`. -/
private theorem midOuter_setup {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {t : Data 29} (hi : i < ps.length)
    (ht : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essOffset ps ess i) t)
    (hi_eq : t.regs iReg = i) (hv_rd : t.mem (pAddr + i) = ps[i])
    (hw_rd : t.mem (wPtr + ps[i]) = m₀ (wPtr + ps[i]))
    (he0_rd : t.mem (eOff + i) = essOffset ps ess i)
    (he1_rd : t.mem (eOff + i + 1) = essOffset ps ess (i + 1))
    (hf1 : Fits w (pAddr + i)) (hf2 : Fits w (ps[i] * k)) (hf3 : Fits w (wPtr + ps[i]))
    (hf4 : Fits w (eOff + i + 1)) :
    ∃ t₁, ExecWithin w
      (ram[ tmp1 ← psAddr + iReg; vReg ← *tmp1; vkReg ← vReg * kReg;
            tmp1 ← wtPtr + vReg; wReg ← *tmp1;
            tmp1 ← essOff + iReg; eReg ← *tmp1; tmp1 ← tmp1 + one; eEnd ← *tmp1 ] :
        Code .standard 29) t t₁ 9 ∧
      MidInnerInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i ps ts caps hi
        weight crt ess m₀ (essOffset ps ess i) t₁ ∧ t₁.regs eReg = essOffset ps ess i := by
  have hf_e0 : Fits w (eOff + i) := hf4.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [ht.fixed.psAddr_eq, ht.fixed.k_eq, ht.fixed.wtPtr_eq, ht.fixed.essOff_eq,
    ht.fixed.one_eq, hi_eq, hv_rd, hw_rd, he0_rd, he1_rd, hf1, hf2, hf3, hf_e0, hf4]
  exact ⟨⟨⟨by repeat (first | exact ht.fixed | refine Fixed.of_set ?_ (by decide)),
    by wram_simp [ht.numEdges_eq], by wram_simp [ht.fr_eq], ht.zero_holds, ht.demands_holds,
    ht.demands_below, ht.edges_written, ht.frame⟩,
    by wram_simp [hi_eq], by wram_simp, by wram_simp, by wram_simp, by wram_simp, le_rfl⟩,
    by wram_simp⟩

/-- One iteration of `midOuter` writes all middle arcs leaving `ps[i]` in `21 * k + 12` steps. -/
private theorem midOuter_step {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {t : Data 29} (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hps_le : pAddr + ps.length ≤ f₀)
    (hess_off_le : eOff + (ps.length + 1) ≤ f₀) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hcosts : HoldsMultiCosts m₀ cPtr n k ℓ f₀ ps ts ess crt)
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    (ht : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essOffset ps ess (t.regs iReg)) t)
    (hlt : t.regs iReg < ps.length) :
    ∃ z, ExecWithin w midOuter t z (21 * k + 12) ∧
      EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ (ps.length + essOffset ps ess (t.regs iReg + 1)) z ∧
      z.regs iReg = t.regs iReg + 1 := by
  set i := t.regs iReg with hi_def
  have hv_lt : ps[i] < n := hvalid.ps_lt ps[i] (List.getElem_mem hlt)
  have hv_rd : t.mem (pAddr + i) = ps[i] := by
    rw [ht.frame.eq_of_lt (by omega)]; exact hess.ps_holds.get i hlt
  have hw_rd : t.mem (wPtr + ps[i]) = m₀ (wPtr + ps[i]) :=
    ht.frame.eq_of_lt (lt_of_lt_of_le (by omega) hwt.arr_le)
  have he0_rd : t.mem (eOff + i) = essOffset ps ess i := by
    rw [ht.frame.eq_of_lt (by omega)]; exact hess.offs i (by omega)
  have he1_rd : t.mem (eOff + i + 1) = essOffset ps ess (i + 1) := by
    rw [ht.frame.eq_of_lt (by omega), Nat.add_assoc]; exact hess.offs (i + 1) (by omega)
  have hvk_le : ps[i] * k ≤ n * k := Nat.mul_le_mul_right k hv_lt.le
  obtain ⟨t₁, ht1, hinv1, he1⟩ := midOuter_setup hlt ht hi_def.symm hv_rd hw_rd he0_rd he1_rd
    (hfit.of_le (by omega)) (hfit.of_le (by have := hcosts.arr_le; omega))
    (hfit.of_le (by have := hwt.arr_le; omega)) (hfit.of_le (by omega))
  have hsucc := essOffset_succ (ess := ess) hlt
  obtain ⟨t₂, ht2, hinv2, _⟩ := ExecWithin.loop_count (w := w) (N := essOffset ps ess (i + 1))
    (T := 19) (x := t₁) (index := eReg) (limit := eEnd) (body := midInner)
    (MidInnerInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ i ps ts caps hlt
      weight crt ess m₀) (fun _ hu => hu.eEnd_eq)
    (fun _ hu hlt' => midInner_spec hvalid hk_eq hess hess_tgt_le htidx htidx_le hwt hcosts
      hfit hu hlt') (by rw [he1]; omega) (he1 ▸ hinv1)
  have hp3 : ∃ z, ExecWithin w (ram[ iReg ← iReg + one ] : Code .standard 29) t₂ z 1 ∧
      EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ (ps.length + essOffset ps ess (i + 1)) z ∧ z.regs iReg = i + 1 := by
    have hfi : Fits w (i + 1) := hfit.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hinv2.i_eq, hinv2.edge.fixed.one_eq, hfi]
    exact ⟨⟨hinv2.edge.fixed.of_set (by decide), by wram_simp [hinv2.edge.numEdges_eq],
      by wram_simp [hinv2.edge.fr_eq], hinv2.edge.zero_holds, hinv2.edge.demands_holds,
      hinv2.edge.demands_below, hinv2.edge.edges_written, hinv2.edge.frame⟩, by wram_simp⟩
  obtain ⟨z, hz, hedge_z, hi_next⟩ := hp3
  have hess_le_k : (ess ps[i]).length ≤ k := by
    rw [← hk_eq]
    have hcard : (ess ps[i]).toFinset.card ≤ ts.toFinset.card :=
      Finset.card_le_card fun u hu => List.mem_toFinset.mpr
        (hvalid.ess_subset ps[i] (List.getElem_mem hlt) u (List.mem_toFinset.mp hu))
    rwa [List.toFinset_card_of_nodup (hvalid.ess_nodup ps[i] (List.getElem_mem hlt)),
      List.toFinset_card_of_nodup hvalid.ts_nodup] at hcard
  have hdiff : essOffset ps ess (i + 1) - t₁.regs eReg ≤ k := by rw [he1]; omega
  exact ⟨z, (ht1.seq (ht2.seq hz)).mono (by omega), hedge_z, hi_next⟩

/-- Phase 3 (`midPhase`) writes all `essTotal ps ess` middle arcs in
`(21 * k + 14) * ps.length + 3` steps. -/
private theorem midPhase_spec {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s : Data 29}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hps_le : pAddr + ps.length ≤ f₀)
    (hess_off_le : eOff + (ps.length + 1) ≤ f₀) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hwt : HoldsWtPtrs m₀ wPtr n ℓ f₀ ps weight)
    (hcosts : HoldsMultiCosts m₀ cPtr n k ℓ f₀ ps ts ess crt)
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    (hs : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ ps.length s) :
    ∃ z, ExecWithin w midPhase s z ((21 * k + 14) * ps.length + 3) ∧
      EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ (ps.length + essTotal ps ess) z := by
  refine WP.exists_execWithin ?_
  unfold midPhase
  wram_exec
  refine WP.name fun s₀ hs₀ => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := ps.length) (T := 21 * k + 12) (x := s₀)
    (index := iReg) (limit := psLen) (body := midOuter)
    (fun i t => EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essOffset ps ess i) t) (fun _ ht => ht.fixed.psLen_eq)
    (fun _ ht hlt => midOuter_step hvalid hk_eq hess hps_le hess_off_le hess_tgt_le htidx htidx_le
      hwt hcosts hfit ht hlt)
    (by rw [hs₀]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs₀]
      have h0 : ps.length + essOffset ps ess 0 = ps.length := by rw [essOffset_zero, Nat.add_zero]
      rw [show (s.set iReg 0).regs iReg = 0 from by wram_simp, h0]
      exact ⟨hs.fixed.of_set (by decide), by wram_simp [hs.numEdges_eq], by wram_simp [hs.fr_eq],
        hs.zero_holds, hs.demands_holds, hs.demands_below, hs.edges_written, hs.frame⟩)
  refine WP.of_spec hloop fun z ⟨hz, _⟩ => ?_
  have hs0_i : s₀.regs iReg = 0 := by rw [hs₀]; wram_simp
  have hT : (ps.length - s₀.regs iReg) * (21 * k + 12 + 2) + 2 + 1 ≤
      (21 * k + 14) * ps.length + 3 := by
    have h14 : 21 * k + 12 + 2 = 21 * k + 14 := by omega
    rw [hs0_i, Nat.sub_zero, h14, Nat.mul_comm ps.length]
  rw [essOffset_length] at hz
  exact ⟨hT, hz⟩

/-- Helper: bundled reads and capacity bounds for one iteration of `sinkBody`. -/
private theorem sinkBody_lookup {n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {t : Data 29} (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hts : Block.HoldsList tAddr ts m₀) (hts_le : tAddr + k ≤ f₀)
    (hminCap : HoldsCapPtrs m₀ mcPtr ℓ f₀ (caps.map fun c => min c (ps.map weight).sum))
    (ht : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essTotal ps ess + t.regs iReg) t)
    (hlt : t.regs iReg < k) :
    ∃ (hi_ts : t.regs iReg < ts.length)
      (he_lt : ps.length + essTotal ps ess + t.regs iReg <
        (splitCostFlowInstance n ps ts caps weight crt ess).edges.length),
      (splitCostFlowInstance n ps ts caps weight crt ess).m = ps.length + essTotal ps ess + k ∧
      t.mem (tAddr + t.regs iReg) = ts[t.regs iReg]'hi_ts ∧
      t.mem (mcPtr + t.regs iReg) = m₀ (mcPtr + t.regs iReg) ∧
      (splitCostFlowInstance n ps ts caps weight crt ess).edges[
        ps.length + essTotal ps ess + t.regs iReg]'he_lt =
        arc (ts[t.regs iReg]'hi_ts) (n + 1)
          (min (caps[t.regs iReg]'(hvalid.caps_length.symm ▸ hi_ts)) (ps.map weight).sum) 0 ∧
      HoldsInt t.mem (m₀ (mcPtr + t.regs iReg)) ℓ
        ((min (caps[t.regs iReg]'(hvalid.caps_length.symm ▸ hi_ts)) (ps.map weight).sum : ℕ) : ℤ) ∧
      m₀ (mcPtr + t.regs iReg) +
        (encodeNum ℓ (min (caps[t.regs iReg]'(hvalid.caps_length.symm ▸ hi_ts))
          (ps.map weight).sum)).length ≤ f₀ := by
  have hm_eq : (splitCostFlowInstance n ps ts caps weight crt ess).m =
      ps.length + essTotal ps ess + k := by
    have h1 := splitCostFlowInstance_m (n := n) (ps := ps) (ts := ts) (caps := caps)
      (weight := weight) (crt := crt) (ess := ess) hvalid.caps_length
    rw [hk_eq] at h1; exact h1
  have hi_ts : t.regs iReg < ts.length := hk_eq.symm ▸ hlt
  have hi_mc : t.regs iReg < (caps.map fun c => min c (ps.map weight).sum).length := by
    rw [List.length_map, hvalid.caps_length, hk_eq]; exact hlt
  have hmc_i := hminCap.at_idx (t.regs iReg) hi_mc
  rw [List.getElem_map] at hmc_i
  have he_lt : ps.length + essTotal ps ess + t.regs iReg <
      (splitCostFlowInstance n ps ts caps weight crt ess).edges.length := by
    dsimp only [MinCostFlow.Instance.m] at hm_eq; omega
  refine ⟨hi_ts, he_lt, hm_eq, ?_, ?_,
    splitCost_sink_edge_at (n := n) (ps := ps) (weight := weight) (crt := crt)
      (ess := ess) hvalid.caps_length hi_ts he_lt, ?_, hmc_i.right⟩
  · rw [ht.frame.eq_of_lt (by omega)]; exact hts.get _ hi_ts
  · exact ht.frame.eq_of_lt (lt_of_lt_of_le (by have := hminCap.arr_le; omega) le_rfl)
  · exact ((holdsNum_iff_holdsInt _ _ _ _).mp hmc_i.left).of_memUnchangedOutside_left ht.frame
      (by have := hmc_i.right; rw [encodeNum_length] at this; rw [intDigits_natCast]; omega)

/-- One iteration of `sinkBody`: write sink arc `(ts[i], n + 1, min caps[i] W, 0)` in `16` steps. -/
private theorem sinkBody_step {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {t : Data 29} (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hts : Block.HoldsList tAddr ts m₀) (hts_le : tAddr + k ≤ f₀)
    (hminCap : HoldsCapPtrs m₀ mcPtr ℓ f₀ (caps.map fun c => min c (ps.map weight).sum))
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    (ht : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essTotal ps ess + t.regs iReg) t)
    (htmp2 : t.regs tmp2 = n + 1) (hlt : t.regs iReg < k) :
    ∃ z, ExecWithin w sinkBody t z 16 ∧
      (EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ (ps.length + essTotal ps ess + (t.regs iReg + 1)) z ∧
        z.regs tmp2 = n + 1) ∧ z.regs iReg = t.regs iReg + 1 := by
  obtain ⟨hi_ts, he_lt, hm_eq, ht_rd, hmc_rd, hEdge, hmc_t, hmc_end⟩ :=
    sinkBody_lookup hvalid hk_eq hts hts_le hminCap ht hlt
  have hf1 : Fits w (tAddr + t.regs iReg) := hfit.of_le (by omega)
  have hf2 : Fits w (mcPtr + t.regs iReg) := by
    have := hminCap.arr_le; rw [List.length_map, hvalid.caps_length, hk_eq] at this
    exact hfit.of_le (by omega)
  have hfb5 : Fits w (f₀ + n + 4 + 5 * (ps.length + essTotal ps ess + t.regs iReg) + 1 + 1 + 1 + 1 +
      1) := hfit.of_le (by omega)
  have hfb4 := hfb5.of_le (Nat.le_succ _)
  have hfb3 := hfb4.of_le (Nat.le_succ _)
  have hfb2 := hfb3.of_le (Nat.le_succ _)
  have hfb1 := hfb2.of_le (Nat.le_succ _)
  have hfne : Fits w (ps.length + essTotal ps ess + t.regs iReg + 1) := hfit.of_le (by omega)
  have hfi1 : Fits w (t.regs iReg + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold sinkBody
  wram_exec [ht.fixed.tsAddr_eq, ht.fixed.minCapPtr_eq, ht.fixed.zeroAddr_eq, ht.fixed.one_eq,
    ht.fr_eq, ht.numEdges_eq, htmp2, ht_rd, hmc_rd,
    hf1, hf2, hfb1, hfb2, hfb3, hfb4, hfb5, hfne, hfi1]
  refine ⟨⟨?_, by wram_simp [htmp2]⟩, by wram_simp⟩
  rw [← Nat.add_assoc]
  exact edgeInv_append ht he_lt (by simp only [Data.set_mem, Data.write_mem]; rfl)
    (by repeat (first | exact ht.fixed | refine Fixed.of_set ?_ (by decide) |
        refine Fixed.of_write ?_ _ _))
    (by wram_simp) (by wram_simp; omega) (by rw [hEdge]; rfl) (by rw [hEdge]; rfl)
    (by rw [hEdge]; exact ht.zero_holds)
    (by rw [hEdge]; dsimp only [arc]; rw [intDigits_zero]; omega)
    (by rw [hEdge]; exact hmc_t)
    (by rw [hEdge]; dsimp only [arc]; rw [encodeNum_length] at hmc_end
        rw [intDigits_natCast]; omega)
    (by rw [hEdge]; exact ht.zero_holds)
    (by rw [hEdge]; dsimp only [arc]; rw [intDigits_zero]; omega)

/-- Phase 4 (`sinkPhase`) writes all `k` sink arcs in `18 * k + 4` steps. -/
private theorem sinkPhase_spec {w n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ : ℕ}
    {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    {m₀ : ℕ → ℕ} {s : Data 29}
    (hvalid : SplitCostNetValid n ps ts caps ess) (hk_eq : ts.length = k)
    (hts : Block.HoldsList tAddr ts m₀) (hts_le : tAddr + k ≤ f₀)
    (hminCap : HoldsCapPtrs m₀ mcPtr ℓ f₀ (caps.map fun c => min c (ps.map weight).sum))
    (hfit : Fits w (f₀ + n + 4 + 5 * (splitCostFlowInstance n ps ts caps weight crt ess).m))
    (hs : EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essTotal ps ess) s) :
    ∃ z, ExecWithin w sinkPhase s z (18 * k + 4) ∧
      EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
        weight crt ess m₀ (splitCostFlowInstance n ps ts caps weight crt ess).m z := by
  have hm_eq : (splitCostFlowInstance n ps ts caps weight crt ess).m =
      ps.length + essTotal ps ess + k := by
    have h1 := splitCostFlowInstance_m (n := n) (ps := ps) (ts := ts) (caps := caps)
      (weight := weight) (crt := crt) (ess := ess) hvalid.caps_length
    rw [hk_eq] at h1; exact h1
  have hfn1 : Fits w (n + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold sinkPhase
  wram_exec [hs.fixed.n_eq, hs.fixed.one_eq, hfn1]
  refine WP.name fun s₀ hs₀ => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := k) (T := 16) (x := s₀)
    (index := iReg) (limit := kReg) (body := sinkBody)
    (fun i t => EdgeInv n k ℓ pAddr tAddr eOff eTgt tIdx wPtr mcPtr cPtr wa nwa f₀ ps ts caps
      weight crt ess m₀ (ps.length + essTotal ps ess + i) t ∧ t.regs tmp2 = n + 1)
    (fun _ ht => ht.left.fixed.k_eq)
    (fun _ ⟨ht, htmp2⟩ hlt => sinkBody_step hvalid hk_eq hts hts_le hminCap hfit ht htmp2 hlt)
    (by rw [hs₀]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs₀]
      refine ⟨?_, by wram_simp⟩
      rw [show ((s.set tmp2 (n + 1)).set iReg 0).regs iReg = 0 from by wram_simp, Nat.add_zero]
      exact ⟨(hs.fixed.of_set (by decide)).of_set (by decide), by wram_simp [hs.numEdges_eq],
        by wram_simp [hs.fr_eq], hs.zero_holds, hs.demands_holds, hs.demands_below,
        hs.edges_written, hs.frame⟩)
  refine WP.of_spec hloop fun z ⟨⟨hz, _⟩, _⟩ => ?_
  have hs0_i : s₀.regs iReg = 0 := by rw [hs₀]; wram_simp
  rw [← hm_eq] at hz
  exact ⟨by rw [hs0_i, Nat.sub_zero]; omega, hz⟩

/-- `BuildSplitInstance.program` materializes `HoldsInstance` and `InstanceBelow` for
`splitCostFlowInstance` in `5 * n + (21 * k + 32) * ps.length + 18 * k + 30` instructions. -/
theorem exec {w n k ℓ : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ}
    {ess : ℕ → List ℕ} (x : Data 29)
    (hvalid : SplitCostNetValid n ps ts caps ess)
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hk_eq : ts.length = k)
    (hpsLen : x.regs psLen = ps.length)
    (hess : HoldsEssCSR x.mem (x.regs psAddr) (x.regs essOff) (x.regs essTgt) ps ess)
    (hps_le : x.regs psAddr + ps.length ≤ x.regs fr)
    (hess_off_le : x.regs essOff + (ps.length + 1) ≤ x.regs fr)
    (hess_tgt_le : x.regs essTgt + essTotal ps ess ≤ x.regs fr)
    (hts : Block.HoldsList (x.regs tsAddr) ts x.mem) (hts_le : x.regs tsAddr + k ≤ x.regs fr)
    (htidx : HoldsTermIdx x.mem (x.regs termIdx) n ts) (htidx_le : x.regs termIdx + n ≤ x.regs fr)
    (hwt : HoldsWtPtrs x.mem (x.regs wtPtr) n ℓ (x.regs fr) ps weight)
    (hminCap : HoldsCapPtrs x.mem (x.regs minCapPtr) ℓ (x.regs fr)
      (caps.map fun c => min c (ps.map weight).sum))
    (hcosts : HoldsMultiCosts x.mem (x.regs costPtr) n k ℓ (x.regs fr) ps ts ess crt)
    (hW : HoldsNum x.mem (x.regs wAddr) ℓ (ps.map weight).sum)
    (hW_le : x.regs wAddr + (encodeNum ℓ (ps.map weight).sum).length ≤ x.regs fr)
    (hnegW : HoldsInt x.mem (x.regs negWAddr) ℓ (-((ps.map weight).sum : ℤ)))
    (hnegW_le : x.regs negWAddr +
      (MinCostFlow.encodeInt ℓ (-((ps.map weight).sum : ℤ))).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + n + 4 +
      5 * (splitCostFlowInstance n ps ts caps weight crt ess).m)) :
    ∃ y, ExecWithin w program x y (5 * n + (21 * k + 32) * ps.length + 18 * k + 30) ∧
      Spec x y n ℓ ps ts caps weight crt ess := by
  obtain ⟨s₁, hs1, hinv1⟩ := demPhase_spec (ts := ts) (caps := caps) (crt := crt) (ess := ess)
    hn hk hpsLen hW hW_le hnegW hnegW_le (hfit.of_le (by omega))
  obtain ⟨s₂, hs2, hinv2⟩ := srcPhase_spec hvalid hess hps_le hwt hfit hinv1
  obtain ⟨s₃, hs3, hinv3⟩ := midPhase_spec hvalid hk_eq hess hps_le hess_off_le hess_tgt_le
    htidx htidx_le hwt hcosts hfit hinv2
  obtain ⟨y, hy, hinvy⟩ := sinkPhase_spec hvalid hk_eq hts hts_le hminCap hfit hinv3
  have hT : 5 * n + 20 + (18 * ps.length + 3 + ((21 * k + 14) * ps.length + 3 + (18 * k + 4))) ≤
      5 * n + (21 * k + 32) * ps.length + 18 * k + 30 := by
    have hmul : 18 * ps.length + (21 * k + 14) * ps.length = (21 * k + 32) * ps.length := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  refine ⟨y, (hs1.seq (hs2.seq (hs3.seq hy))).mono hT,
    hinvy.fixed.demBase_eq, hinvy.fixed.edgeBase_eq, hinvy.fixed.numNodes_eq, hinvy.numEdges_eq,
    hinvy.fr_eq, ?_, ?_, ?_⟩
  · rw [hinvy.fixed.edgeBase_eq, hinvy.fixed.demBase_eq]
    refine ⟨by simp only [splitCostFlowInstance, List.length_map, List.length_range],
      fun i hi => (hinvy.edges_written i hi hi).left, hinvy.demands_holds⟩
  · rw [hinvy.fixed.edgeBase_eq, hinvy.fixed.demBase_eq, hinvy.fr_eq]
    refine ⟨le_rfl, by simp only [splitCostFlowInstance]; omega,
      fun i hi => (hinvy.edges_written i hi hi).right,
      fun v hv => le_trans (hinvy.demands_below v hv) (by omega)⟩
  · rw [hinvy.fr_eq]; exact hinvy.frame

end BuildSplitInstance

end Papers.arxiv_2608_30945.RAM.SplitCost
